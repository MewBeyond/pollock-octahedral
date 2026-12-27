module

public import Pollock.Lift

/-! A one-form covering by 3-smooth scales. -/
@[expose] public section
namespace Pollock

def smooth (t : ℕ) : Prop := ∃ a b : ℕ, t = 2^a * 3^b

/-- Sorted representatives in [2^63,2^64), plus the right endpoint. -/
def exponent (i : ℕ) : ℕ :=
  [63,44,25,6,52,33,14,60,41,22,3,49,30,11,57,38,19,0,46,27,8,
   54,35,16,62,43,24,5,51,32,13,59,40,21,2,48,29,10,56,37,18,64].getD i 0

def mark (i : ℕ) : ℕ := 2^exponent i * 3^(12*i%41)

theorem marks : ∀ i : Fin 41, mark i < mark (i.val+1) ∧
    46900*mark (i.val+1)^3 ≤ 50580*mark i^3 := by decide +kernel

def selected (t : ℕ) : Prop := ∃ (k : ℕ) (i : Fin 41), t = 2^k * mark i

theorem selected_first : selected (2^63) := ⟨0,0,by decide⟩

theorem selected_smooth {t : ℕ} (h : selected t) : smooth t := by
  obtain ⟨k,i,rfl⟩ := h
  exact ⟨k+exponent i,12*i.val%41,by rw [pow_add,mul_assoc]; rfl⟩

theorem selected_step {t : ℕ} (h : selected t) :
    ∃ u, selected u ∧ t < u ∧ 46900*u^3 ≤ 50580*t^3 := by
  obtain ⟨k,i,rfl⟩ := h
  obtain ⟨h₁,h₂⟩ := marks i
  refine ⟨2^k * mark (i.val+1),?_,Nat.mul_lt_mul_of_pos_left h₁ (by positivity),?_⟩
  · by_cases e : i.val+1 < 41
    · exact ⟨k,⟨i.val+1,e⟩,rfl⟩
    · have hi : i.val+1 = 41 := by omega
      refine ⟨k+1,0,?_⟩
      rw [hi, pow_succ, mul_assoc, show mark 41 = 2 * mark 0 by decide]
      rfl
  · rw [mul_pow (2^k), mul_pow (2^k), mul_left_comm 46900, mul_left_comm 50580]
    exact Nat.mul_le_mul_left _ h₂

def threshold : ℕ := 46900*2^189

theorem smooth_window (n : ℕ) (hn : threshold ≤ n) :
    ∃ t, smooth t ∧ 2^63 ≤ t ∧ 46900*t^3 ≤ n ∧ n ≤ 50580*t^3 := by
  classical
  let P : ℕ → Prop := fun t => selected t ∧ 2^63 ≤ t ∧ 46900*t^3 ≤ n
  let t := Nat.findGreatest P n
  have ht : P t := Nat.findGreatest_spec ((by decide : 2^63 ≤ threshold).trans hn)
    (show P (2^63) from ⟨selected_first,le_rfl,(by decide : 46900*(2^63)^3 ≤ threshold).trans hn⟩)
  refine ⟨t,selected_smooth ht.1,ht.2.1,ht.2.2,?_⟩
  by_contra! hf
  obtain ⟨u,hs,hlt,hu⟩ := selected_step ht.1
  have hpos := ht.2.1
  have he : u ≤ u^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < u) (by decide : 1 ≤ 3)
  exact Nat.findGreatest_is_greatest (P := P) (n := n) hlt (by omega) ⟨hs,by omega,by omega⟩

theorem raw_three_power (n b : ℕ) : ∃ x, raw x ≡ 3*n [MOD 3^(b+1)] := by
  induction b with
  | zero => exact ⟨0,by simp [Nat.ModEq, raw]⟩
  | succ b ih =>
    obtain ⟨x,h⟩ := ih
    obtain ⟨y,g,_⟩ := liftThree (D := 3^(b+1)) (x := x) (z := 0)
      (by positivity) (dvd_pow_self _ (by omega)) (by simpa using h)
    rw [pow_succ _ (b+1)]
    exact ⟨y,by simpa using g⟩

theorem raw_two_power (n a : ℕ) : ∃ x, raw x ≡ n [MOD 2^a] := by
  induction a with
  | zero => exact ⟨0,by simp [Nat.ModEq,Nat.mod_one]⟩
  | succ a ih =>
    obtain ⟨x,h⟩ := ih
    obtain ⟨i,hi⟩ := carry (by positivity) h 2 (by decide)
    have e : slope x (2^a) i ≡ i [MOD 2] := by
      unfold slope
      simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod]
    refine ⟨x+2^a*i,?_⟩
    rw [expandRaw,pow_succ]
    exact ((e.mul_left' _).add_left _).trans hi

theorem oct_smooth {t : ℕ} (ht : smooth t) (n : ℕ) :
    ∃ u, u < 24*t ∧ oct u ≡ n [MOD 8*t] := by
  obtain ⟨a,b,rfl⟩ := ht
  have cp := ((by decide : Nat.Coprime 2 3).pow_left (a+3)).pow_right (b+1)
  obtain ⟨x,hx⟩ := raw_two_power (3*n) (a+3)
  obtain ⟨y,hy⟩ := raw_three_power n b
  have h := (Nat.chineseRemainder cp x y).property
  have e := (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
    ⟨(raw_congr h.1).trans hx,(raw_congr h.2).trans hy⟩
  have l := Nat.chineseRemainder_lt_mul cp x y (by positivity) (by positivity)
  have h24 : 2^(a+3)*3^(b+1) = 24*(2^a*3^b) := by rw [pow_add,pow_succ]; ring
  rw [h24] at l
  rw [h24, ← triple, show 24*(2^a*3^b) = 3*(8*(2^a*3^b)) by ring] at e
  exact ⟨_,l,Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) e⟩

theorem stepWidth (u t : ℕ) : oct (u+12*t) ≡ oct u + 4*t [MOD 8*t] := by
  have e : oct (u+12*t) = (8*t)*(3*u^2+36*u*t+144*t^2)+(oct u + 4*t) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    rw [triple,mul_add 3,mul_add 3 (oct u),triple]
    unfold raw
    ring
  rw [e]
  exact Nat.ModEq.modulus_mul_add

end Pollock
