module

public import Pollock.Smooth
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

/-! The reduction for seven summands, with its one fixed ternary form. -/
@[expose] public section
namespace Pollock

def ternary (x y z : ℕ) : ℕ := 15*x^2 + 19*y^2 + 26*z^2

def ByForm (m : ℕ) : Prop := ∃ x y z, m = ternary x y z

theorem homogeneous {m : ℕ} (h : ByForm m) (s : ℕ) : ByForm (m*s^2) := by
  obtain ⟨x,y,z,rfl⟩ := h
  exact ⟨x*s,y*s,z*s,by unfold ternary; ring⟩

def centre (t : ℕ) := 37080*t^3 + 40*t

def symPair (v x : ℕ) := oct (v+x)+oct (v-x)

theorem symIdentity {x v : ℕ} (hx : x ≤ v) :
    symPair v x = 2*oct v + 4*v*x^2 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hx
  unfold symPair
  rw [Nat.add_sub_cancel_left]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  rw [mul_add 3,mul_add 3,mul_left_comm 3 2,triple,triple,triple]
  unfold raw
  ring

theorem centre_eq (t : ℕ) : 2*oct (15*t)+2*oct (19*t)+2*oct (26*t) = centre t := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  rw [mul_add 3,mul_add 3, mul_left_comm 3 2, mul_left_comm 3 2, mul_left_comm 3 2,
    triple,triple,triple]
  unfold raw centre
  ring

def PositiveSeven (n : ℕ) := ∃ f : Fin 7 → ℕ, (∀ i, 0 < f i) ∧ n = ∑ i, oct (f i)

theorem assemble {n m t u : ℕ} (h : n = centre t + oct u + 4*t*m) (hu : 0 < u)
    (hm : m < 3375*t^2) (hr : ByForm m) : PositiveSeven n := by
  obtain ⟨x,y,z,rfl⟩ := hr
  unfold ternary at hm
  have hx : x < 15*t := by
    by_contra! e
    have hq := Nat.pow_le_pow_left e 2
    linarith only [hm,hq,Nat.zero_le (x^2),Nat.zero_le (y^2),Nat.zero_le (z^2),Nat.zero_le (t^2)]
  have hy : y < 19*t := by
    by_contra! e
    have hq := Nat.pow_le_pow_left e 2
    linarith only [hm,hq,Nat.zero_le (x^2),Nat.zero_le (y^2),Nat.zero_le (z^2),Nat.zero_le (t^2)]
  have hz : z < 26*t := by
    by_contra! e
    have hq := Nat.pow_le_pow_left e 2
    linarith only [hm,hq,Nat.zero_le (x^2),Nat.zero_le (y^2),Nat.zero_le (z^2),Nat.zero_le (t^2)]
  have ha : n = symPair (15*t) x + symPair (19*t) y + symPair (26*t) z + oct u := by
    rw [h, symIdentity hx.le, symIdentity hy.le, symIdentity hz.le, ← centre_eq]
    unfold ternary
    ring
  unfold symPair at ha
  let f : Fin 7 → ℕ := ![15*t+x,15*t-x,19*t+y,19*t-y,26*t+z,26*t-z,u]
  refine ⟨f,?_,?_⟩
  · intro i
    fin_cases i <;> simp [f] <;> omega
  · rw [Fin.sum_univ_seven]
    change n = oct (15*t+x) + oct (15*t-x) + oct (19*t+y) + oct (19*t-y) +
      oct (26*t+z) + oct (26*t-z) + oct u
    omega

theorem oct_smooth_positive {t : ℕ} (ht : smooth t) (n : ℕ) :
    ∃ u, 0 < u ∧ u ≤ 24*t ∧ oct u ≡ n [MOD 8*t] := by
  obtain ⟨u,hu,h⟩ := oct_smooth ht n
  by_cases e : u = 0
  · subst u
    have h24 : oct (24*t) = (8*t)*(1152*t^2+1) + oct 0 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      rw [triple,oct_zero,add_zero]
      unfold raw
      ring
    refine ⟨24*t,by omega,le_rfl,?_⟩
    rw [h24]
    exact Nat.ModEq.modulus_mul_add.trans h
  · exact ⟨u,by omega,hu.le,h⟩

theorem residual {n t : ℕ} (ht : smooth t) (hl : 2^63 ≤ t)
    (lo : 46900*t^3 ≤ n) (hi : n ≤ 50580*t^3) :
    ∃ u m : ℕ, n = centre t + oct u + 4*t*m ∧ m%2 = 1 ∧
      10^40 ≤ m ∧ m < 3375*t^2 ∧ 0 < u := by
  have hp : 0 < t := by omega
  have hh : 12*t ≤ t^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by decide : 12 ≤ (2^63 : ℕ)^2).trans (Nat.pow_le_pow_left hl 2))
  have hn : centre t + 4*t ≤ n := by unfold centre; omega
  obtain ⟨u,hu0,hu,h⟩ := oct_smooth_positive ht (n - (centre t+4*t))
  have ho : 3*oct u ≤ 2*(24*t)^3 + 24*t := by
    rw [triple]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 3)) hu
  have hmin : centre t + oct u + 4*t*(150*t^2) ≤ n := by
    unfold centre
    linarith only [ho,lo,hh]
  have hw : centre t + 4*t + oct u ≤ n := by
    have he : 1 ≤ 150*t^2 := by exact Nat.succ_le_of_lt (by positivity)
    have le := Nat.mul_le_mul_left (4*t) he
    omega
  have hw' := h.add_left (centre t+4*t)
  rw [Nat.add_sub_of_le hn] at hw'
  obtain ⟨w,hw''⟩ := (Nat.modEq_iff_dvd' hw).mp hw'
  let m := 2*w+1
  have e : n = centre t + oct u + 4*t*m := by
    unfold m
    rw [show 4*t*(2*w+1) = 8*t*w+4*t by ring]
    omega
  have em : 150*t^2 ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4*t)
    omega
  have eb : m < 3375*t^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4*t)
    unfold centre at e
    linarith only [e,hi,Nat.zero_le (oct u),hp]
  refine ⟨u,m,e,by unfold m; omega,?_,eb,hu0⟩
  exact (by decide : 10^40 ≤ 150*(2^63 : ℕ)^2).trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)).trans em)

theorem seven_of_form (hQ : ∀ m : ℕ, m%2 = 1 → 10^40 ≤ m → ByForm m)
    (n : ℕ) (hn : threshold ≤ n) : PositiveSeven n := by
  obtain ⟨t,ht,hl,lo,hi⟩ := smooth_window n hn
  obtain ⟨u,m,h,ho,hmin,hmax,hu⟩ := residual ht hl lo hi
  exact assemble h hu hmax (hQ m ho hmin)

end Pollock
