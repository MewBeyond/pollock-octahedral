module

public import Pollock.Local

/-! Lifting the two variables, with control of their final sizes. -/
@[expose] public section
namespace Pollock

theorem carry {D z n : ℕ} (hd : 0 < D) (h : z ≡ n [MOD D]) (m : ℕ) (hm : 0 < m) :
    ∃ t : ℕ, z+D*t ≡ n [MOD D*m] := by
  have e : (D*m)*z+n ≡ n [MOD D*m] := Nat.ModEq.modulus_mul_add
  have g : z ≡ (D*m)*z+n [MOD D] := h.trans (e.of_mul_right m).symm
  have le : z ≤ (D*m)*z+n :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' le).mp g
  exact ⟨t,by rw [← ht, Nat.add_sub_of_le le]; exact e⟩

def slope (x D i : ℕ) := (6*x^2+1)*i+6*x*D*i^2+2*D^2*i^3

theorem expandRaw (x D i : ℕ) : raw (x+D*i) = raw x+D*slope x D i := by
  unfold raw slope
  ring

theorem slope_mod_three {D : ℕ} (h : 3 ∣ D) (x i : ℕ) :
    slope x D i ≡ i [MOD 3] := by
  obtain ⟨d,rfl⟩ := h
  unfold slope
  rw [show (6*x^2+1)*i+6*x*(3*d)*i^2+2*(3*d)^2*i^3 =
      3*(2*x^2*i+6*x*d*i^2+6*d^2*i^3)+i by ring]
  exact Nat.ModEq.modulus_mul_add

theorem liftThree {D x z n : ℕ} (hd : 0 < D) (h3 : 3 ∣ D)
    (h : raw x + z ≡ n [MOD D]) :
    ∃ y : ℕ, raw y + z ≡ n [MOD D*3] ∧ y ≡ x [MOD D] := by
  obtain ⟨i,hi⟩ := carry hd h 3 (by decide)
  refine ⟨x+D*i,?_,?_⟩
  · rw [expandRaw, Nat.add_right_comm]
    exact (((slope_mod_three h3 x i).mul_left' D).add_left _).trans hi
  · rw [Nat.add_comm]
    exact Nat.ModEq.modulus_mul_add

theorem digitLift (n b : ℕ) (hb : 3 ≤ b) :
    ∃ x y, raw x + raw y ≡ 3*n [MOD 3^b] ∧ y^2 ≡ 205*x^2+34 [MOD 27] := by
  induction b, hb using Nat.le_induction with
  | base => exact start27 n
  | succ b hb ih =>
    obtain ⟨x,y,h,g⟩ := ih
    have h27 : 27 ∣ 3^b := Nat.pow_dvd_pow 3 hb
    obtain ⟨w,hw,hw'⟩ := liftThree (by positivity) (dvd_trans (by decide : 3 ∣ 27) h27) h
    rw [pow_succ]
    exact ⟨w,y,hw,g.trans ((((hw'.of_dvd h27).symm.pow 2).mul_left 205).add_right 34)⟩

theorem initialPair {b c : ℕ} (hb : 3 ≤ b) (hc : c ≤ 93) (ho : c%2 = 1) (n : ℕ) :
    ∃ x y, x < 3^b*c ∧ y < 3^b*c ∧ raw x+raw y ≡ 3*n [MOD 3^b*c] ∧
    y^2 ≡ 205*x^2+34 [MOD 27] := by
  obtain ⟨k,d,rfl,hd,hod,ht⟩ := oddStrip hc ho
  rw [← Nat.mul_assoc, ← pow_add]
  have h3 : Nat.Coprime 3 d := by
    have key : ∀ i : Fin 94, i.val%3 ≠ 0 → Nat.Coprime 3 i.val := by decide +kernel
    exact key ⟨d,by omega⟩ ht
  have co := h3.pow_left (b+k)
  have h27 : 27 ∣ 3^(b+k) := Nat.pow_dvd_pow 3 (by omega : 3 ≤ b+k)
  obtain ⟨x,y,h,g⟩ := digitLift n (b+k) (by omega)
  obtain ⟨s,t,hs⟩ := smallLocal hd hod ht (3*n)
  have hx := (Nat.chineseRemainder co x s).property
  have hy := (Nat.chineseRemainder co y t).property
  refine ⟨_,_,Nat.chineseRemainder_lt_mul co x s (by positivity) (by omega),
    Nat.chineseRemainder_lt_mul co y t (by positivity) (by omega),?_,?_⟩
  · apply (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    exact ⟨((raw_congr hx.1).add (raw_congr hy.1)).trans h,
      ((raw_congr hx.2).add (raw_congr hy.2)).trans hs⟩
  · exact ((hy.1.of_dvd h27).pow 2).trans
      (g.trans ((((hx.1.of_dvd h27).symm.pow 2).mul_left 205).add_right 34))

/-- Simultaneously the derivative modulo 81 and the coefficient 3 modulo 4. -/
def unitSlope (x : ℕ) := 163+168*x^2

theorem unitSlope_congr {x y : ℕ} (h : x^2 ≡ y^2 [MOD 27]) :
    unitSlope x ≡ unitSlope y [MOD 324] := by
  have hw : 324 ∣ 168*27 := by decide
  exact ((h.mul_left' 168).of_dvd hw).add_left 163

theorem unitSlope_unit (x : ℕ) : unitSlope x ^ 54 ≡ 1 [MOD 324] := by
  have chk : ∀ i : Fin 27, unitSlope i ^ 54 % 324 = 1 := by decide +kernel
  exact ((unitSlope_congr ((Nat.mod_modEq x 27).symm.pow 2)).pow 54).trans
    (show unitSlope (x%27)^54 ≡ 1 [MOD 324] from chk ⟨_,Nat.mod_lt _ (by decide)⟩)

theorem unitSlope_ratio {x y : ℕ} (h : y^2 ≡ 205*x^2+34 [MOD 27]) :
    unitSlope y ≡ 205 * unitSlope x [MOD 324] := by
  have hw : 324 ∣ 168*27 := by decide
  refine (((h.mul_left' 168).of_dvd hw).add_left 163).trans ?_
  rw [show 205 * unitSlope x = 324*85+(163+168*(205*x^2+34)) by unfold unitSlope; ring]
  exact Nat.ModEq.modulus_mul_add.symm

theorem raw_mod_four (n : ℕ) : raw n ≡ 3*n [MOD 4] := by
  rw [← triple]
  exact (oct_mod_four n).mul_left 3

theorem slope_mod {D : ℕ} (hd : 27 ∣ D) (ho : D%2 = 1) (x i : ℕ) :
    slope x D i ≡ unitSlope x*i [MOD 324] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4 81)).mp
  constructor
  · have cop : Nat.Coprime 4 D := by
      have h2 : Nat.Coprime 2 D := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, ho]
        decide
      exact h2.pow_left 2
    have g := raw_mod_four (x+D*i)
    rw [expandRaw, mul_add, ← Nat.mul_assoc, mul_comm 3 D, Nat.mul_assoc] at g
    have m := (Nat.ModEq.add_left_cancel (raw_mod_four x) g).cancel_left_of_coprime cop
    have hu : unitSlope x ≡ 3 [MOD 4] := by
      unfold unitSlope
      rw [show 163+168*x^2 = 4*(40+42*x^2)+3 by ring]
      exact Nat.ModEq.modulus_mul_add
    exact m.trans (hu.symm.mul_right _)
  · obtain ⟨d,rfl⟩ := hd
    have h1 : slope x (27*d) i ≡ (6*x^2+1)*i [MOD 81] := by
      rw [show slope x (27*d) i = 81*(2*x*d*i^2+18*d^2*i^3)+(6*x^2+1)*i by
        unfold slope; ring]
      exact Nat.ModEq.modulus_mul_add
    have h2 : unitSlope x ≡ 6*x^2+1 [MOD 81] := by
      rw [show unitSlope x = 81*(2+2*x^2)+(6*x^2+1) by unfold unitSlope; ring]
      exact Nat.ModEq.modulus_mul_add
    exact h1.trans (h2.symm.mul_right _)

end Pollock
