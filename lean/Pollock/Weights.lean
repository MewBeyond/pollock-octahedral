module

public import Pollock.Weight

/-! Finite prime-power sums. A short list of trial divisors gives an upper
    sieve. Its correctness needs only that every odd prime is retained. -/
@[expose] public section
noncomputable section
namespace Pollock.Chandee

open Finset

theorem picked {p : ℕ} (hp : 2 < p) (pr : p.Prime) : pick p = true := by
  have hall : ∀ d ∈ trial, 2 ≤ d := by decide +kernel
  simp only [pick,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.or_eq_true,bne_iff_ne]
  refine ⟨hp,fun d hd => or_iff_not_imp_left.mpr fun hl he => ?_⟩
  have e := (Nat.dvd_prime_two_le pr (hall d hd)).mp (Nat.dvd_of_mod_eq_zero he)
  omega

theorem power_cut {p k X : ℕ} (hp : 2 ≤ p) (hx : X ≤ 4000) (h : p^k ≤ X) : k < 12 := by
  by_contra! he
  have e := (Nat.pow_le_pow_left hp 12).trans
    (Nat.pow_le_pow_right (by omega : 0 < p) he)
  omega

theorem W_upper {X p : ℕ} (hx : 1 < X) (hp : 0 < p) :
    W X p ≤ (budget up X p:ℝ)/scale := by
  unfold W budget
  rw [Nat.cast_sum,div_eq_mul_inv,sum_mul]
  simp_rw [← div_eq_mul_inv]
  refine sum_le_sum fun r _ => ?_
  split
  · exact V_upper hx (by positivity) (by assumption) (by omega)
  · simp

theorem W_lower {X p : ℕ} (hx : 1 < X) (hp : 0 < p) :
    (budget down X p:ℝ)/scale ≤ W X p := by
  unfold W budget
  rw [Nat.cast_sum,div_eq_mul_inv,sum_mul]
  simp_rw [← div_eq_mul_inv]
  refine sum_le_sum fun r _ => ?_
  split
  · exact V_lower hx (by positivity) (by assumption) (by omega)
  · simp

theorem total_upper {X : ℕ} (hx : 1 < X) :
    total X ≤ (sumBudget X:ℝ)/scale := by
  unfold total sumBudget
  rw [Nat.cast_sum,div_eq_mul_inv,sum_mul]
  simp_rw [← div_eq_mul_inv]
  refine sum_le_sum fun p _ => ?_
  split
  · rename_i h
    rw [ite_eq_left (picked h.1 h.2)]
    exact W_upper hx h.2.pos
  · positivity

theorem certificate30 : sumBudget 30 = 170950894 := by decide +kernel

set_option maxRecDepth 16000 in
theorem certificate4000 : sumBudget 4000 = 963938829 := by decide +kernel

theorem sum30 : total 30 ≤ 1.71 := by
  refine (total_upper (by decide : 1 < 30)).trans ?_
  rw [certificate30]
  norm_num [scale]

theorem sum4000 : total 4000 ≤ 9.6394 := by
  refine (total_upper (by decide : 1 < 4000)).trans ?_
  rw [certificate4000]
  norm_num [scale]

theorem dyadic_sum : 0.36*W 30 2 ≤ 0.5 := by
  have e := W_upper (by decide : 1 < 30) (by decide : 0 < 2)
  rw [show budget up 30 2 = 134136803 by decide +kernel] at e
  norm_num [scale] at e
  linarith

theorem savings (p : ℕ) (h : p ∈ ({3,5,13,19} : Finset ℕ)) :
    ((if p = 3 then 1.24 else if p = 5 then 0.77 else
      if p = 13 then 0.35 else 0.25):ℝ) ≤ W 4000 p := by
  have e : 0 < p := by fin_cases h <;> decide
  refine le_trans ?_ (W_lower (by decide) e)
  have h3 : budget down 4000 3 = 124376635 := by decide +kernel
  have h5 : budget down 4000 5 = 77677889 := by decide +kernel
  have h13 : budget down 4000 13 = 35043228 := by decide +kernel
  have h19 : budget down 4000 19 = 25850275 := by decide +kernel
  fin_cases h <;> norm_num [h3,h5,h13,h19,scale]

theorem leading_terms :
    0.665 ≤ V 30 3 1 ∧ 0.371 ≤ V 30 5 1 ∧ 0.0935 ≤ V 30 13 1 ∧
    0.0399 ≤ V 30 19 1 := by
  have h3 : down 30 3 1 = 66506174 := by decide +kernel
  have h5 : down 30 5 1 = 37188118 := by decide +kernel
  have h13 : down 30 13 1 = 9351017 := by decide +kernel
  have h19 : down 30 19 1 = 3995259 := by decide +kernel
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    refine le_trans ?_ (V_lower (by decide) (by decide) (by decide) (by decide))
    norm_num [h3,h5,h13,h19,scale]

end Pollock.Chandee
