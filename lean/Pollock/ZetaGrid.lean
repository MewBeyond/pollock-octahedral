module

public import Pollock.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Outward integer bounds on the first twenty terms of the Euler sums. -/
@[expose] public section
noncomputable section
namespace Pollock.Edge

open Finset

def w (x : ℝ) := x ^ (-(6/5):ℝ)
def dw (x : ℝ) := Real.log x*w x

def digits (n : ℕ) : ℕ :=
  [0,100000,43527,26758,18946,14495,11647,9680,8246,7159,6309,
    5627,5069,4605,4213,3878,3589,3337,3116,2920,2746,2590].getD n 0

def upperLog (n : ℕ) : ℕ :=
  [0,0,694,1099,1387,1610,1792,1946,2080,2198,2303,
    2398,2485,2565,2640,2709,2773,2834,2891,2945,2996,3045].getD n 0

theorem grid : ∀ j : Fin 21, let n := j.val+1
    digits n ^ 5 * n ^ 6 ≤ 100000^5 ∧ 100000^5 ≤ (digits n+1)^5 * n^6 ∧
    1000000^upperLog n*n^1000 ≤ 2718281^upperLog n*1^1000 := by
  decide +kernel

theorem pow5 {x : ℝ} (hx : 0 < x) : w x ^ 5 * x^6 = 1 := by
  unfold w
  rw [← Real.rpow_mul_natCast hx.le,show -(6/5:ℝ)*(↑(5:ℕ):ℝ) = -(↑(6:ℕ):ℝ) by norm_num,
    Real.rpow_neg hx.le,Real.rpow_natCast,inv_mul_cancel₀ (by positivity)]

theorem w_bounds {n : ℕ} (hn : 0 < n) (h : n ≤ 21) :
    (digits n:ℝ)/100000 ≤ w n ∧ w n ≤ ((digits n:ℝ)+1)/100000 := by
  have hp : 0 < w n := by unfold w; positivity
  have g := grid ⟨n-1, by omega⟩
  dsimp only at g
  rw [Nat.sub_add_cancel hn] at g
  have e := pow5 (x := n) (by positivity)
  have a := Nat.cast_le (α := ℝ) |>.mpr g.1
  have b := Nat.cast_le (α := ℝ) |>.mpr g.2.1
  push_cast at a b
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) hp.le (show (5:ℕ) ≠ 0 by decide)).mp
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^6 by positivity)
    rw [e,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    norm_num
    exact a
  · apply (pow_le_pow_iff_left₀ hp.le (by positivity) (show (5:ℕ) ≠ 0 by decide)).mp
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^6 by positivity)
    rw [e,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    norm_num
    exact b

theorem dw_bound {n : ℕ} (hn : 0 < n) (h : n ≤ 21) :
    dw n ≤ (↑(upperLog n*(digits n+1):ℕ):ℝ)/100000000 := by
  have g := grid ⟨n-1, by omega⟩
  dsimp only at g
  rw [Nat.sub_add_cancel hn] at g
  have hi := highLog hn (by decide) g.2.2
  norm_num at hi
  have he : Real.log n ≤ (upperLog n:ℝ)/1000 := by unfold L at hi; linarith
  unfold dw
  apply le_trans (mul_le_mul he (w_bounds hn h).2 (show 0 ≤ w n by unfold w; positivity)
    (by positivity))
  push_cast
  exact le_of_eq (by ring)

def firstSum (f : ℝ → ℝ) : ℝ := ∑ j ∈ range 20, f (↑(j+1:ℕ):ℝ)

theorem sum_w :
    5.57 ≤ firstSum w + 105*w 21 ∧ firstSum w + 100*w 20 ≤ 5.61 := by
  have i : ∑ j ∈ range 20, digits (j+1) = 285867 := by decide +kernel
  have a := sum_le_sum (s := range 20) (fun j hj =>
    (w_bounds (n := j+1) (by omega) (by have := mem_range.mp hj; omega)).1)
  have b := sum_le_sum (s := range 20) (fun j hj =>
    (w_bounds (n := j+1) (by omega) (by have := mem_range.mp hj; omega)).2)
  simp only [div_eq_mul_inv,← sum_mul, sum_add_distrib,← Nat.cast_sum,i,
    sum_const,card_range,nsmul_eq_mul] at a b
  have l := (w_bounds (n := 21) (by decide) (by decide)).1
  have u := (w_bounds (n := 20) (by decide) (by decide)).2
  rw [show digits 21 = 2590 by decide +kernel] at l
  rw [show digits 20 = 2746 by decide +kernel] at u
  norm_num at l u
  unfold firstSum
  constructor <;> linarith only [a,b,l,u]

theorem sum_w_sq : 1.37 ≤ firstSum (fun x => w x ^ 2) := by
  have i : ∑ j ∈ range 20, digits (j+1)^2 = 13729197551 := by decide +kernel
  have a := sum_le_sum (s := range 20) (fun j hj => pow_le_pow_left₀ (by positivity)
    (w_bounds (n := j+1) (by omega) (by have := mem_range.mp hj; omega)).1 2)
  simp only [div_eq_mul_inv,mul_pow,← sum_mul,← Nat.cast_pow,← Nat.cast_sum,i] at a
  norm_num only [Nat.cast_ofNat] at a
  unfold firstSum
  linarith only [a]

theorem sum_dw : firstSum dw + 100*(dw 20+5*w 20) ≤ 25 := by
  have i : ∑ j ∈ range 20, upperLog (j+1)*(digits (j+1)+1) ≤ 302000000 := by
    decide +kernel
  have a := sum_le_sum (s := range 20) (fun j hj =>
    (dw_bound (n := j+1) (by omega) (by have := mem_range.mp hj; omega)))
  simp only [div_eq_mul_inv,← sum_mul,← Nat.cast_sum] at a
  have i' := Nat.cast_le (α := ℝ) |>.mpr i
  norm_num only [Nat.cast_ofNat] at i'
  rw [← div_eq_mul_inv,le_div_iff₀ (by norm_num)] at a
  have b := dw_bound (n := 20) (by decide) (by decide)
  have c := (w_bounds (n := 20) (by decide) (by decide)).2
  rw [show upperLog 20 = 2996 by decide +kernel] at b
  rw [show digits 20 = 2746 by decide +kernel] at b c
  norm_num at b c
  unfold firstSum
  linarith only [a,i',b,c]

theorem at_two : 0.43 ≤ w 2 ∧ 0.5 ≤ Real.log 2*w 2/(1-w 2) := by
  obtain ⟨a,b⟩ := w_bounds (n := 2) (by decide) (by decide)
  rw [show digits 2 = 43527 by decide +kernel] at a b
  norm_num at a b
  refine ⟨by linarith,?_⟩
  rw [le_div_iff₀ (by linarith)]
  nlinarith only [a,Real.log_two_gt_d9]

end Pollock.Edge
