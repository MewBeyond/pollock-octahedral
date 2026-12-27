module

public import Pollock.Explicit.Dirichlet
public import Pollock.Euler.Dirichlet

/-! Absolute bounds and exact integrals of the individual logarithmic derivative terms. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side ArithmeticFunction

namespace LogSeries

def start : ℝ := 7/10

theorem lower : 1/2 < start := by norm_num [start]

theorem center : 1/2+(start:ℂ) = (Edge.b:ℂ) := by norm_num [start,Edge.b]

variable (c : ℕ → ℝ)

def term (n : ℕ) (x : ℝ) := -mangoldt c x n

theorem at_start (n : ℕ) : term c n start = -c n * Edge.rate n := by
  unfold term mangoldt start Edge.rate Edge.w
  rw [rpow_neg (by positivity),show (1:ℝ)/2+7/10 = 6/5 by norm_num]
  ring

theorem zero {n : ℕ} (hn : n ≤ 1) (x : ℝ) : term c n x = 0 := by
  interval_cases n <;> simp [term,mangoldt]

theorem factor (n : ℕ) (x : ℝ) :
    term c n x = term c n start * exp (-((x-start)*L n)) := by
  by_cases hn : n ≤ 1
  · rw [zero c hn,zero c hn,zero_mul]
  have h : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold term mangoldt L
  rw [rpow_def_of_pos h,rpow_def_of_pos h]
  simp only [div_eq_mul_inv,← exp_neg]
  rw [neg_mul,mul_assoc (c n * vonMangoldt n) (exp _),← exp_add]
  ring_nf

theorem bound (n : ℕ) (x : ℝ) (hx : start ≤ x) :
    ‖term c n x‖ ≤ ‖mangoldt c start n‖ * (exp (start*L 2) * radius (L 2) x) := by
  by_cases h : n ≤ 1
  · rw [zero c h,norm_zero]
    unfold radius
    positivity
  rw [factor c n x,norm_mul,term,norm_neg,Real.norm_eq_abs (exp _),
    abs_of_pos (exp_pos _),radius,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (norm_nonneg _)
  nlinarith [Lmono (show 0 < 2 by decide) (show 2 ≤ n by omega)]

theorem evaluate (n : ℕ) : Eval start (term c n) (-c n * Edge.price n) := by
  by_cases hn : n ≤ 1
  · refine (Eval.zero start).change (fun x _ => (zero c hn x).symm) ?_
    interval_cases n <;> simp [Edge.price]
  have hp := Chandee.Lpos (show 1 < n by omega)
  refine ((radius_integral hp start).scale
    (term c n start * exp (start*L n))).change (fun x _ => ?_) ?_
  · rw [factor c n x,mul_assoc,radius,← exp_add]
    ring_nf
  rw [← mul_div_assoc,mul_assoc,radius,← exp_add,add_neg_cancel,exp_zero,mul_one,
    at_start,Edge.rate,Edge.price]
  ring

end LogSeries

end Pollock.Explicit
