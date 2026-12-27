module

public import Pollock.Even.Packet

/-! A linear bound for the exponential over the interval that occurs
    in the first moment. The upper endpoint of this interval matters. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Sharp Pollock.Even

theorem cubic {t : ℝ} (ht : t ≤ 0.75) : 1 ≤ (1.07-t)*(1+4*t^2) := by
  have h := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (t-0.15))
  linarith only [h, sq_nonneg (t-0.0625)]

theorem decay {t d : ℝ} (ht : t ≤ 0.91) (hd : 4*t^2 ≤ d) :
    Real.exp (-d) ≤ 1.07-t := by
  rw [Real.exp_neg, ← one_div,div_le_iff₀ (Real.exp_pos d)]
  rcases le_total t 0.75 with h|h
  · refine (cubic h).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith only [hd,Real.add_one_le_exp d]
  · have u : 2 ≤ d := by nlinarith
    have v : 7 ≤ Real.exp d := by
      apply le_trans _ (Real.exp_le_exp.mpr u)
      rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    exact (show (1:ℝ) ≤ 0.16*7 by norm_num).trans
      (mul_le_mul (by linarith) v (by norm_num) (by linarith))

theorem exp_cost : Real.exp (0.29) * 51 < 69 := by
  have h := Chandee.log_lo (x := 69) (y := 51) (k := 30) (d := 100)
    (by decide) (by decide) (by decide) (by decide +kernel)
  rw [← lt_div_iff₀ (by norm_num : (0:ℝ) < 51),
    ← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_exp]
  push_cast at h
  linarith

theorem exp_minor : Real.exp (0.89) * 0.28 < 1 := by
  have h := Chandee.log_lo (x := 100) (y := 28) (k := 1) (d := 1)
    (by decide) (by decide) (by decide) (by decide +kernel)
  rw [← lt_div_iff₀ (by norm_num : (0:ℝ) < 0.28),
    ← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_exp]
  rw [show (1:ℝ)/0.28 = 100/28 by norm_num]
  push_cast at h
  linarith

theorem exp_seven : Real.exp (0.60) * 0.47 < 1 := by
  have h := Chandee.log_lo (x := 100) (y := 47) (k := 7) (d := 10)
    (by decide) (by decide) (by decide) (by decide +kernel)
  rw [← lt_div_iff₀ (by norm_num : (0:ℝ) < 0.47),
    ← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_exp]
  rw [show (1:ℝ)/0.47 = 100/47 by norm_num]
  push_cast at h
  linarith

end Pollock.Moment
