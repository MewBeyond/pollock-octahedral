module

public import Pollock.Explicit.Logarithm

/-! Recover both Euler expansions at six fifths by integrating the derivative out to infinity. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side (radius)
open LogSeries
variable {c : ℕ → ℝ} {F : ℂ → ℂ}

namespace LogSeries

def major (x : ℝ) := exp (start*L 2) * radius (L 2) x

theorem integrable : IntegrableOn major (Ioi start) :=
  (radius_integral (Chandee.Lpos (by decide : 1 < 2)) start).ok.const_mul _

theorem summable (h : Derivative F c) :
    Summable (fun n => ∫ t in Ioi start, ‖term c n t‖) := by
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun n => ?_) ((h start lower).summable.norm.mul_right (∫ t in Ioi start, major t))
  rw [← integral_const_mul]
  exact setIntegral_mono_on (evaluate c n).ok.norm (integrable.const_mul _) measurableSet_Ioi
    fun t ht => bound c n t (le_of_lt ht)

theorem exists_slope (r : Regular F) (x : ℝ) (h : start ≤ x) : along F x ≠ 0 := by
  have u : 1 ≤ 1/2+x := by linarith [lower]
  simpa [along] using r.boundary _ u

theorem term_sum (h : Derivative F c) (x : ℝ) (hx : start ≤ x) :
    HasSum (fun n => term c n x) (realSlope F x) := by
  simpa only [neg_neg] using! (h x (lower.trans_le hx)).neg

theorem integrable_slope (r : Regular F) (h : Derivative F c) :
    IntegrableOn (realSlope F) (Ioi start) := by
  have hc : ContinuousOn (realSlope F) (Ioi start) := fun x hx =>
    (regular_slope r.entire (exists_slope r x (le_of_lt hx))).continuousWithinAt
  let m := fun n => ‖mangoldt c start n‖
  have hm : Summable m := (h start lower).summable.norm
  refine (integrable.const_mul (∑' i, m i)).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have t := term_sum h x (le_of_lt hx)
  rw [← t.tsum_eq,← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm t.summable.norm).trans
    (t.summable.norm.tsum_le_tsum (fun n => bound c n x (le_of_lt hx)) (hm.mul_right _))

end LogSeries

theorem Derivative.expansions (r : Regular F) (h : Derivative F c) : Edge.Expansions F c where
  derivative := by
    have e := term_sum h start le_rfl
    rw [realSlope,along,LogSeries.center] at e
    exact e.congr_fun (fun n => (at_start c n).symm)
  logarithm := by
    have hl : Tendsto (logAbs F) atTop (𝓝 0) := by
      simpa using! r.limit.norm.log (by simp)
    have hz := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x hx => logarithmic r.entire (exists_slope r x hx)) (integrable_slope r h) hl
    rw [logAbs,along,LogSeries.center,zero_sub] at hz
    have hp := hasSum_integral_of_summable_integral_norm
      (F := term c) (fun n => (evaluate c n).ok) (LogSeries.summable h)
    have he : (∫ x in Ioi start, ∑' n, term c n x) = ∫ x in Ioi start, realSlope F x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => (term_sum h x (le_of_lt hx)).tsum_eq
    rw [he,hz] at hp
    exact hp.congr_fun (fun n => (evaluate c n).value.symm)

end Pollock.Explicit
