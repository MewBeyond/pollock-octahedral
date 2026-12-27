module
public import Mathlib.Analysis.Complex.JensenFormula



/-! Centered entire functions of subquadratic logarithmic growth, with imaginary zeros. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

open MeromorphicOn

def Slow (F : ℂ → ℂ) : Prop :=
  ∃ B : ℝ → ℝ, Tendsto (fun R => B R / R^2) atTop (𝓝 0) ∧
    ∀ᶠ R in atTop, ∀ z : ℂ, ‖z‖ = R → log ‖F z‖ ≤ B R

structure Aligned (F : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ F
  reflection : ∀ b : ℝ, 0 < b → ‖F (-b)‖ = ‖F b‖
  axis : ∀ y : ℂ, F y = 0 → y.re = 0
  growth : Slow F

def mult (F : ℂ → ℂ) (y : ℂ) := (divisor F univ y).toNat
def height (F : ℂ → ℂ) (x : ℝ) := log ‖F x‖
def offset (F : ℂ → ℂ) := log ‖meromorphicTrailingCoeffAt F 0‖

namespace Aligned
variable {F : ℂ → ℂ} (h : Aligned F) {s : Set ℂ} {z : ℂ} {R : ℝ}
include h

theorem analytic (s : Set ℂ) : AnalyticOnNhd ℂ F s := fun z _ => h.entire.analyticAt z

theorem not_zero (hz : z.re ≠ 0) : F z ≠ 0 := fun e => hz (h.axis z e)

theorem divisor_eq (hz : z ∈ s) : divisor F s z = (mult F z : ℤ) := by
  rw [mult,Int.toNat_of_nonneg ((h.analytic _).divisor_nonneg z),
    (h.analytic _).divisor_apply hz,(h.analytic univ).divisor_apply (mem_univ z)]

theorem at_zero (hm : mult F z ≠ 0) : F z = 0 := by
  by_contra he
  have hv := (h.entire.analyticAt z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr he
  apply hm
  rw [mult,(h.analytic _).meromorphicOn.divisor_apply (mem_univ z),hv]
  simp

theorem finite (R : ℝ) : {y : ℂ | ‖y‖ ≤ R ∧ mult F y ≠ 0}.Finite := by
  refine ((divisor F (closedBall 0 R)).finiteSupport (isCompact_closedBall _ _)).subset ?_
  intro y hy
  have hv : y ∈ closedBall (0:ℂ) R := mem_closedBall_zero_iff.mpr hy.1
  rw [Function.mem_support,h.divisor_eq hv]
  exact_mod_cast hy.2

theorem mean_lower (hR : 1 ≤ R) :
    offset F ≤ circleAverage (fun z => log ‖F z‖) 0 R := by
  have hp : 0 < R := by linarith
  rw [MeromorphicOn.circleAverage_log_norm hp.ne' (h.analytic _).meromorphicOn,offset]
  apply le_add_of_nonneg_left
  rw [abs_of_pos hp]
  refine add_nonneg (finsum_nonneg fun y => ?_) (mul_nonneg (by
    exact_mod_cast (h.analytic (closedBall 0 R)).divisor_nonneg 0) (log_nonneg hR))
  by_cases hy : y ∈ closedBall (0:ℂ) R
  · rw [h.divisor_eq hy,zero_sub,norm_neg]
    by_cases he : y = 0
    · simp [he]
    refine mul_nonneg (by positivity) (log_nonneg ?_)
    rw [← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr he),one_mul]
    exact mem_closedBall_zero_iff.mp hy
  rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hy,Int.cast_zero,zero_mul]

end Aligned

end Pollock.Jensen
