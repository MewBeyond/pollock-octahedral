module

public import Pollock.Jensen.Poisson

/-! A positive difference of canonical factors passes to the limit without a zero density bound. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

def step (F : ℂ → ℂ) (b c R : ℝ) (y : ℂ) := truncated F R c y - truncated F R b y
def target (F : ℂ → ℂ) (b c : ℝ) (y : ℂ) := (mult F y:ℝ) * increment b c y.im

variable {F : ℂ → ℂ} {b c : ℝ}

theorem step_bound (hc : 0 < c) (hbc : c ≤ b) (R : ℝ) (y : ℂ) :
    0 ≤ step F b c R y ∧ step F b c R y ≤ target F b c y := by
  unfold step truncated target
  by_cases e : ‖y‖ < R
  · rw [ite_eq_left e,ite_eq_left e,← mul_sub]
    exact ⟨mul_nonneg (by positivity) (factor_pos hc hbc ((Complex.abs_im_le_norm _).trans_lt e)),
      mul_le_mul_of_nonneg_left (factor_le ((norm_nonneg _).trans_lt e) hc hbc _) (by positivity)⟩
  rw [ite_eq_right e,ite_eq_right e,sub_self]
  exact ⟨le_rfl,mul_nonneg (by positivity) (inc_nonneg hc hbc _)⟩

theorem step_tendsto (F : ℂ → ℂ) (b c : ℝ) (y : ℂ) :
    Tendsto (fun R => step F b c R y) atTop (𝓝 (target F b c y)) := by
  apply ((factor_limit b c y.im).const_mul (mult F y:ℝ)).congr'
  filter_upwards [eventually_gt_atTop ‖y‖] with R hR
  simp only [step,truncated,ite_eq_left hR,mul_sub]

namespace Aligned
variable (h : Aligned F)
include h

theorem step_sum (b c R : ℝ) : Summable (step F b c R) :=
  (summable_of_hasFiniteSupport (h.finite_trunc R c)).sub
    (summable_of_hasFiniteSupport (h.finite_trunc R b))

theorem step_limit (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun R => ∑' y, step F b c R y) atTop (𝓝 (height F b - height F c)) := by
  have u := (((h.boundary_zero hc).sub (h.boundary_zero hb)).div_const 2).add_const
    (height F b - height F c)
  simp only [sub_zero,zero_div,zero_add] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop b,eventually_gt_atTop c] with R hr hs
  rw [show step F b c R = fun y => truncated F R c y - truncated F R b y from rfl,
    (summable_of_hasFiniteSupport (h.finite_trunc R c)).tsum_sub
      (summable_of_hasFiniteSupport (h.finite_trunc R b)),h.triangle hb hr,h.triangle hc hs]
  ring

theorem sum_inc_le (hc : 0 < c) (hbc : c ≤ b) :
    HasSum (target F b c) (height F b - height F c) := by
  have u := h.step_limit (hc.trans_le hbc) hc
  have t (s : Finset ℂ) : ∑ y ∈ s, target F b c y ≤ height F b - height F c := by
    refine le_of_tendsto_of_tendsto' (tendsto_finsetSum s fun y _ => step_tendsto F b c y) u ?_
    exact fun R => (h.step_sum b c R).sum_le_tsum s fun y _ => (step_bound hc hbc R y).1
  have v := summable_of_sum_le (fun _ => mul_nonneg (Nat.cast_nonneg _) (inc_nonneg hc hbc _)) t
  have e : height F b - height F c ≤ ∑' y, target F b c y :=
    le_of_tendsto u (Eventually.of_forall fun R =>
      (h.step_sum b c R).tsum_le_tsum (fun y => (step_bound hc hbc R y).2) v)
  exact (le_antisymm (v.tsum_le_of_sum_le t) e) ▸ v.hasSum

theorem sum_inc (hb : 0 < b) (hc : 0 < c) :
    HasSum (target F b c) (height F b - height F c) := by
  rcases le_total c b with e|e
  · exact h.sum_inc_le hc e
  have eq : target F b c = fun y => -target F c b y := by
    ext y
    unfold target increment
    ring
  rw [eq,← neg_sub]
  exact (h.sum_inc_le hb e).neg

end Aligned

end Pollock.Jensen
