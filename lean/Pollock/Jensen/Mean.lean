module

public import Pollock.Jensen.Kernel

/-! Jensen at the centre controls the absolute mean even when there is a central zero. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

def record (F : ℂ → ℂ) (z : ℂ) := log ‖F z‖
def boundary (F : ℂ → ℂ) (b R : ℝ) := circleAverage (pair b * record F) 0 R

namespace Aligned
variable {F : ℂ → ℂ} (h : Aligned F) {R b B : ℝ}
include h

theorem integrable (R : ℝ) : CircleIntegrable (record F) 0 R :=
  (h.analytic _).meromorphicOn.circleIntegrable_log_norm

theorem abs_mean (hR : 1 ≤ R)
    (hc : ∀ z : ℂ, ‖z‖ = R → log ‖F z‖ ≤ B) :
    circleAverage |record F| 0 R ≤ 2*|B|-offset F := by
  have t := h.integrable R
  have u := circleIntegrable_const (2*|B|) 0 R
  have e : circleAverage |record F| 0 R ≤
      circleAverage ((fun _ => 2*|B|) - record F) 0 R := by
    refine circleAverage_mono t.abs (u.sub t) ?_
    intro z hz
    rw [mem_sphere_zero_iff_norm,abs_of_pos (by linarith : 0 < R)] at hz
    change |log ‖F z‖| ≤ 2*|B| - log ‖F z‖
    rw [abs_le];constructor <;> linarith [hc z hz,le_abs_self B,abs_nonneg B]
  rw [circleAverage_sub u t,circleAverage_const] at e
  exact e.trans (sub_le_sub_left (h.mean_lower hR) _)

theorem pair_integrable (hb : 0 < b) (hR : b < R) :
    CircleIntegrable (pair b * record F) 0 R := by
  have ht : ‖(b:ℂ)‖ < R := by simpa [Complex.norm_real,abs_of_pos hb] using hR
  have hu : ‖(-(b:ℂ))‖ < R := by rwa [norm_neg]
  exact (h.integrable R).continuousOn_mul
    (((poisson_continuous ht).add (poisson_continuous hu)).sub continuousOn_const)

theorem majorize (hb : 0 < b) (hR : 1 ≤ R) (ht : 2*b ≤ R)
    (hc : ∀ z : ℂ, ‖z‖ = R → log ‖F z‖ ≤ B) :
    |boundary F b R| ≤ 32*b^2*(2*|B/R^2|-offset F/R^2) := by
  let k := 32*b^2/R^2
  have t := h.pair_integrable hb (by linarith : b < R)
  have u : CircleIntegrable (k • |record F|) 0 R := (h.integrable R).abs.const_smul
  have e : circleAverage |pair b * record F| 0 R ≤ circleAverage (k • |record F|) 0 R := by
    refine circleAverage_mono t.abs u (fun z hz => ?_)
    rw [mem_sphere_zero_iff_norm,abs_of_pos (by linarith : 0 < R)] at hz
    change |pair b z * record F z| ≤ k * |record F z|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (pair_bound hb ht hz) (abs_nonneg _)
  rw [circleAverage_smul,smul_eq_mul] at e
  refine (abs_circleAverage_le_circleAverage_abs.trans e).trans
    ((mul_le_mul_of_nonneg_left (h.abs_mean hR hc) (show 0 ≤ k by unfold k;positivity)).trans_eq ?_)
  rw [abs_div,abs_of_nonneg (sq_nonneg R)]
  unfold k
  ring

theorem boundary_zero (hb : 0 < b) : Tendsto (boundary F b) atTop (𝓝 0) := by
  obtain ⟨B,hB,hG⟩ := h.growth
  have v : Tendsto (fun R : ℝ => offset F/R^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have w := (((hB.abs.const_mul 2).sub v).const_mul (32*b^2))
  simp only [abs_zero,mul_zero,sub_zero] at w
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hG,eventually_ge_atTop 1,eventually_ge_atTop (2*b)] with R hR hp ht
  exact h.majorize hb hp ht hR

end Aligned

end Pollock.Jensen
