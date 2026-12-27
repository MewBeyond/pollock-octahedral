module

public import Pollock.Explicit.Profile

/-! The integrands in the gamma, zero and pole terms have a common exponential bound. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side

structure Mild (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  bound : ∀ t, 0 ≤ t → |f t| ≤ exp t

def integrate (f w : ℝ → ℝ) := ∫ t in Ioi (0:ℝ), w t*f t

namespace Profile
variable (H : Profile) {L t b : ℝ} {f : ℝ → ℝ}

def conv (f : ℝ → ℝ) (L : ℝ) := integrate f (H.window L)

theorem compact (hL : 0 ≤ L) (f : ℝ → ℝ) :
    H.conv f L = ∫ t in (0:ℝ)..L, H.f (L-t)*f t := by
  rw [conv,integrate,intervalIntegral.integral_of_le hL,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Ioc 0 L ⊆ Ioi 0 from Ioc_subset_Ioi_self) (fun t ht => ?_)]
  · exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      by rw [window,H.right (sub_nonneg.mpr ht.2)]
  have : L < t := lt_of_not_ge (fun h => ht.2 ⟨ht.1,h⟩)
  rw [window,H.left (sub_nonpos.mpr this.le),zero_mul]

theorem product_bound (hf : Mild f) (L : ℝ) (ht : 0 ≤ t) :
    ‖H.window L t*f t‖ ≤ H.C * exp (H.a*L) * radius 1 t := by
  have ha := H.large
  have hc := H.pos
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul (H.bound (L-t)) (hf.bound t ht) (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc,mul_assoc,radius,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact exp_le_exp.mpr (by nlinarith)

theorem product_ok (hf : Mild f) (L : ℝ) :
    IntegrableOn (fun t => H.window L t*f t) (Ioi 0) := by
  have h := H.continuous
  have c := hf.cont
  refine Integrable.mono' ((radius_integral one_pos 0).ok.const_mul (H.C*exp (H.a*L)))
    (Continuous.aestronglyMeasurable (by unfold window;fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact H.product_bound hf L (le_of_lt ht)

theorem conv_bound (hf : Mild f) (L : ℝ) :
    |H.conv f L| ≤ H.C * exp (H.a*L) := by
  have r := radius_integral (show (0:ℝ)<1 by norm_num) 0
  have h := norm_integral_le_of_norm_le (f := fun t => H.window L t*f t)
    (r.ok.const_mul (H.C*exp (H.a*L))) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact H.product_bound hf L (le_of_lt ht))
  rwa [Real.norm_eq_abs,integral_const_mul,r.value,radius,zero_mul,neg_zero,
    exp_zero,div_one,mul_one] at h

theorem conv_continuous (hf : Mild f) : Continuous (H.conv f) := by
  have h := H.continuous
  have c := hf.cont
  have ha : 0 ≤ H.a := by linarith [H.large]
  have hc := H.pos
  rw [continuous_iff_continuousAt]
  intro L
  refine continuousAt_of_dominated (F := fun x t => H.window x t*f t)
    (Eventually.of_forall fun _ => Continuous.aestronglyMeasurable
      (by unfold window;fun_prop)) ?_
    ((radius_integral one_pos 0).ok.const_mul (H.C*exp (H.a*(L+1))))
    (Eventually.of_forall fun t => Continuous.continuousAt (by unfold window;fun_prop))
  filter_upwards [gt_mem_nhds (lt_add_one L)] with x hx
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  refine (H.product_bound hf x (le_of_lt ht)).trans ?_
  unfold radius
  gcongr

end Profile

end Pollock.Explicit
