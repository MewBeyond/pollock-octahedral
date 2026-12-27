module

public import Pollock.Explicit.Convolution

/-! Laplace transformation in the width. The product of two integrable exponentials justifies Fubini. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side
namespace Profile
variable (H : Profile) {b : ℝ} {f : ℝ → ℝ}

abbrev rayMeasure := volume.restrict (Ioi (0:ℝ))

theorem absolute (hb : H.a < b) (hf : Mild f) :
    Integrable (Function.uncurry
      (fun L t => exp (-(b*L)) * (H.window L t * f t))) (rayMeasure.prod rayMeasure) := by
  have h := H.continuous
  have c := hf.cont
  have hi := ((radius_integral (sub_pos.mpr hb) 0).ok.const_mul H.C).mul_prod
    (radius_integral one_pos 0).ok
  refine hi.mono' (Continuous.aestronglyMeasurable
    (by unfold Function.uncurry window;fun_prop)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ))))] with z hz
  rcases z with ⟨L,t⟩
  change ‖exp (-(b*L)) * (H.window L t * f t)‖ ≤ H.C * radius (b-H.a) L * radius 1 t
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (H.product_bound hf L (le_of_lt hz)) (exp_pos _).le).trans_eq ?_
  rw [← mul_assoc,mul_left_comm (exp _),← exp_add]
  unfold radius
  ring_nf

theorem transmute {v : ℝ} (hb : H.a < b) (hf : Mild f) (he : Eval 0 (weight b f) v) :
    Eval 0 (weight b (H.conv f)) (H.mass b*v) := by
  refine ⟨integrable_weight (H.conv_continuous hf).continuousOn
    (fun L _ => H.conv_bound hf L) hb,?_⟩
  have h := integral_integral_swap (H.absolute hb hf)
  simp_rw [integral_const_mul] at h
  unfold weight conv integrate
  rw [h,← he.value,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change (∫ L in Ioi (0:ℝ), exp (-(b*L)) * (H.window L t * f t)) = H.mass b * weight b f t
  simp_rw [← mul_assoc,window]
  rw [integral_mul_const,H.shifted b (le_of_lt ht),weight,mul_assoc]

end Profile

end Pollock.Explicit
