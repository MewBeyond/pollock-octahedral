module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Evaluate the archimedean quotient by a radial test. The self-dual
    additive densities are 2 and 1, respectively. In the real denominator
    the factor 2 counts the signs. -/
@[expose] public section
noncomputable section
namespace Pollock.Torus.Infinite
open MeasureTheory Complex Set

def test (r : ℝ) := r^2*Real.exp (-(r^2))

def plane := 2*‖Gammaℂ 1‖ * ∫ z : ℂ, test ‖z‖ / ‖z‖^2

def line := 2*‖Gammaℝ 1‖ * ∫ r in Ioi (0:ℝ), test r / r

def quotient := plane / line

theorem plane_integral :
    (∫ z : ℂ, test ‖z‖ / ‖z‖^2) = Real.pi := by
  have e := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := ℂ) (by norm_num : (0:ℝ) < 1)
  norm_num [Complex.finrank_real_complex] at e
  refine Eq.trans (integral_congr_ae ?_) e
  filter_upwards [volume.ae_ne (0:ℂ)] with z hz
  unfold test
  rw [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))]

theorem line_integral :
    (∫ r in Ioi (0:ℝ), test r / r) = 1/2 := by
  have t := integral_mul_cexp_neg_mul_sq (by norm_num : 0 < (1:ℂ).re)
  have h : (∫ r in Ioi (0:ℝ), r*Real.exp (-(r^2))) = 1/2 := by
    rw [← Complex.ofReal_inj]
    change Complex.ofRealLI (∫ r in Ioi (0:ℝ), r*Real.exp (-(r^2))) = _
    rw [← Complex.ofRealLI.integral_comp_comm]
    change (∫ r in Ioi (0:ℝ), ((r*Real.exp (-(r^2)):ℝ):ℂ)) = _
    simpa [one_div] using t
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  have he : 0 < x := hx
  unfold test
  field_simp

theorem multiplicative : plane = 2 ∧ line = 1 := by
  rw [plane,line,plane_integral,line_integral,Gammaℂ_one,Gammaℝ_one,
    norm_div,norm_one,Complex.norm_of_nonneg Real.pi_pos.le]
  constructor <;> field_simp

theorem volume_two : quotient = 2 := by
  rw [quotient,multiplicative.1,multiplicative.2,div_one]

end Pollock.Torus.Infinite
