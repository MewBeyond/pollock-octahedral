module

public import Pollock.Jensen.Divisor

/-! Cancellation of the first-order boundary term in the two Poisson kernels. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

def pair (b : ℝ) (z : ℂ) := poissonKernel 0 b z + poissonKernel 0 (-b) z - 2

variable {R b : ℝ} {z : ℂ}

theorem denominator {x : ℝ} (hb : 0 < b) (hR : 2*b ≤ R) (hx : x^2 ≤ R^2) :
    R^4/4 ≤ (R^2+b^2-2*x*b)*(R^2+b^2+2*x*b) := by
  have h : R^2/2 ≤ R^2-b^2 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ 2*b) hR 2
    nlinarith
  have a := pow_le_pow_left₀ (by positivity : 0 ≤ R^2/2) h 2
  nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg b)]

theorem rational {x : ℝ} (hb : 0 < b) (hR : 2*b ≤ R) (hx : x^2 ≤ R^2) :
    |(R^2-b^2)/(R^2+b^2-2*x*b) + (R^2-b^2)/(R^2+b^2+2*x*b) - 2| ≤
      32*b^2/R^2 := by
  have hp : 0 < R := by linarith
  have hd := denominator hb hR hx
  have hq := lt_of_lt_of_le (show 0 < R^4/4 by positivity) hd
  have h : (R^2-b^2)/(R^2+b^2-2*x*b) + (R^2-b^2)/(R^2+b^2+2*x*b) - 2 =
      4*b^2*(2*x^2-R^2-b^2)/((R^2+b^2-2*x*b)*(R^2+b^2+2*x*b)) := by
    obtain ⟨u,v⟩ := mul_ne_zero_iff.mp hq.ne'
    rw [div_add_div _ _ u v,sub_eq_iff_eq_add,div_eq_iff hq.ne',add_mul,div_mul_cancel₀ _ hq.ne']
    ring
  rw [h,abs_div,abs_mul,abs_of_pos (by positivity : 0 < 4*b^2),abs_of_pos hq]
  have ht : |2*x^2-R^2-b^2| ≤ 2*R^2 := by
    rw [abs_le];constructor <;> nlinarith [sq_nonneg x]
  calc
    _ ≤ 4*b^2*(2*R^2)/(R^4/4) := by gcongr
    _ = _ := by field_simp;ring

theorem square (z : ℂ) (b : ℝ) :
    ‖z-b‖^2 = ‖z‖^2+b^2-2*z.re*b := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem pair_bound (hb : 0 < b) (hR : 2*b ≤ R) (hz : ‖z‖ = R) :
    |pair b z| ≤ 32*b^2/R^2 := by
  have hx := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2
  rw [sq_abs,hz] at hx
  simp only [pair,poissonKernel_def,sub_zero,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,← Complex.ofReal_neg,square,hz]
  convert rational hb hR hx using 1
  ring_nf

theorem poisson_continuous {w : ℂ} (h : ‖w‖ < R) :
    ContinuousOn (poissonKernel 0 w) (sphere 0 |R|) := by
  simp only [funext (poissonKernel_def 0 w),sub_zero]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro z hz
  refine pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ?_))
  intro he
  subst z
  rw [mem_sphere_zero_iff_norm] at hz
  linarith [le_abs_self R]

end Pollock.Jensen
