module

public import Pollock.Cusp.Dual
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! The one-dimensional Poisson formula with translation and modulation.
    The real weight is kept out of the complex square root so that the
    constant can later be compared across different diagonalizations. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel.Jacobi

open Real Complex

def bell (a : ℂ) (r x : ℝ) := cexp (-π * a * r * (x:ℂ)^2)
def wave (t x : ℝ) := cexp (2*π*I*t*x)
def factor (a : ℂ) (r : ℝ) := 1/(a ^ (1/2:ℂ) * ↑(√r))

@[simp] theorem wave_zero (x : ℝ) : wave 0 x = 1 := by simp [wave]
@[simp] theorem wave_base (x : ℝ) : wave x 0 = 1 := by simp [wave]

theorem wave_add (t x y : ℝ) : wave t (x+y) = wave t x * wave t y := by
  simp [wave,mul_add,Complex.exp_add]

theorem add_wave (s t x : ℝ) : wave (s+t) x = wave s x * wave t x := by
  simp [wave,mul_add,add_mul,Complex.exp_add]

theorem wave_mul (t x y : ℝ) : wave t (x*y) = wave (x*t) y := by
  unfold wave
  push_cast
  congr 1
  ring

@[simp] theorem norm_wave (t x : ℝ) : ‖wave t x‖ = 1 := by
  simp [wave,Complex.norm_exp]

theorem norm_bell (a : ℂ) (r x : ℝ) : ‖bell a r x‖ = rexp (-π*a.re*r*x^2) := by
  simp [bell,Complex.norm_exp,← Complex.ofReal_pow]

theorem factor_eq (a : ℂ) {r : ℝ} (hr : 0 < r) :
    1 / (a*r) ^ (1/2:ℂ) = factor a r := by
  rw [factor,Real.sqrt_eq_rpow,Complex.ofReal_cpow hr.le,Complex.mul_ofReal_cpow _ hr.le]
  push_cast
  rfl

theorem norm_factor (a : ℂ) (r : ℝ) :
    ‖factor a r‖ = 1 / (√‖a‖ * √r) := by
  rw [factor,norm_div,norm_mul,norm_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow ‖a‖,← Complex.norm_cpow_real]
  push_cast
  rfl

theorem inv_pos {a : ℂ} (ha : 0 < a.re) : 0 < (a⁻¹).re := by
  rw [Complex.inv_re]
  exact div_pos ha (Complex.normSq_pos.mpr (by intro e; simp [e] at ha))

theorem line {a : ℂ} (ha : 0 < a.re) {r : ℝ} (hr : 0 < r) (x t : ℝ) :
    (∑' n : ℤ, bell a r (n+x) * wave t (n+x)) =
      factor a r * ∑' k : ℤ, bell a⁻¹ r⁻¹ (k-t) * wave k x := by
  let b : ℂ := I*t - a*r*x
  let C := bell a r x * wave t x
  have hp : 0 < (a*r).re := by rw [Complex.mul_re]; simp [mul_pos ha hr]
  have e (n : ℤ) : bell a r (n+x) * wave t (n+x) =
      C * cexp (-π*(a*r)*n^2 + 2*π*b*n) := by
    unfold C bell wave b
    simp only [← Complex.exp_add]
    push_cast
    congr 1
    ring
  have f (k : ℤ) : C * cexp (-π/(a*r)*((k:ℂ)+I*b)^2) =
      bell a⁻¹ r⁻¹ (k-t) * wave k x := by
    have h : I*b = -(t:ℂ)-I*a*r*x := by
      unfold b
      rw [mul_sub,← mul_assoc I I,I_mul_I]
      ring
    rw [h]
    unfold C bell wave
    simp only [← Complex.exp_add]
    push_cast
    congr 1
    have hn : a ≠ 0 := by intro h; simp [h] at ha
    have rn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
    ring_nf
    rw [I_sq]
    ring
  simp_rw [e]
  rw [tsum_mul_left,Complex.tsum_exp_neg_quadratic hp b,factor_eq a hr,
    mul_left_comm C,← tsum_mul_left]
  simp_rw [f]

end Pollock.Waibel.Jacobi
