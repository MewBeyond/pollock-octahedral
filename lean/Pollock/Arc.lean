module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Pollock.LogBounds

/-! The geometric sum bound for the Fourier transform of a progression. -/
@[expose] public section
noncomputable section
namespace Pollock.PrimeBox
open Complex Finset ZMod

variable {p : ℕ} [NeZero p]

theorem char_norm (z : ZMod p) : ‖stdAddChar z‖ = 1 := by
  rw [stdAddChar_apply,Circle.norm_coe]

theorem chord (t : ℝ) :
    ‖Complex.exp (2*t*I) - 1‖ = 2 * |Real.sin t| := by
  have he : Complex.exp (2*t*I)-1 =
      Complex.exp (t*I)*(Complex.exp (t*I)-Complex.exp (-(t:ℂ)*I)) := by
    rw [mul_sub,← Complex.exp_add,← Complex.exp_add,neg_mul,add_neg_cancel,
      Complex.exp_zero,show (2:ℂ)*t*I = t*I+t*I by ring]
  rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_sub_rev]
  have he' := congrArg (fun z : ℂ => ‖z‖) (Complex.ofReal_sin t)
  simp only [Complex.norm_real,Real.norm_eq_abs,Complex.sin,norm_div,norm_mul,Complex.norm_I,
    norm_ofNat,mul_one] at he'
  linarith

theorem char_repr (z : ZMod p) :
    stdAddChar z = Complex.exp (2*(↑(Real.pi * z.val/p):ℂ)*I) := by
  have he : ((z.val:ℤ):ZMod p) = z := by simp
  conv => lhs; rw [← he, stdAddChar_coe]
  push_cast
  congr 1
  ring

theorem arc_bound {z : ZMod p} (h : z.val ≤ p/2) :
    4*(z.val:ℝ) ≤ (p:ℝ)*‖stdAddChar z-1‖ := by
  have hp : (0:ℝ) < p := by exact_mod_cast (NeZero.pos p)
  have hw : (2:ℝ)*z.val ≤ p := by exact_mod_cast (show 2*z.val ≤ p by omega)
  have h₁ := Real.le_sin_mul (x := (2:ℝ)*z.val/p) (by positivity)
    ((div_le_one hp).mpr hw)
  rw [show Real.pi/2*(2*z.val/p) = Real.pi*z.val/p by ring] at h₁
  have h₂ := (div_le_iff₀ hp).mp (h₁.trans (le_abs_self _))
  rw [char_repr,chord]
  linarith

theorem char_neg_norm (z : ZMod p) : ‖stdAddChar (-z)-1‖ = ‖stdAddChar z-1‖ := by
  conv => lhs; rw [← one_mul ‖_‖,← char_norm z,← norm_mul,mul_sub,mul_one,
    ← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
  exact norm_sub_rev ..

def coeff (a m : ℕ) (z : ZMod p) : ℂ :=
  (∑ j ∈ range m, stdAddChar (-z*((a:ZMod p)+4*(j:ZMod p)))) / (p:ℂ)

theorem coeff_zero (a m : ℕ) : coeff a m (0:ZMod p) = (m:ℂ)/p := by
  simp [coeff,AddChar.map_zero_eq_one]

theorem coeff_triv (a m : ℕ) (z : ZMod p) : ‖coeff a m z‖ ≤ (m:ℝ)/p := by
  unfold coeff
  rw [norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_sum_le _ _).trans (by simp)

theorem geom_coeff (a m : ℕ) (z : ZMod p) :
    coeff a m z = stdAddChar (-z*(a:ZMod p)) * (∑ j ∈ range m, stdAddChar (-(4*z))^j) / p := by
  rw [coeff, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← AddChar.map_nsmul_eq_pow,← AddChar.map_add_eq_mul,nsmul_eq_mul]
  congr 1
  ring

theorem geom_bound (a m : ℕ) (z : ZMod p) :
    ‖coeff a m z‖ * ((p:ℝ) * ‖stdAddChar (4*z)-1‖) ≤ 2 := by
  have hp : (0:ℝ) < p := by exact_mod_cast (NeZero.pos p)
  rw [geom_coeff, norm_div, norm_mul,char_norm,one_mul,Complex.norm_natCast,
    ← mul_assoc,div_mul_cancel₀ _ hp.ne',← char_neg_norm,← norm_mul,geom_sum_mul]
  refine (norm_sub_le ..).trans ?_
  rw [norm_pow,char_norm,one_pow,norm_one]
  norm_num

theorem coeff_arc (a m : ℕ) (z u : ZMod p) (hu : u ≠ 0) (hl : u.val ≤ p/2)
    (he : u = 4*z ∨ u = -(4*z)) : ‖coeff a m z‖ ≤ 1/(2*(u.val:ℝ)) := by
  have hv := ZMod.val_pos.mpr hu
  have hh := mul_le_mul_of_nonneg_left (arc_bound hl) (norm_nonneg (coeff a m z))
  have hx : ‖stdAddChar u-1‖ = ‖stdAddChar (4*z)-1‖ := by
    rcases he with e|e
    · rw [e]
    · rw [e,char_neg_norm]
  rw [hx] at hh
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*u.val)).mpr
  linarith only [hh,geom_bound a m z]

end Pollock.PrimeBox
