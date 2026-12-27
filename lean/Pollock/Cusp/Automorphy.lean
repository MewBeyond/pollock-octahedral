module

public import Pollock.Cusp.Split
public import Pollock.Cusp.Lift

/-! The absolute automorphy factor of weight 3/2 and the transformed
    complex parameter in the shifted theta formula. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel

open scoped MatrixGroups
open Real Complex Jacobi

def theta (q : Integral) (z : ℂ) := ∑' v, direct q (-2*I*z) v

def coordinate (x t : ℝ) := (t:ℂ) + I*↑(x+43/50)

theorem height (x t : ℝ) : (coordinate x t).im = x+43/50 := by simp [coordinate]

variable {N d : ℕ} {r : Bottom N d}

namespace Row.Lift

def den (p : Lift r) (z : ℂ) : ℂ := p.c*z+p.A 1 1
def move (p : Lift r) (z : ℂ) : ℂ := (p.A 0 0*z+p.A 0 1)/p.den z
def norming (p : Lift r) (z : ℂ) := (√‖p.den z‖)^3
def slash (p : Lift r) (q : Integral) (z : ℂ) := theta q (p.move z) / (p.norming z:ℂ)
def parameter (p : Lift r) (z : ℂ) := 2*I/(p.c*p.den z)
def lambda (p : Lift r) (z : ℂ) := p.parameter z * p.c^2
def constant (p : Lift r) (z : ℂ) := gain (p.lambda z) / (p.norming z:ℂ)

variable (p : Lift r) {z : ℂ}

theorem den_im (p : Lift r) (z : ℂ) : (p.den z).im = (p.c:ℝ)*z.im := by
  simp [den]

theorem nz (hz : 0 < z.im) : p.den z ≠ 0 := by
  have h := p.den_im z
  have hc := p.pos
  intro e
  rw [e,zero_im] at h
  exact (mul_pos (by positivity : 0 < (p.c:ℝ)) hz).ne h

theorem parameter_re (hz : 0 < z.im) : 0 < (p.parameter z).re := by
  have hc := p.pos
  unfold parameter
  have ht : 0 < ((p.c:ℂ)*p.den z).im := by
    simp only [mul_im,natCast_re,natCast_im,den_im,zero_mul,add_zero]
    positivity
  have hn := mul_ne_zero (by exact_mod_cast hc.ne' : (p.c:ℂ) ≠ 0) (p.nz hz)
  simp only [div_re,mul_re 2 I,mul_im 2 I,I_re,I_im,im_ofNat,re_ofNat,mul_zero,
    zero_mul,zero_div,zero_sub,neg_zero,zero_add,add_zero]
  exact div_pos (mul_pos (by norm_num) ht) (Complex.normSq_pos.mpr hn)

theorem arg (hz : 0 < z.im) :
    -2*I*p.move z = matrixArg (p.parameter z) (p.A 0 0) p.c := by
  have h : (p.A 0 0:ℂ)*p.A 1 1-p.A 0 1*p.c = 1 := by
    have w := p.A.property
    rw [Matrix.det_fin_two,p.lower] at w
    rw [← Int.cast_natCast,← Int.cast_mul,← Int.cast_mul,← Int.cast_sub,w,Int.cast_one]
  have hn := p.nz hz
  have hc : (p.c:ℂ) ≠ 0 := by exact_mod_cast p.pos.ne'
  rw [move,matrixArg,parameter]
  field_simp
  unfold den
  linear_combination h

theorem lambda_eq (hz : 0 < z.im) : p.lambda z = 2*I*p.c/p.den z := by
  have hn := p.nz hz
  have hc : (p.c:ℂ) ≠ 0 := by exact_mod_cast p.pos.ne'
  rw [lambda,parameter]
  field_simp

theorem shift_re (hz : 0 < z.im) : ((p.lambda z)⁻¹).re = z.im/2 := by
  rw [p.lambda_eq hz,inv_div,div_re]
  have hc := p.pos
  simp [Complex.normSq_mul,den_im]
  field_simp

theorem constant_norm (hz : 0 < z.im) :
    ‖p.constant z‖ = 1/(√((p.c:ℝ)^3)*√59280) := by
  have hc := p.pos
  have hd := norm_pos_iff.mpr (p.nz hz)
  rw [constant,norm_div,gain_norm,p.lambda_eq hz,norm_div,norm_mul,norm_mul,
    Complex.norm_natCast,Complex.norm_I,Complex.norm_ofNat,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold norming; positivity),
    norming,Real.sqrt_div (by positivity),Real.sqrt_mul (by norm_num)]
  have h (x : ℝ) (hx : 0 < x) : √(x^3) = (√x)^3 := by
    rw [pow_succ,Real.sqrt_mul (by positivity),Real.sqrt_sq hx.le,pow_succ,
      Real.sq_sqrt hx.le]
  have e : √59280 = (√2)^3 * √7410 := by
    rw [← h _ (by norm_num),← Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2^3)]
    norm_num
  rw [h _ (by positivity),e]
  field_simp

def coefficient (p : Lift r) (q : Integral) (z : ℂ) (v : Triple ℤ) :=
  p.constant z * dual q (p.lambda z)⁻¹ v

theorem coefficient_zero (p : Lift r) (q : Integral) (z : ℂ) :
    p.coefficient q z 0 = p.constant z := by
  simp [coefficient,dual,heat,Integral.frequency_zero]

theorem coefficient_norm (q : Integral) {x : ℝ} (hx : 0 < x) (t : ℝ) (v : Triple ℤ) :
    ‖p.coefficient q (coordinate x t) v‖ =
      gaussian x (q.frequency v) / (√((p.c:ℝ)^3)*√59280) := by
  have hz : 0 < (coordinate x t).im := by rw [height]; linarith
  rw [coefficient,norm_mul,p.constant_norm hz,dual,norm_heat,p.shift_re hz,height,
    one_div,inv_mul_eq_div,gaussian,speed]
  congr 2
  ring

instance ne (p : Lift r) : NeZero p.c := ⟨p.pos.ne'⟩

theorem transformation {q : Integral} (g : Genus q) (hz : 0 < z.im) :
    HasSum (fun v => q.gauss (p.A 0 0 : ZMod p.c) (linear p.c v) * p.coefficient q z v)
      (p.slash q z) := by
  rw [slash,theta,p.arg hz,div_eq_inv_mul]
  apply ((Jacobi.split g (p.parameter_re hz) (p.A 0 0) p.c).mul_left _).congr_fun
  intro v
  unfold coefficient constant lambda
  ring

end Row.Lift
end Pollock.Waibel
