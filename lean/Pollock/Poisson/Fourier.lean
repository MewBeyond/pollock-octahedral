module

public import Pollock.Poisson.Laplace

/-! Invert the compact transform. The test is defined by an integral,
    including at the removable singularities of its rational formula. -/
@[expose] public section
noncomputable section
namespace Pollock.Poisson
open Real Set Side

def test (s : Side) (l a : ℝ) (v : ℂ) :=
  ∫ u in (0:ℝ)..l, (s.transform l a u:ℂ) * Complex.cos (u*v)

def primitive (a v t : ℝ) := exp (a*t) * (a*cos (t*v) + v*sin (t*v)) / (a^2+v^2)

theorem primitive_deriv {a : ℝ} (h : a ≠ 0) (v t : ℝ) :
    HasDerivAt (primitive a v) (exp (a*t)*cos (t*v)) t := by
  have d := (hasDerivAt_id' t).mul_const v
  have dh := ((hasDerivAt_id' t).const_mul a).exp
  have p : 0 < a^2 + v^2 := by positivity
  unfold primitive
  convert (dh.mul ((d.cos.const_mul a).add (d.sin.const_mul v))).div_const (a^2+v^2) using 1
  simp only [Pi.add_apply]
  field_simp
  ring

variable {a l : ℝ}

theorem right_end (l a : ℝ) :
    radius l a ^ 2 * exp (a*l) = radius l a := by
  rw [radius,sq,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]

theorem integrand (s : Side) (l a v u : ℝ) (hu : u ≤ l) :
    s.transform l a u * cos (u*v) =
    (exp (-a*u) * cos (u*v) - radius l a ^ 2 * (exp (a*u)*cos (u*v))) /
      (1+s.sign*radius l a)^2 := by
  rcases lt_or_eq_of_le hu with h|rfl
  · rw [transform,ite_eq_left h,neg_mul]
    ring
  simp only [transform,lt_self_iff_false,ite_false,zero_mul,neg_mul,← mul_assoc,
    right_end,show exp (-(a*u)) = radius u a by rfl,sub_self,zero_div]

theorem inversion (s : Side) (hl : 0 < l) (ha : 0 < a) (v : ℝ) :
    (∫ u in (0:ℝ)..l, s.transform l a u * cos (u*v)) = s.comp l a v := by
  have f : Continuous (fun u => exp (-a*u)*cos (u*v)) := by fun_prop
  have g : Continuous (fun u => exp (a*u)*cos (u*v)) := by fun_prop
  have w : Continuous (fun u => radius l a^2 * (exp (a*u)*cos (u*v))) := by fun_prop
  have t := intervalIntegral.integral_congr (a := 0) (b := l)
    (μ := MeasureTheory.volume) (f := fun u => s.transform l a u*cos (u*v))
    (g := fun u => (exp (-a*u) * cos (u*v) -
      radius l a ^ 2 * (exp (a*u)*cos (u*v))) / (1+s.sign*radius l a)^2)
    (fun u hu => integrand s l a v u ((uIcc_of_le hl.le) ▸ hu : u ∈ Icc 0 l).2)
  rw [t,intervalIntegral.integral_div,
    intervalIntegral.integral_sub (f.intervalIntegrable _ _)
      (w.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive_deriv (neg_ne_zero.mpr ha.ne') v t)
      (f.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive_deriv ha.ne' v t)
      (g.intervalIntegrable _ _)]
  simp only [primitive,mul_zero,zero_mul,exp_zero,sin_zero,cos_zero,neg_mul,
    show exp (-(a*l)) = radius l a by rfl,neg_sq,comp,base]
  rw [mul_sub (radius l a ^ 2),← mul_div_assoc,← mul_assoc (radius l a ^ 2),right_end]
  ring

theorem real_test (s : Side) (hl : 0 < l) (ha : 0 < a) (v : ℝ) :
    test s l a v = (s.comp l a v : ℂ) := by
  rw [test,← inversion s hl ha,← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_mul,Complex.ofReal_cos]

theorem ordinate {z : ℂ} (h : z.re = 1/2) :
    (z-1/2)/Complex.I = (z.im:ℂ) := by
  rw [Complex.div_I]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,h]

theorem hadamard_term {z : ℂ} (h : z.re = 1/2) (a : ℝ) :
    ((1/2+(a:ℂ)-z)⁻¹).re = base a z.im := by
  rw [Complex.inv_re,Complex.normSq_apply,base]
  norm_num [h]
  ring

end Pollock.Poisson
