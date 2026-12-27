module

public import Pollock.Explicit.Primitive

/-! Real parts of the primitive at a critical-line zero and a negative archimedean shift. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side Chandee.Contour
namespace Resolvent

variable {l u r : ℝ} {w : ℂ}

theorem compact (hl : 0 < l) (u : ℝ) (f : ℝ → ℝ) :
    integrate f (test l u) = (∫ t in (0:ℝ)..l, (l-t)*exp (-(u*t))*f t) := by
  rw [integrate,intervalIntegral.integral_of_le hl.le,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Ioc 0 l ⊆ Ioi 0 from Ioc_subset_Ioi_self) (fun t ht => ?_)]
  · exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
      rw [test,max_eq_left (sub_nonneg.mpr ht.2)]
  have : l < t := lt_of_not_ge (fun h => ht.2 ⟨ht.1,h⟩)
  rw [test,max_eq_right (sub_nonpos.mpr this.le),zero_mul,zero_mul]

theorem complex_integrand (l u t : ℝ) (w : ℂ) :
    (((l:ℂ)-t)*Complex.exp ((w-u)*t)).re =
      (l-t)*exp ((w.re-u)*t)*cos (t*w.im) := by
  simp [Complex.mul_re,Complex.exp_re,Complex.mul_im]
  ring_nf

theorem eval_complex (hl : 0 < l) (hu : 0 < u) (hw : w.re = 0) :
    integrate (wave w.im) (test l u) = l*K w u + dK w u + term l u w := by
  rw [compact hl,← integral l hu hw.le]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [complex_integrand,hw,zero_sub,neg_mul,wave]

theorem eval_real (hl : 0 < l) (hu : 0 < u) (hr : 0 < r) :
    integrate (radius r) (test l u) =
      l*K (-(r:ℂ)) u+dK (-(r:ℂ)) u + term l u (-(r:ℂ)) := by
  have h : (-(r:ℂ)).re ≤ 0 := by simpa using hr.le
  rw [compact hl,← integral l hu h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [complex_integrand]
  simp only [Complex.neg_re,Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,
    neg_zero,mul_zero,cos_zero,mul_one,radius,mul_assoc,← exp_add]
  ring_nf

theorem eval_shift (hl : 0 < l) (hu : 0 < u) (hr : 0 < r) :
    laplace r (test l u) = l*(1/r - K (-(r:ℂ)) u) -
      dK (-(r:ℂ)) u - term l u (-(r:ℂ)) := by
  have ok := ((tilted hu).product_ok (mild_radius hr) l).const_mul (exp (-(u*l)))
  have hi : IntegrableOn (fun t => test l u t * radius r t) (Ioi 0) :=
    IntegrableOn.congr_fun ok (fun t _ => by simp only [← mul_assoc,test_eq hu]) measurableSet_Ioi
  have h := radius_integral hr 0
  have rv := eval_real hl hu hr
  unfold integrate at rv
  have he := integral_sub (h.ok.mul_const l) hi
  rw [integral_mul_const,h.value,show radius r 0 = 1 by simp [radius],
    rv] at he
  have hx := setIntegral_congr_fun (μ := volume) (s := Ioi (0:ℝ))
    (f := fun t => radius r t*(test l u 0-test l u t))
    (g := fun t => radius r t*l-test l u t*radius r t) measurableSet_Ioi
    (fun t _ => by rw [test_zero hl];ring)
  rw [laplace,hx,he]
  ring

end Resolvent

end Pollock.Explicit
