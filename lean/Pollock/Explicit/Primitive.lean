module

public import Pollock.Explicit.Derivative

/-! A compact exponential ramp and the primitive giving the unsmoothed residue at either type of pole. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side Chandee.Contour
namespace Resolvent

def test (l u t : ℝ) := max (l-t) 0 * exp (-(u*t))

theorem test_eq {u : ℝ} (hu : 0 < u) (l t : ℝ) :
    exp (-(u*l)) * (tilted hu).window l t = test l u t := by
  change exp (-(u*l)) * (max (l-t) 0*exp (u*max (l-t) 0)) = _
  rw [test]
  rcases le_total t l with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),mul_left_comm,← exp_add]
    ring_nf
  rw [max_eq_right (sub_nonpos.mpr h),zero_mul,mul_zero,zero_mul]

theorem test_zero {l : ℝ} (hl : 0 < l) (u : ℝ) : test l u 0 = l := by
  simp [test,max_eq_left hl.le]

theorem identity {I J : Type} [Countable I] [Countable J] {D : Data I J}
    (R : D.Ray) {l u : ℝ} (hl : 0 < l) (hu : 0 < u) : D.Identity (test l u) :=
  Data.Identity.congr R ((R.formula (tilted hu) hl).scale (exp (-(u*l))))
    fun t _ => test_eq hu l t

def antiderivative (l z t : ℂ) := Complex.exp (z*t) * ((l-t)/z+1/z^2)

theorem primitive (l : ℂ) {z : ℂ} (hz : z ≠ 0) (t : ℂ) :
    HasDerivAt (antiderivative l z) ((l-t)*Complex.exp (z*t)) t := by
  have a := ((hasDerivAt_id' t).const_mul z).cexp
  have d := (((hasDerivAt_id' t).const_sub l).div_const z).add_const (1/z^2)
  convert a.mul d using 1
  · rfl
  field_simp
  ring

variable {l u : ℝ} {w : ℂ}

theorem integral (l : ℝ) (hu : 0 < u) (hw : w.re ≤ 0) :
    (∫ t in (0:ℝ)..l, (((l:ℂ)-t)*Complex.exp ((w-u)*t)).re) =
      l*K w u + dK w u + term l u w := by
  have hd := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (distinct hw hu)))
  have x := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := l)
    (fun t _ => (primitive l hd t).real_of_complex)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [x,K,dK,term]
  simp only [antiderivative,sub_self,zero_div,zero_add,Complex.ofReal_zero,
    sub_zero,mul_zero,Complex.exp_zero,one_mul]
  have h (z : ℂ) : ((l:ℂ)*z).re = l*z.re := by simp [Complex.mul_re]
  rw [← h,← Complex.add_re,← Complex.add_re,← Complex.sub_re]
  congr 1
  rw [show (u:ℂ)-w = -(w-u) by ring]
  field_simp
  ring

end Resolvent

end Pollock.Explicit
