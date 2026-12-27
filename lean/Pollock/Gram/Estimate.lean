module

public import Mathlib.Algebra.Order.Ring.Abs
public import Pollock.Gram.Minimum

/-! Elementary determinant estimate for a trace-minimal integral Gram matrix. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
variable {A : G}

theorem sq_est {x y v : ℤ} (hx : 0 ≤ x) (hy : 2*|v| ≤ y) :
    4*x*v^2 ≤ 2*(x*y)*|v| := by
  have e := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*x*|v| by positivity)
  linear_combination e - 4*x*sq_abs v

theorem Reduced.product (h : Reduced A) : A.x*A.y*A.z ≤ 4*A.det := by
  have x := h.x.le
  have y := x.trans h.xy
  have z := y.trans h.yz
  have u := sq_est x h.u
  have v := sq_est y h.v
  have w : 4*A.z*A.w^2 ≤ A.x*A.y*A.z := by
    have h₁ := sq_est z h.w
    have h₂ := mul_le_mul_of_nonneg_left (h.w.trans h.xy) (mul_nonneg z x)
    linear_combination h₁ + h₂
  unfold G.det
  rcases le_or_gt 0 (A.u*A.v*A.w) with p|p
  · have h₁ := mul_le_mul_of_nonneg_left (h.u.trans h.yz) (mul_nonneg x y)
    have h₂ := mul_le_mul_of_nonneg_left (h.v.trans (h.xy.trans h.yz)) (mul_nonneg y x)
    linear_combination u + v + w + h₁ + h₂ + 8*p
  have aux : -8*(A.u*A.v*A.w) ≤ 2*(A.x*A.y)*|A.w| := by
    have e := mul_le_mul_of_nonneg_right
      (mul_le_mul h.v h.u (by positivity) x) (show 0 ≤ 2*|A.w| by positivity)
    have f : - (A.u*A.v*A.w) ≤ |A.u| * |A.v| * |A.w| := by
      simpa only [abs_mul] using neg_le_abs (A.u*A.v*A.w)
    linear_combination e + 8*f
  have S := mul_le_mul_of_nonneg_left (h.sum p) (mul_nonneg x y)
  have T := mul_le_mul_of_nonneg_left (show A.x+A.y ≤ 2*A.z by
    linarith [h.xy,h.yz]) (mul_nonneg x y)
  linear_combination u + v + w + aux + S + T

theorem Reduced.bounds (h : Reduced A) (det : A.det ≤ 21) :
    A.x ≤ 4 ∧ A.y ≤ 9 ∧ A.z ≤ 84 ∧ |A.u| ≤ 4 ∧ |A.v| ≤ 2 ∧ |A.w| ≤ 2 := by
  have t := h.product
  have x : 1 ≤ A.x := h.x
  have y := x.trans h.xy
  have z := y.trans h.yz
  have xy := h.xy
  have yz := h.yz
  have X : A.x ≤ 4 := by
    by_contra! hx
    have hy := hx.trans_le xy
    have hz := hy.trans_le yz
    have T := Int.mul_le_mul_of_nonneg_right (show 25 ≤ A.x*A.y by nlinarith) (by omega : 0 ≤ A.z)
    omega
  have prod := Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_right x (show 0 ≤ A.y by omega)) (show 0 ≤ A.z by omega)
  rw [one_mul] at prod
  have T := Int.mul_le_mul_of_nonneg_right y (show 0 ≤ A.z by omega)
  rw [one_mul] at T
  have Y : A.y ≤ 9 := by nlinarith
  have := h.u
  have := h.v
  have := h.w
  omega

end Pollock.Gram
