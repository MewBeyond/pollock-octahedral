module

public import Pollock.Explicit.Poisson
public import Pollock.Contour.Smoothed

/-! A single resolvent and its derivative for the zeros and the archimedean factors. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side
namespace Resolvent

def K (w : ℂ) (u : ℝ) := ((u-w)⁻¹ : ℂ).re
def dK (w : ℂ) (u : ℝ) := (-1/((u:ℂ)-w)^2).re

variable {w : ℂ} {u a r : ℝ}

theorem distinct (hw : w.re ≤ 0) (hu : 0 < u) : (u:ℂ)-w ≠ 0 := by
  intro h
  have he := congrArg Complex.re (sub_eq_zero.mp h)
  simp only [Complex.ofReal_re] at he
  linarith

theorem slope (hw : w.re ≤ 0) (hu : 0 < u) : HasDerivAt (K w) (dK w u) u :=
  (((hasDerivAt_id' (u:ℂ)).sub_const w).fun_inv (distinct hw hu)).real_of_complex

theorem norm_bound (w : ℂ) (u : ℝ) :
    ‖dK w u‖ ≤ 1/((u-w.re)^2+w.im^2) := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_div,norm_neg,norm_one,norm_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [sq]

theorem vertical (h : w.re = 0) (u : ℝ) : K w u = base u w.im := by
  simp [K,Complex.inv_re,Complex.normSq_apply,base,h,sq]

theorem vertical_le (h : w.re = 0) (ha : 0 < a) (hu : a ≤ u) :
    ‖dK w u‖ ≤ base a w.im / a := by
  refine (norm_bound w u).trans ?_
  rw [h,sub_zero,base,div_right_comm,div_self ha.ne']
  gcongr

theorem negative (r u : ℝ) : K (-(r:ℂ)) u = 1/(r+u) := by
  rw [K,sub_neg_eq_add,← Complex.ofReal_add,← Complex.ofReal_inv,Complex.ofReal_re,
    add_comm,one_div]

theorem real_le (hr : 0 < r) (hu : 0 ≤ u) : ‖dK (-(r:ℂ)) u‖ ≤ 1/r^2 := by
  refine (norm_bound _ u).trans ?_
  simp only [Complex.neg_re,Complex.ofReal_re,sub_neg_eq_add,Complex.neg_im,
    Complex.ofReal_im,neg_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
  gcongr
  linarith

end Resolvent

end Pollock.Explicit
