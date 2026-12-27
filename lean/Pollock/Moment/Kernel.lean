module

public import Pollock.Moment.Transform

/-! Evaluate the inverse transform on the real line and at the
    imaginary argument of the zeta poles. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment.Tent
open Real MeasureTheory

def kernel (F : ℝ → ℝ) (v : ℝ) := inverse F (fun t => cos (t*v))
def atPole (F : ℝ → ℝ) := inverse F (fun t => cosh (t/2))

theorem half_of_derivative (f g : ℝ → ℝ) (hf : Continuous f)
    (hd : ∀ t, HasDerivAt g ((1-t/h)*f t) t) : half f = g h - g 0 := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ?_
  exact (show Continuous (fun t : ℝ => (1-t/h)*f t) by fun_prop).intervalIntegrable _ _

theorem linear_deriv (t : ℝ) : HasDerivAt (fun u : ℝ => 1-u/h) (-(1/h)) t := by
  exact ((hasDerivAt_id' t).div_const h).const_sub 1

theorem half_zero : half (fun _ => 1) = h/2 := by
  have hh := hpos
  rw [half_of_derivative _ (fun t => t - t^2/(2*h)) continuous_const]
  · field_simp
    ring
  intro t
  convert (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const (2*h)) using 1
  norm_num
  ring

theorem half_real (v : ℝ) : half (fun t => cos (t*v)) = light v := by
  by_cases hv : v=0
  · simp [hv,light,half_zero]
  have hh := hpos
  rw [half_of_derivative _ (fun t => (1-t/h)*sin (t*v)/v - cos (t*v)/(h*v^2)) (by fun_prop)]
  · simp only [light,ite_eq_right hv,zero_mul,sin_zero,cos_zero]
    field_simp
    ring
  intro t
  have ht := (hasDerivAt_id' t).mul_const v
  convert (((linear_deriv t).mul ht.sin).div_const v).sub
    (ht.cos.div_const (h*v^2)) using 1
  field_simp
  ring

theorem half_pole : half (fun t => cosh (t/2)) = pole := by
  have hh := hpos
  rw [half_of_derivative _ (fun t => (1-t/h)*sinh (t/2)*2 + cosh (t/2)*4/h) (by fun_prop)]
  · simp only [pole,zero_div,sinh_zero,cosh_zero]
    field_simp
    ring
  intro t
  have ht := (hasDerivAt_id' t).div_const 2
  convert (((linear_deriv t).mul ht.sinh).mul_const 2).add
    ((ht.cosh.mul_const 4).div_const h) using 1
  field_simp
  ring

theorem real_test (ε x v : ℝ) :
    kernel (transform ε x) v = light v * (1 + ε * cos (center x*v)) := by
  have eq : law (fun t => cos (t*v)) := by
    intro a t
    dsimp only
    rw [add_mul,add_mul,neg_mul,cos_add,cos_add,cos_neg,sin_neg]
    ring
  rw [kernel,inversion (by fun_prop) eq (by simp) (fun _ => by simp),half_real]

theorem pole_test (ε x : ℝ) :
    atPole (transform ε x) = pole * (1 + ε * cosh (center x/2)) := by
  have eq : law (fun t => cosh (t/2)) := by
    intro a t
    dsimp only
    rw [add_div,add_div,neg_div,cosh_add,cosh_add,cosh_neg,sinh_neg]
    ring
  rw [atPole,inversion (by fun_prop) eq (by simp) (fun _ => by simp [neg_div]),half_pole]

end Pollock.Moment.Tent
