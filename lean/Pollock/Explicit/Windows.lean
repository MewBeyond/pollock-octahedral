module

public import Pollock.Explicit.Linear
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The three profiles for the tent, Poisson comparison and smoothed logarithmic derivative. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side

def ramp : Profile where
  f x := x
  d _ := 1
  g _ := 0
  a := 2
  C := 1
  large := le_rfl
  pos := one_pos
  zero := rfl
  first := hasDerivAt_id'
  second t := hasDerivAt_const t 1
  smooth := continuous_const
  convex _ _ := le_rfl
  fBound x hx := ⟨hx,by linarith [add_one_le_exp (2*x)]⟩
  dBound x hx := ⟨zero_le_one,by linarith [add_one_le_exp (2*x)]⟩

theorem cosh_upper {x : ℝ} (h : 0 ≤ x) : cosh x ≤ exp x := by
  rw [cosh_eq]; linarith [exp_le_exp.mpr (neg_le_self h)]

theorem increase {x u : ℝ} (h : 0 ≤ x) : exp (u*x) ≤ exp ((u+2)*x) :=
  exp_le_exp.mpr (by nlinarith)

def hyperbolic {u : ℝ} (hu : 0 < u) : Profile where
  f x := sinh (u*x)
  d x := cosh (u*x)*u
  g x := sinh (u*x)*u*u
  a := u+2
  C := u+1
  large := by linarith
  pos := by positivity
  zero := by simp
  first t := by simpa using! ((hasDerivAt_id' t).const_mul u).sinh
  second t := by simpa using! (((hasDerivAt_id' t).const_mul u).cosh.mul_const u)
  smooth := by fun_prop
  convex x h := by
    have := sinh_nonneg_iff.mpr (mul_nonneg hu.le h)
    positivity
  fBound x hx := by
    refine ⟨sinh_nonneg_iff.mpr (mul_nonneg hu.le hx),?_⟩
    rw [sinh_eq]
    exact (show (exp (u*x)-exp (-(u*x)))/2 ≤ exp (u*x) by
      linarith [exp_pos (u*x),exp_pos (-(u*x))]).trans ((increase hx).trans
        (le_mul_of_one_le_left (exp_pos _).le (by linarith)))
  dBound x hx := by
    refine ⟨mul_nonneg (cosh_pos _).le hu.le,?_⟩
    rw [mul_comm]
    exact mul_le_mul (by linarith) ((cosh_upper (mul_nonneg hu.le hx)).trans
      (increase hx)) (cosh_pos _).le (by linarith)

def tilted {u : ℝ} (hu : 0 < u) : Profile where
  f x := x*exp (u*x)
  d x := (1+u*x)*exp (u*x)
  g x := u*(2+u*x)*exp (u*x)
  a := u+2
  C := u+1
  large := by linarith
  pos := by positivity
  zero := by simp
  first t := by
    convert ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_mul u).exp) using 1
    ring
  second t := by
    have h := (hasDerivAt_id' t).const_mul u
    convert ((h.const_add 1).mul h.exp) using 1
    ring
  smooth := by fun_prop
  convex x h := by positivity
  fBound x hx := by
    refine ⟨by positivity,?_⟩
    rw [add_mul u 2,add_comm (u*x),exp_add,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact (show x ≤ exp (2*x) by linarith [add_one_le_exp (2*x)]).trans
      (le_mul_of_one_le_left (exp_pos _).le (by linarith))
  dBound x hx := by
    refine ⟨by positivity,?_⟩
    rw [add_mul u 2,add_comm (u*x),exp_add,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    nlinarith [add_one_le_exp (2*x),mul_le_mul_of_nonneg_left (add_one_le_exp (2*x)) hu.le]

theorem comparison {u l : ℝ} (hu : 0 < u) (s : Side) (t : ℝ) :
    2*radius l u/(1+s.sign*radius l u)^2 * (hyperbolic hu).window l t = s.transform l u t := by
  rw [transform,Profile.window]
  split
  next h =>
    rw [Profile.right _ (sub_nonneg.mpr h.le)]
    change _ * sinh (u*(l-t)) = _
    have e₁ : radius l u * exp (u*(l-t)) = exp (-(u*t)) := by
      rw [radius,← exp_add];ring_nf
    have e₂ : radius l u * exp (-(u*(l-t))) = radius l u^2 * exp (u*t) := by
      unfold radius
      rw [sq,← exp_add,← exp_add,← exp_add]
      ring_nf
    rw [sinh_eq,← e₁,← e₂]
    ring
  next h => rw [Profile.left _ (sub_nonpos.mpr (le_of_not_gt h)),mul_zero]

end Pollock.Explicit
