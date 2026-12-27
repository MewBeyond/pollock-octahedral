module

public import Pollock.Jensen.Gamma

/-! Removing the two zeta poles and centering the primitive functional equation. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

open Poisson DirichletCharacter
namespace Chi

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ} {b : ℝ}

def polar (q : ℕ) (s : ℂ) := if q = 1 then s*(s-1) else 1

def whole (χ : DirichletCharacter ℂ q) (z : ℂ) :=
  let s := 1/2+z
  if q = 1 then s*(s-1)*completedRiemannZeta₀ s + 1
  else (q:ℂ)^(z/2) * completedLFunction χ s

theorem primitive (hp : χ.IsPrimitive) (hq : q ≠ 1) : χ ≠ 1 := by
  intro e
  rw [IsPrimitive,e,conductor_one] at hp
  exact hq hp.symm

theorem entire (hp : χ.IsPrimitive) : Differentiable ℂ (whole χ) := by
  change Differentiable ℂ (fun z => whole χ z)
  have t : Differentiable ℂ (fun z : ℂ => 1/2+z) := by fun_prop
  by_cases hq : q = 1
  · simp only [whole,hq,ite_true]
    exact ((t.mul (t.sub_const 1)).mul (differentiable_completedZeta₀.comp t)).add_const _
  simp only [whole,ite_eq_right hq]
  exact ((show Differentiable ℂ (fun z : ℂ => z/2) by fun_prop).const_cpow (Or.inl (NeZero.ne (q:ℂ)))).mul
    ((differentiable_completedLFunction (primitive hp hq)).comp t)

theorem functional (hp : χ.IsPrimitive) (hr : χ.IsQuadratic) (z : ℂ) :
    whole χ (-z) = χ.rootNumber * whole χ z := by
  have hs : 1/2+ -z = 1-(1/2+z) := by ring
  by_cases hq : q = 1
  · subst q
    simp only [whole,ite_true,rootNumber_modOne,hs,completedRiemannZeta₀_one_sub]
    ring
  simp only [whole,ite_eq_right hq,hs,hp.completedLFunction_one_sub,hr.inv,
    show 1/2+z-1/2 = z by ring]
  rw [← mul_assoc,← mul_assoc,← Complex.cpow_add _ _ (NeZero.ne (q:ℂ)),
    show -z/2+z = z/2 by ring]
  ring

theorem symmetry (hp : χ.IsPrimitive) (hr : χ.IsQuadratic) (z : ℂ) :
    ‖whole χ (-z)‖ = ‖whole χ z‖ := by
  have u := congrArg norm (functional hp hr z)
  have v := congrArg norm (functional hp hr (-z))
  rw [norm_mul] at u
  rw [neg_neg,norm_mul] at v
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ = ‖whole χ (-z)‖ * (‖χ.rootNumber‖ * ‖whole χ z‖) := by rw [← u,sq]
    _ = _ := by rw [← mul_assoc,mul_comm _ ‖χ.rootNumber‖,← v,sq]

theorem clean (h : 0 ≤ z.re) (hs : q = 1 → 1/2+z ≠ 1) :
    whole χ z = polar q (1/2+z) * (q:ℂ)^(z/2) * completedLFunction χ (1/2+z) := by
  by_cases hq : q = 1
  · subst q
    have a := hs rfl
    have b : 1/2+z ≠ 0 := by intro he;apply_fun Complex.re at he;norm_num at he;linarith
    have c : 1-(1/2+z) ≠ 0 := sub_ne_zero.mpr a.symm
    simp only [whole,polar,ite_true,completedLFunction_modOne_eq,completedRiemannZeta_eq,
      Nat.cast_one,Complex.one_cpow,mul_one]
    generalize 1/2+z = s at b c ⊢
    field_simp
    ring
  simp [whole,polar,hq]

theorem singular (h : q = 1) : whole χ (1/2) = 1 := by
  simp only [whole,ite_eq_left h,show (1:ℂ)/2+1/2=1 by ring]
  simp

end Chi

end Pollock.Jensen
