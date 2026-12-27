module

public import Pollock.Torus.Inertia
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! For the special and the tame dihedral parameter compute the
    dimension entering the adjoint Artin conductor. -/
@[expose] public section
noncomputable section
namespace Pollock.Artin
open Module Torus.Inertia

def central (X : M) : Submodule ℂ M where
  carrier := {T | T.trace = 0 ∧ T*X = X*T}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact ⟨by rw [Matrix.trace_add,ha.1,hb.1,zero_add],
      by rw [add_mul,mul_add,ha.2,hb.2]⟩
  smul_mem' := by
    intro a T h
    exact ⟨by rw [Matrix.trace_smul,h.1,smul_zero],
      by rw [Matrix.smul_mul,Matrix.mul_smul,h.2]⟩

def localMatrix (X : M) := X = N ∨ ∃ z : ℂ, z^3 = 1 ∧ z ≠ 1 ∧ X = inertia z

theorem central_special : central N = ℂ ∙ N := by
  ext T
  rw [Submodule.mem_span_singleton]
  exact (special_line T).trans (exists_congr fun _ => eq_comm)

theorem central_tame {z : ℂ} (hz : z^3 = 1) (ne : z ≠ 1) : central (inertia z) = ℂ ∙ axis := by
  ext T
  rw [Submodule.mem_span_singleton]
  exact (tame_line hz ne T).trans (exists_congr fun _ => eq_comm)

theorem line_rank {X : M} (h : localMatrix X) : finrank ℂ (central X) = 1 := by
  rcases h with rfl|⟨z,hz,ne,rfl⟩
  · rw [central_special]
    apply finrank_span_singleton
    intro e
    have := congrArg (fun T : M => T 0 1) e
    simp [N] at this
  rw [central_tame hz ne]
  apply finrank_span_singleton
  intro e
  have := congrArg (fun T : M => T 0 0) e
  simp [axis] at this

end Pollock.Artin
