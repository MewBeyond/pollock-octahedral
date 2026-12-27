module

public import Pollock.Orbit
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Finite probability spaces underlying the spectral argument.
    Column orthogonality implies the exact row identity. A positive
    expansion forces an actual orbit sample in the distinguished class. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Finset Matrix

variable {d : ℕ} {μ : Fin (d+1) → ℝ} {f : Fin d → ℝ}

structure Frame (μ : Fin (d+1) → ℝ) (f : Fin d → ℝ) where
  U : Matrix (Fin (d+1)) (Fin (d+1)) ℝ
  constant : ∀ x, U x 0 = 1
  atBase : ∀ i : Fin d, U 0 i.succ = f i
  orthonormal : ∀ i j, ∑ x, μ x * U x i * U x j = if i = j then 1 else 0

theorem Frame.inverse (F : Frame μ f) (x : Fin (d+1)) :
    μ 0 * (1 + ∑ i : Fin d, f i * F.U x i.succ) = if x = 0 then 1 else 0 := by
  let B : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := fun i x => μ x * F.U x i
  have left : B*F.U=1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact F.orthonormal i j
  have right : F.U*B=1 := mul_eq_one_comm.mp left
  have e := congrArg (fun M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ => M x 0) right
  rw [Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] at e
  simp only [B,F.constant,F.atBase,mul_one,one_mul] at e
  rw [mul_add,mul_one,mul_sum,← e]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem Frame.complete (F : Frame μ f) :
    μ 0 * (1 + ∑ i, f i ^ 2) = 1 := by
  simpa only [F.atBase,ite_true,sq] using F.inverse 0

/-- Select a single embedding before labelling the atoms. -/
def initial (N : ℕ) : Lattice.V ℤ := by
  classical
  exact if h : Seed N then Classical.choose h else ⟨0,0,0⟩

theorem initial_norm {N : ℕ} (h : Seed N) : Lattice.sqn (initial N) = N := by
  rw [initial,dite_eq_left h]
  exact Classical.choose_spec h

/-- Atoms of the toric probability measure after Hecke translation.
    The push-forward has finite image, so repeated points are permitted. -/
structure Samples (F : Frame μ f) (P h : Fin d → ℝ) (N m s : ℕ) where
  count : ℕ
  loc : Fin count → Fin (d+1)
  weight : Fin count → ℝ
  pos : ∀ t, 0 < weight t
  total : ∑ t, weight t = 1
  average : ∀ i : Fin d, ∑ t, weight t * F.U (loc t) i.succ = P i * h i
  lift : ∀ t, loc t = 0 → Seed N → FromVector (initial N) m s

namespace Samples
variable {F : Frame μ f} {P h : Fin d → ℝ} {N m s : ℕ}
variable (S : Samples F P h N m s)

theorem expansion :
    ∑ t, S.weight t * (1 + ∑ i : Fin d, f i * F.U (S.loc t) i.succ)
    = 1 + ∑ i, f i*(P i*h i) := by
  simp only [mul_add,mul_one,mul_sum,sum_add_distrib,S.total]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl ?_
  intro i _
  rw [← S.average i,mul_sum]
  refine sum_congr rfl ?_
  intro t _
  ring

include S in
theorem hit (seed : Seed N) (u : 0 < μ 0) (a : 0 < 1 + ∑ i, f i*(P i*h i)) : Entry N m s := by
  by_contra no
  have e (t : Fin S.count) : 1 + ∑ i : Fin d, f i * F.U (S.loc t) i.succ = 0 := by
    have ht : S.loc t ≠ 0 := by
      intro x
      obtain ⟨a,w,d,p⟩ := S.lift t x seed
      exact no ⟨initial N,a,w,initial_norm seed,d,p⟩
    have v := F.inverse (S.loc t)
    rw [ite_eq_right ht] at v
    exact (mul_eq_zero.mp v).resolve_left u.ne'
  rw [← S.expansion] at a
  simp only [e,mul_zero,sum_const_zero,lt_self_iff_false] at a

end Samples
end Pollock.Orbit
