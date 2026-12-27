module

public import Pollock.Weights.Parity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Quaternions with pure pairwise quotients occupy at most
    four distinct projective lines. -/
@[expose] public section
noncomputable section
namespace Pollock.Weights
open Hurwitz Edges Pollock.Dyadic Pollock.Lattice
open scoped Quaternion

variable {x y z : Element}

def coordinates (x : Element) : Fin 4 → ℚ :=
  ![(rat x).re,(rat x).imI,(rat x).imJ,(rat x).imK]

theorem self (hx : rat x ≠ 0) : coordinates x ⬝ᵥ coordinates x ≠ 0 := by
  have h : coordinates x ⬝ᵥ coordinates x = Quaternion.normSq (rat x) := by
    simp [coordinates,dotProduct,Fin.sum_univ_succ,Quaternion.normSq_def']
    ring
  rw [h]
  exact Quaternion.normSq_ne_zero.mpr hx

theorem perpendicular (hx : rat x ≠ 0) (hy : rat y ≠ 0) (hz : rat z ≠ 0)
    (e : proj z = (proj x)⁻¹ * proj y) (t : tr z = 0) :
    coordinates x ⬝ᵥ coordinates y = 0 := by
  obtain ⟨c,_,d⟩ := lift_factor hx hy hz e
  have h : (rat z).re = 0 := by
    unfold tr at t
    have s : 2*(z.a:ℚ)+z.d = 0 := by exact_mod_cast t
    simp [rat,eval]
    linarith
  simp [coordinates,d,dotProduct,Fin.sum_univ_succ,h]
  ring

theorem four {ι : Type} [Finite ι] (x : ι → Element) (nz : ∀ i, rat (x i) ≠ 0)
    (h : ∀ i j, i ≠ j → coordinates (x i) ⬝ᵥ coordinates (x j) = 0) : Nat.card ι ≤ 4 := by
  classical
  let := Fintype.ofFinite ι
  have li : LinearIndependent ℚ (fun i => coordinates (x i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro f e i
    have w := congrArg (fun b => b ⬝ᵥ coordinates (x i)) e
    rw [sum_dotProduct,Finset.sum_eq_single i,zero_dotProduct,smul_dotProduct,smul_eq_mul] at w
    · exact (mul_eq_zero.mp w).resolve_right (self (nz i))
    · intro j _ hj
      rw [smul_dotProduct,h j i hj,smul_zero]
    · simp
  simpa [Nat.card_eq_fintype_card,Module.finrank_pi] using li.fintype_card_le_finrank

theorem count {ι κ : Type} [Finite ι] [Fintype κ] (f : ι → κ)
    (h : ∀ k, Nat.card {i // f i = k} ≤ 4) : Nat.card ι ≤ Fintype.card κ * 4 := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => h k)

end Pollock.Weights
