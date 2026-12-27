module

public import Pollock.Moment.Counts
public import Pollock.Moment.Second

/-! The finite labeling constructed in Circuit.Fibers is used here. A lift to a vertex of
    distance two is unique, a lift to the centre has p+1 choices,
    and each returning vertex has a torsor of representatives.
    Counts and probability normalization then follow by cardinality. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment.Paths
open Pollock.Even

variable {A d p : ℕ} {f X : Fin d → ℝ} {M : Volume A d f}

abbrev Marking (M : Volume A d f) :=
  Reps A 1 ≃ Fin 2 × Fin (M.stab 0)

theorem marking_card (e : Marking M) :
    Nat.card (Reps A 1) = 2 * (M.stab 0) := by
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_fin,Nat.card_fin]

theorem at_target (e : Marking M) : AtTarget M := by
  rw [AtTarget,← card_projective,marking_card e,Nat.mul_div_cancel_left _ (by decide)]

abbrev Walks (T : Neighbors M p X) :=
  Σ u, Fin (T.T 0 u) × Fin (T.T u 0)

theorem walk_card (T : Neighbors M p X) : Nat.card (Walks T) = T.loops := by
  rw [Walks,Nat.card_sigma]
  simp only [Nat.card_prod,Nat.card_fin,Neighbors.loops]

/-- The vertices in V are at distance two and return to the target class.
    The additional singleton represents the stationary vertex. -/
structure Fibers (M : Volume A d f) (p : ℕ) (X : Fin d → ℝ) where
  T : Neighbors M p X
  V : Type
  vertices : Finite V
  paths : Walks T ≃ Fin (p+1) ⊕ V
  lifts : Reps A p ≃ (Fin 1 ⊕ V) × Reps A 1

theorem count (e : Marking M) (G : Fibers M p X) :
    G.T.loops * projective A 1 = projective A p + p * projective A 1 := by
  have := G.vertices
  have w : G.T.loops = p+1+Nat.card G.V := by
    rw [← walk_card,Nat.card_congr G.paths,Nat.card_sum,Nat.card_fin]
  have v : projective A p = (1+Nat.card G.V)*(M.stab 0) := by
    rw [← card_projective,Nat.card_congr G.lifts,Nat.card_prod,Nat.card_sum,Nat.card_fin,
      marking_card e,Nat.mul_div_assoc _ (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (by decide)]
  rw [w,v,← show M.stab 0 = projective A 1 from at_target e]
  ring

def toReturn (e : Marking M) (G : Fibers M p X) : Return M p X :=
  ⟨G.T,count e G⟩

end Pollock.Moment.Paths
