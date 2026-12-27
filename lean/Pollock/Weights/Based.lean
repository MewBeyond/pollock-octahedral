module

public import Pollock.Weights.Bound

/-! Carry the local bound to class probabilities, using any based
    tuple above the specified class. -/
@[expose] public section
noncomputable section
namespace Pollock.Weights
open Hurwitz Edges Pollock.Dyadic Pollock.Lattice
open scoped Quaternion

open Stabilizer

variable {A d r : ℕ} {s : Fin (d+1) → ℕ} {μ : Fin (d+1) → ℝ}

theorem based (T : Transport A r d s μ) (x : Fin (d+1)) :
    ∃ u : Directions A r, T.target u = x := by
  have a := T.weight x
  have w : Nat.card {u // T.target u = x} ≠ 0 := by
    intro e
    rw [e,zero_mul] at a
    exact (by positivity : 0 < 24*2^places A).ne a
  obtain ⟨⟨u,h⟩⟩ := (Nat.card_ne_zero.mp w).1
  exact ⟨u,h⟩

theorem size_at (T : Transport A r d s μ) (u : Directions A r) :
    Nat.card (GroupAt (Object T u)) = s (T.target u) :=
  (Nat.card_congr (Edges.conjugate T u)).trans (Nat.card_fin _)

structure Scene (T : Transport A 3 d s μ) where
  labels : Fin 3 × Tuples A ≃ Directions A 3
  action : ∀ i t q, rat q ≠ 0 →
    (proj q • Object T (labels (i,t)) = Object T (labels (i,t)) ↔
      lattices T.diagram.space.D q t ∧ act (proj q) i = i)

theorem with_line {T : Transport A 3 d s μ} (J : Scene T) (ha : A ∣ 3705) (x : Fin (d+1)) :
    2^flag A 19 * s x ≤ 8 := by
  obtain ⟨u,rfl⟩ := based T x
  obtain ⟨⟨i,t⟩,rfl⟩ := J.labels.surjective u
  let v := J.labels (i,t)
  have : Finite (GroupAt (Object T v)) := Finite.of_equiv _ (Edges.conjugate T v).symm
  rw [← size_at T v]
  apply marked (D := T.diagram.space.D) (t := t) ha
  intro q h e
  have g := (J.action i t q h).mp e
  exact ⟨g.1,fun _ => ⟨i,g.2⟩⟩

theorem no_line {T : Transport A 1 d s μ} (J : Edges.Scene T) (ha : A ∣ 3705)
    (x : Fin (d+1)) : 2^flag A 19 * s x * 3^flag A 5 ≤ 24 := by
  obtain ⟨u,rfl⟩ := based T x
  obtain ⟨t,rfl⟩ := J.labels.surjective u
  have : Finite (GroupAt (Object T (J.labels t))) :=
    Finite.of_equiv _ (Edges.conjugate T (J.labels t)).symm
  rw [← size_at T (J.labels t)]
  apply unmarked (D := T.diagram.space.D) (t := t) ha
  intro q h e
  exact ⟨(J.action t q h).mp e,by simp⟩

end Pollock.Weights
