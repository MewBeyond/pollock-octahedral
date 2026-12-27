module

public import Pollock.Canonical.Slices
public import Pollock.Stabilizer.Transport

/-! The diagonal action and the two forgetful maps on actual coset spaces.
    Stabilizer finiteness follows by first choosing an orientation. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Stabilizer

structure Origin where
  model : Hurwitz.Model (Cosets K)
  start : model.base = point K 1

variable {m s d : ℕ} {v : Valid m s}
    (X : Chart v d) (A r : ℕ)

abbrev EdgesAt := Cosets (K ⊓ U X.subgroups)
def first : EdgesAt X → Cosets K := project inf_le_left
def forget : EdgesAt X → Object X := project inf_le_right

structure Panels (X : Chart v d) (A r : ℕ) where
  start : Origin
  direct : Slice K (U X.subgroups) (Directions A r)
  swap : Slice (U X.subgroups) K (Choices A)

namespace Panels
variable {X A r} (F : Panels X A r)

def directions : Directions A r ≃ {y : EdgesAt X // first X y = F.start.model.base} :=
  (F.direct.atPoint inf_le_left rfl 1).trans (Equiv.subtypeEquivRight fun _ => by
    rw [F.start.start];rfl)

theorem direction_base (u : Directions A r) :
    (F.directions u).val = point _ (F.direct.atKey u) :=
  F.direct.atOrigin inf_le_left rfl u

def orientations (c : Object X) : {y : EdgesAt X // forget X y = c} ≃ Choices A :=
  F.swap.fiber inf_le_right (inf_comm _ _) c

abbrev Stab (c : Object X) := {g : Hurwitz.G // g • c = c}

def stabSize (c : Object X) := Nat.card (Stab c)

include F in
theorem finite_at (c : Object X) : Finite (Stab c) := by
  let b : Choices A := fun _ => 0
  let o := (F.orientations c).symm b
  let O := {y : EdgesAt X // forget X y = c}
  let z : Cosets K := first X o.val
  have : Finite O := Finite.of_equiv _ (F.orientations c).symm
  let S (y : O) := {g : Hurwitz.G // g • first X y.val = F.start.model.base}
  have (y : O) : Finite (S y) := Finite.of_equiv _ (F.start.model.movers _).symm
  let k := (F.start.model.movers z).symm 0
  let moved (g : Stab c) : O := ⟨g.val • o.val,by
    have e : forget X (g.val • o.val) = g.val • forget X o.val := projects _ _ _
    exact e.trans (by rw [o.property,g.property])⟩
  let f : Stab c → Σ y, S y := fun g =>
    ⟨moved g,k.val*g.val⁻¹,by
      change (k.val*g.val⁻¹) • project _ (g.val • o.val) = _
      rw [projects,mul_smul,inv_smul_smul]
      exact k.property⟩
  apply Finite.of_injective f
  intro a b e
  have w : k.val*a.val⁻¹ = k.val*b.val⁻¹ := congrArg (fun x => x.2.val) e
  exact Subtype.ext (inv_injective (mul_left_cancel w))

def count (i : Fin (d+1)) := stabSize (rep X i)

def diagram : Hurwitz.Diagram (Directions A r) (Fin (d+1)) (Choices A) (count (X := X)) where
  V := Cosets K
  O := EdgesAt X
  C := Object X
  space := F.start.model
  source := first X
  forget := Canonical.forget X
  source_act := projects _
  forget_act := projects _
  index := index X
  rep := rep X
  classify := classify X
  stab i := by
    have := F.finite_at (rep X i)
    exact Finite.equivFin _
  directions := F.directions
  orientations i := F.orientations (rep X i)

end Panels

end Pollock.Canonical
