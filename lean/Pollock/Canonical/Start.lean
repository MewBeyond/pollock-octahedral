module

public import Pollock.Canonical.Measures
public import Pollock.Canonical.Projection

/-! Identify the prescribed origin, its marked tuple and its class
    in the unmarked dyadic quotient. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Hurwitz Edges Circuit
variable {A d s : ℕ} {v : Valid A s} {f : Fin d → ℝ}
    (ha : A ∣ 3705) (X : Orbit.Chart v d) (F : Frame (plainMass ha X) f)

def axes (A : ℕ) : Lines A := fun w _ => axis standard w

theorem base_key : (panels standard (unmarked ha) X).direct.atKey
    (single A (collect (axes A))) ∈ U X.subgroups := by
  let L := unmarked ha
  change (panels standard L X).direct.atKey (labels A 1 (0,collect (axes A))) ∈ _
  rw [dir_key]
  have e := (match_out standard L X.subgroups v.level 0 (axes A) 1 K.one_mem).mpr
    ⟨fun _ => by rw [map_one];rfl,fun w _ => by rw [map_one,one_smul];rfl⟩
  rwa [mul_one,Subgroup.inv_mem_iff] at e

def target : Target (volume ha X F) where
  tuple := collect (axes A)
  atEdge := by
    apply (marked_iff_all ha _ _).mpr
    exact fun w h => aligned_axis standard w (h.trans (ha.trans (by decide)))
  origin := (panels standard (unmarked ha) X).target (by decide) _ (base_key ha X)

theorem target_obj : (target ha X F).obj = point (U X.subgroups) 1 := by
  change Edges.Object ((panels standard (unmarked ha) X).transport (by decide))
    (single A (collect (axes A))) = _
  rw [Panels.at_key]
  erw [equals,inv_one,one_mul]
  exact base_key ha X

open scoped Classical in
def classOf (x : Action) : Canonical.Object X :=
  if h : x.Restricted then point _ (fromTuple x h) else point _ 1

theorem projected_class (x : Action) (h : x.Restricted) :
    classOf X x = point _ (fromTuple x h) := by rw [classOf,dite_eq_left h]

theorem projected_zero (x : Action) (h : ∀ p, ∀ [Fact (Nat.Prime p)], x.run p ∈ X.C.U p) :
    classOf X x = point _ 1 := by
  unfold classOf
  split
  · rw [equals,inv_one,one_mul]
    exact inU.mpr h
  rfl

end Pollock.Canonical
