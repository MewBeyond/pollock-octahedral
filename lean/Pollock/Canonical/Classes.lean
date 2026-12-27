module

public import Pollock.Canonical.Scenes

/-! Finiteness of the double quotient and existence of a full
    system of representatives starting with the identity. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Hurwitz Stabilizer

variable {m A s r : ℕ} (C : Catalogue m)
abbrev Double := Quotient (MulAction.orbitRel G (Cosets (U C)))
def double (x : Ad) : Double C := Quotient.mk _ (point _ x)

theorem all_classes : Function.Surjective (double C) := by
  intro z
  obtain ⟨c,rfl⟩ := Quotient.exists_rep z
  obtain ⟨x,rfl⟩ := points _ c
  exact ⟨x,rfl⟩

theorem double_eq (x y : Ad) : double C x = double C y ↔
    ∃ g : G, g • point (U C) y = point _ x :=
  Quotient.eq.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff)

theorem from_directions (F : Slice K (U C) (Directions A r)) :
    Function.Surjective (fun t => double C (F.atKey t)) := by
  intro z
  obtain ⟨x,rfl⟩ := all_classes C z
  obtain ⟨g,h⟩ := class_one (point K x)
  rw [acts_on,mul_one,eq_comm,equals] at h
  obtain ⟨t,e,_⟩ := F.covers _ h
  refine ⟨t,Eq.symm ((double_eq C _ _).mpr ⟨g,?_⟩)⟩
  rw [acts_on,eq_comm,equals,mul_inv_rev,mul_assoc]
  exact e

theorem selected (hm : m ∣ 7410) (z : Double C) :
    ∃ a : Action, ∃ h : a.Restricted, double C (fromTuple a h) = z ∧
      (z = double C 1 → a = 1) := by
  by_cases b : z = double C 1
  · exact ⟨1,Action.trivial,b.symm,fun _ => rfl⟩
  obtain ⟨x,rfl⟩ := all_classes C z
  obtain ⟨a,h,e⟩ := shortened C hm x
  exact ⟨a,h,congrArg (Quotient.mk _) e,fun n => (b n).elim⟩

theorem based_labels (Y : Type) [Finite Y] (y : Y) :
    ∃ d : ℕ, ∃ e : Fin (d+1) ≃ Y, e 0 = y := by
  have : Nonempty Y := ⟨y⟩
  have p : 0 < Nat.card Y := Nat.card_pos
  let e := Finite.equivFinOfCardEq (α := Y) (show Nat.card Y = Nat.card Y - 1 + 1 by omega)
  exact ⟨_,(Equiv.swap 0 (e y)).trans e.symm,by simp⟩

theorem has_chart (L : Level m A r) (v : Valid m s) :
    ∃ d : ℕ, ∃ X : Orbit.Chart v d, X.subgroups = C := by
  have : Finite (Double C) :=
    Finite.of_surjective _ (from_directions C (direct standard L C v.level))
  obtain ⟨d,e,o⟩ := based_labels _ (double C 1)
  choose a h b f using selected C v.level
  refine ⟨d,⟨C,fun i => a (e i),f _ o,fun i => h _,?_⟩,rfl⟩
  intro x hx
  let y := fromTuple x hx
  have c (i : Fin (d+1)) : (C.compact v.level).same x (a (e i)) ↔ double C y = e i := by
    exact (same_iff (x := y) (y := fromTuple _ (h (e i))) C v.level).trans
      ((double_eq C _ _).symm.trans (by rw [b]))
  simp_rw [c]
  exact ⟨e.symm _,(e.apply_symm_apply _).symm,fun i k => e.eq_symm_apply.mpr k.symm⟩

theorem charts_exist (L : Level m A r) (v : Valid m s) :
    ∃ d : ℕ, Nonempty (Orbit.Chart v d) := by
  obtain ⟨d,X,_⟩ := has_chart (catalogue standard v.level) L v
  exact ⟨d,⟨X⟩⟩

end Pollock.Canonical
