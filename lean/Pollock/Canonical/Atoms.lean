module

public import Pollock.Canonical.Finite
public import Pollock.Orbit.Average

/-! Choose torus representatives of finite support. The labels
    are independent of these choices, including multiplicities. -/
@[expose] public section
noncomputable section
namespace Pollock.Toric
open Orbit Pollock.Lattice Canonical
variable {m N s d : ℕ} {v : Valid m s} (S : Setup m N) (C : Catalogue m)

def trim (t : Axis N) (k : ℕ) : Axis N := by
  refine ⟨fromTuple _ (cut_finite t.val k),?_⟩
  intro p _
  change (cut t.val k).run p (over (initial N)) = _
  by_cases h : p ≤ k
  · simp only [cut,ite_eq_left h]
    exact t.property p
  simp only [cut,ite_eq_right h,Equiv.Perm.one_apply]

theorem truncates (t : Axis N) : ∃ u : Axis N, u.val.val.Restricted ∧
    site S C u = site S C t := by
  obtain ⟨b,h⟩ := t.val.property.2
  let k := max 7410 b
  refine ⟨trim t k,cut_finite t.val k,(same S C _ _).mpr ⟨1,
    by rw [map_one];exact (anchor _).one_mem,?_⟩⟩
  rw [one_smul,located,located,eq_comm,equals,inU]
  intro p _
  rw [map_mul,map_inv,map_mul,map_mul]
  have e : evalAt p (trim t k).val = if p ≤ k then evalAt p t.val else 1 := rfl
  rw [e]
  split
  · rw [inv_mul_cancel];exact (C.U _).one_mem
  rename_i a
  have o : p%2=1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by unfold k at a;omega)
  have n : ¬p ∣ m := fun d => a ((Nat.le_of_dvd (by decide) (d.trans S.level)).trans
    (le_max_left _ _))
  have u : evalAt p (pivot S) = 1 := Alignment.away _ n
  rw [u,mul_one,mul_one,mul_one]
  obtain ⟨r,g,k⟩ := h p (by unfold k at a;omega)
  apply (C.U p).inv_mem
  change t.val.val.run p ∈ C.U p
  rw [g]
  exact C.odd_in _ o _ (Or.inl ⟨k,fun d => (n d).elim⟩)

theorem finite_lift (z : Site S C) :
    ∃ t : Axis N, t.val.val.Restricted ∧ site S C t = z := by
  obtain ⟨t,rfl⟩ := every S C z
  exact truncates S C t

def lift (z : Site S C) := (finite_lift S C z).choose

theorem lift_spec (z : Site S C) : (lift S C z).val.val.Restricted ∧
    site S C (lift S C z) = z := (finite_lift S C z).choose_spec

variable (X : Chart v d)

def label : Site S X.subgroups → Fin (d+1) :=
  Quotient.lift (fun t => index X (located S X.subgroups t)) (by
    rintro x y ⟨g,_,e⟩
    apply (classify X _ _).mpr
    obtain ⟨k,u⟩ := (classify X (located S X.subgroups y) _).mp rfl
    exact ⟨g*k,by rw [mul_smul,u,e]⟩)

def count := Nat.card (Site S C)

def numbering : Fin (count S C) ≃ Site S C := (Finite.equivFin _).symm

def placement : Placement (initial N) (count S C) where
  torus a := (lift S C (numbering S C a)).val.val
  inside a := (inside_iff S.regular).mp (lift S C (numbering S C a)).property
  finite a := (lift_spec S C (numbering S C a)).1

theorem label_value (i : Fin (count S X.subgroups)) :
    X.label ((placement S X.subgroups).torus i*Alignment.align (initial N) m) =
      label S X (numbering S X.subgroups i) := by
  let z := numbering S X.subgroups i
  have a := lift_spec S X.subgroups z
  exact (at_label X _ (a.1.mul (Action.aligned (initial N) S.level))).symm.trans
    (congrArg (label S X) a.2)

end Pollock.Toric
