module

public import Pollock.Canonical.Cosets

/-! Double cosets are exactly the rational orbits on the right quotient.
    Labels and representatives are those of the spectral chart. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit
variable {m s d : ℕ} {v : Valid m s}
    (C : Catalogue m) (hm : m ∣ 7410)

theorem same_iff {x y : Ad} (C : Catalogue m) (hm : m ∣ 7410) :
    (C.compact hm).same x.val y.val ↔
      ∃ g : Hurwitz.G, g • point (U C) y = point (U C) x := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨(Hurwitz.proj (gridPoint r))⁻¹,?_⟩
    rw [inv_smul_eq_iff,acts_on,embed_grid,eq_comm,equals,inU]
    intro p _
    obtain ⟨u,hu,e⟩ := h p
    rw [map_mul,map_inv,map_mul]
    change (y.val.run p)⁻¹ * (r.motion.run p * x.val.run p) ∈ C.U p
    rwa [e,inv_mul_cancel_left]
  rintro ⟨g,h⟩
  obtain ⟨r,hr⟩ := all_rational g⁻¹
  rw [eq_comm,← inv_smul_eq_iff,acts_on,hr,equals,inU] at h
  refine ⟨r,fun p _ => ?_⟩
  have e := h p
  rw [map_mul,map_inv,map_mul] at e
  refine ⟨_,e,?_⟩
  change _ = y.val.run p * ((y.val.run p)⁻¹ * _)
  rw [mul_inv_cancel_left]
  rfl

variable (X : Orbit.Chart v d)

abbrev Object := Cosets (U X.subgroups)

def rep (i : Fin (d+1)) : Object X :=
  point _ (fromTuple (X.rep i) (X.valid i))

theorem base : rep X 0 = point _ 1 := by
  apply congrArg (point _)
  exact Subtype.ext X.origin

theorem finiteRep (c : Object X) :
    ∃ a : Action, ∃ h : a.Restricted, point (U X.subgroups) (fromTuple a h) = c := by
  obtain ⟨x,rfl⟩ := points _ c
  exact shortened _ v.level x

theorem classified (c : Object X) :
    ∃! i, ∃ g : Hurwitz.G, g • rep X i = c := by
  obtain ⟨a,b,rfl⟩ := finiteRep X c
  have eq (i : Fin (d+1)) :
      (∃ g : Hurwitz.G, g • rep X i = point (U X.subgroups) (fromTuple a b)) ↔
        X.C.same a (X.rep i) :=
    (same_iff (x := fromTuple a b) (y := fromTuple _ (X.valid i)) _ v.level).symm
  simp_rw [eq]
  exact X.classes a b

def index (c : Object X) := (classified X c).choose

theorem classify (c : Object X) (i : Fin (d+1)) :
    index X c = i ↔ ∃ g : Hurwitz.G, g • rep X i = c :=
  ⟨fun e => e ▸ (classified X c).choose_spec.1,
    fun h => (classified X c).unique (classified X c).choose_spec.1 h⟩

theorem at_label (x : Action) (h : x.Restricted) :
    index X (point _ (fromTuple x h)) = X.label x := by
  rw [classify]
  exact (same_iff (y := fromTuple _ (X.valid (X.label x))) _ v.level).mp (X.realizes h)

theorem index_zero : index X (point _ 1) = 0 :=
  (classify X _ _).mpr ⟨1,by rw [one_smul,base]⟩

end Pollock.Canonical
