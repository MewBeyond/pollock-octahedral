module

public import Pollock.Canonical.Coordinates
public import Pollock.Canonical.Incidence

/-! Construct the ordinary vertex space from the adelic quotient.
    The integral column test is now a theorem about its natural action. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit.Split Hurwitz Edges

variable (D : Base) (x : Ad) (c : Hurwitz.Chart)
    (he : ∀ v, reflects D x v (c.A v))

include he in
theorem at_place (q : Hurwitz.H) (hq : rat q ≠ 0) (v : Place) :
    (evalAt v.p x)⁻¹ * evalAt v.p (embed (proj q)) ∈ integralGroup v.p ↔
      ∃ (a : ℤ_[v.p]) (B : M ℤ_[v.p]), IsUnit B.det ∧ mat D q v = a • (c.A v*B) := by
  obtain ⟨hy,k,g⟩ := he v
  let H := integralGroup v.p
  have t (y) : (evalAt v.p x)⁻¹*y ∈ H ↔ ((D v).send _ k)⁻¹*y ∈ H := by
    constructor
    · intro b
      simpa only [mul_assoc,mul_inv_cancel_left] using H.mul_mem g b
    intro b
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using H.mul_mem (H.inv_mem g) b
  rw [t,at_odd D v _ hq,with_primitive _ _ _ hy]
  constructor
  · rintro ⟨a,B,_,b,h⟩
    exact ⟨a,B,b,h⟩
  rintro ⟨a,B,b,h⟩
  refine ⟨a,B,?_,b,h⟩
  intro e
  exact odd_projection D v q hq (by simp [h,e])

include he in
theorem at_chart (q : Hurwitz.H) (hq : rat q ≠ 0) :
    proj q • point K 1 = point K x ↔ At D q c := by
  rw [acts_on,mul_one,equals,inK]
  simp only [map_mul,map_inv]
  constructor
  · exact fun h v => (at_place D x c he _ hq v).mp (h v.p v.odd)
  exact fun h p _ ho => (at_place D x c he _ hq ⟨p,Fact.out,ho⟩).mpr (h _)

theorem model_chart (z : Cosets K) :
    ∃ c : Hurwitz.Chart, (z = point K 1 → c = Hurwitz.origin) ∧
      ∀ q, rat q ≠ 0 → (proj q • point K 1 = z ↔ At D q c) := by
  by_cases h : z = point K 1
  · subst z
    exact ⟨_,fun _ => rfl,at_chart D 1 _ (identity_chart D)⟩
  obtain ⟨y,rfl⟩ := points K z
  obtain ⟨b,e⟩ := choose_chart D y
  exact ⟨b,fun k => (h k).elim,at_chart D y b e⟩

def ordinary : Origin :=
  ⟨⟨point K 1,D,fun z => (model_chart D z).choose,(model_chart D _).choose_spec.1 rfl,
    fun z => (model_chart D z).choose_spec.2⟩,rfl⟩

theorem class_one (z : Cosets K) : ∃ g : G, g • point K 1 = z :=
  (ordinary standard).model.transitive z

def base_equiv : {g : G // g • point K 1 = point K 1} ≃ Fin 24 :=
  (ordinary standard).model.rotations

end Pollock.Canonical
