module

public import Pollock.Canonical.Start

/-! Compare a rational orbit with an index-square neighbor.
    This gives the full local test on every integral Hurwitz representative. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Hurwitz Edges Circuit
variable {A : ℕ} (ha : A ∣ 3705) (C : Catalogue A)
    (w : Place) (i : Idx w)

theorem nonzero_basis : (basis i).det ≠ 0 := by
  rw [basis_det]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr w.prime.ne_zero)

def destination : Ad :=
  fromTuple _ (Orbit.single ((standard w).asTurn _ (nonzero_basis w i)))

theorem center_value : evalAt w.p (destination w i) =
    (standard w).send _ (nonzero_basis w i) := center _

theorem away_value {v : Place} (h : v.p ≠ w.p) :
    evalAt v.p (destination w i) = 1 := off_center _ h

variable (q : Hurwitz.H) (h : rat q ≠ 0)

include h in
theorem central_test :
    evalAt w.p ((destination w i)⁻¹ * embed (proj q)) ∈ integralGroup w.p ↔
      hom (v := w) (mat standard q w) (basis i) := by
  rw [map_mul,map_inv,at_odd standard w q h,center_value,hom_iff]

include h in
theorem remote_test (v : Place) (n : v.p ≠ w.p) :
    evalAt v.p ((destination w i)⁻¹ * embed (proj q)) ∈ integralGroup v.p ↔
      Columns.related (mat standard q v) 1 := by
  rw [map_mul,map_inv,away_value _ _ n,inv_one,one_mul,at_odd standard v q h,at_one]

include h in
theorem boundary_test (v : Place) (n : v.p ≠ w.p) :
    evalAt v.p ((destination w i)⁻¹ * embed (proj q)) ∈ localEdge (standard v) (axis standard v) ↔
      Columns.pair (mat standard q v) (axis standard v) := by
  rw [map_mul,map_inv,away_value _ _ n,inv_one,one_mul,at_odd standard v q h,at_edge]

include h ha in
theorem destination_test (n : ¬w.p ∣ A) :
    proj q • point (U C) 1 = point (U C) (destination w i) ↔
      matchesAt standard (collect (axes A)) w q i := by
  have no : ¬2 ∣ A := fun d => (by decide : ¬ 2 ∣ 3705) (d.trans ha)
  have e (v : Place) (d : v.p ∣ A) : v.p ≠ w.p := fun k => n (k ▸ d)
  rw [acts_on,mul_one,equals,integral_iff standard C (ha.trans (by decide)),
    and_iff_right (fun u => (no u).elim),matchesAt,byEdges,marked_iff_all ha]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun v k d => (remote_test w i q h v k).mp (a v d),
      fun v d => (boundary_test w i q h v (e v d)).mp (b v d),
      (central_test w i q h).mp (a w n)⟩
  rintro ⟨a,b,c⟩
  refine ⟨fun v d => ?_,fun v d => (boundary_test w i q h v (e v d)).mpr (b v d)⟩
  by_cases t : v.p = w.p
  · have eq : v = w := by cases v;cases w;dsimp only at t;congr
    subst v
    exact (central_test w i q h).mpr c
  exact (remote_test w i q h v t).mpr (a v t d)

variable {d s : ℕ} {v : Valid A s} {f : Fin d → ℝ}
    (X : Orbit.Chart v d) (F : Frame (plainMass ha X) f)

theorem position_value :
    classOf X (vertex (volume ha X F) w (basis i)) =
      point (U X.subgroups) (destination w i) := by
  rw [vertex_eq _ _ (nonzero_basis w i)]
  exact projected_class _ _ (Orbit.single ((standard w).asTurn _ (nonzero_basis w i)))

def realization : View X (volume ha X F) where
  target := target ha X F
  image := classOf X
  atBase x t := (projected_zero X x t).trans (target_obj ha X F).symm
  atClass x t := by
    change index X (classOf X x) = X.label x
    rw [projected_class X x t]
    exact at_label X x t
  local_test w n q h i := by
    rw [target_obj,position_value]
    exact destination_test ha X.subgroups w i q h n

end Pollock.Canonical
