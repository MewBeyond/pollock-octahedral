module

public import Pollock.Canonical.Reverse
public import Pollock.Canonical.Vertices
public import Pollock.Canonical.Probabilities

/-! Realize the parity and edge tests on the very same adelic
    representative. The rational motion need not be primitive. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Hurwitz Edges Stabilizer

variable {m A d s r : ℕ} {v : Valid m s} (D : Base) (L : Level m A r)
    (X : Orbit.Chart v d)

def panels : Panels X A r where
  start := ordinary D
  direct := direct D L X.subgroups v.level
  swap := reverse D L X.subgroups v.level

theorem dir_key (i : Fin r) (l : Lines A) :
    (panels D L X).direct.atKey (labels A r (i,collect l)) = outgoing D L i l := by
  change outgoing D L ((keys L.divides r).symm (keys L.divides r (i,l))).1
    ((keys L.divides r).symm (keys L.divides r (i,l))).2 = _
  rw [Equiv.symm_apply_apply]

theorem at_marked (i : Fin r) (l : Lines A) (q : Hurwitz.H) (h : rat q ≠ 0)
    (w : Place) (k : w.p ∣ A) :
    evalAt w.p ((outgoing D L i l)⁻¹*(embed (proj q)*outgoing D L i l)) ∈
        localEdge (D w) (axis D w) ↔ Columns.pair (mat D q w) (l w k) := by
  rw [map_mul,map_inv,map_mul,
    conjugates _ _ _ (inK_odd.mp (outward D L i l) w) (out_line D L i l w k),at_odd D w q h,at_edge]

theorem at_unmarked (i : Fin r) (l : Lines A) (q : Hurwitz.H) (h : rat q ≠ 0)
    (w : Place) (k : ¬w.p ∣ A) :
    evalAt w.p ((outgoing D L i l)⁻¹*(embed (proj q)*outgoing D L i l)) ∈
        integralGroup w.p ↔ Columns.related (mat D q w) 1 := by
  rw [map_mul,map_inv,map_mul,outgoing,outside _ _ _ w k,inv_one,mul_one,one_mul,
    at_odd D w q h,at_one]

theorem same_edge (i : Fin r) (t : Tuples A) (q : Hurwitz.H) (h : rat q ≠ 0) :
    proj q • Edges.Object ((panels D L X).transport L.positive) (labels A r (i,t)) =
      Edges.Object ((panels D L X).transport L.positive) (labels A r (i,t)) ↔
      lattices D q t ∧ (2 ∣ m → Weights.act (proj q) (L.tag i) = L.tag i) := by
  obtain ⟨l,rfl⟩ := (marks (X := Edges.L) L.divides).surjective t
  change _ ↔ lattices D q (collect l) ∧ _
  rw [Panels.rotational]
  erw [dir_key D L X i l]
  rw [conditions D L _ v.level,parity_cancel,map_mul,
    Equiv.Perm.mul_apply,at_rational,out_tag,and_comm,lattices,marked_iff_all L.divides]
  apply and_congr_left
  intro _
  exact and_congr (forall_congr' fun w => forall_congr' (at_unmarked D L i l q h w))
    (forall_congr' fun w => forall_congr' (at_marked D L i l q h w))

def single (A : ℕ) : Tuples A ≃ Directions A 1 :=
  (Equiv.prodUnique _ (Fin 1)).symm.trans ((Equiv.prodComm _ _).trans (labels A 1))

variable (ha : A ∣ 3705)

def plainScene {z : Valid A s} (Y : Orbit.Chart z d) :
    Edges.Scene ((panels D (unmarked ha) Y).transport (by decide)) where
  labels := single A
  action t q h := by
    have e := same_edge D (unmarked ha) Y 0 t q h
    have n : ¬2 ∣ A := fun g => (by decide : ¬2 ∣ 3705) (g.trans ha)
    simp only [n,false_implies,and_true] at e
    exact e

def markedScene {z : Valid (2*A) s} (Y : Orbit.Chart z d) :
    Weights.Scene ((panels D (marked ha) Y).transport (by decide)) where
  labels := labels A 3
  action i t q h := by
    have e := same_edge D (marked ha) Y i t q h
    rw [imp_iff_right (dvd_mul_right 2 A)] at e
    exact e

end Pollock.Canonical
