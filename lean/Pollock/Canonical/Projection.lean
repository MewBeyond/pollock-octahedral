module

public import Pollock.Canonical.Positions

/-! A single realization of the class set both as double cosets and
    as un-oriented tuples. There is no return count in these data. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Orbit.Split Orbit.Action Pollock.Even Circuit

variable {A d s : ℕ} {v : Valid A s} {X : Chart v d}
    {f : Fin d → ℝ} {M : Volume A d f}

structure View (X : Chart v d) (M : Volume A d f) where
  target : Target M
  image : Action → M.transport.diagram.C
  atBase : ∀ x : Action, (∀ p : ℕ, ∀ [Fact p.Prime], x.run p ∈ X.C.U p) → image x = target.obj
  atClass : ∀ x, Restricted x → M.transport.diagram.index (image x) = X.label x
  local_test : ∀ w : Hurwitz.Place, ¬w.p ∣ A → ∀ q : Hurwitz.H, Hurwitz.rat q ≠ 0 →
    ∀ i : Idx w, (Hurwitz.proj q • target.obj = image (vertex M w (basis i)) ↔
      matchesAt M.transport.diagram.space.D target.tuple w q i)

namespace View
variable (P : View X M) (w : Hurwitz.Place)

theorem base : P.image (vertex M w 1) = P.target.obj := by
  rw [vertex_one]
  exact P.atBase _ (fun _ _ => (X.C.U _).one_mem)

theorem scalar {a : ℤ_[w.p]} (ha : a ≠ 0) (B : Local w) (b : IsUnit B.det)
    (h : ¬w.p ∣ A) : P.image (vertex M w (a • B)) = P.target.obj := by
  have u : (a • (1:Local w)).det ≠ 0 := by
    rw [Matrix.det_smul,Matrix.det_one,mul_one]
    exact pow_ne_zero _ ha
  have k : ((a • (1:Local w)) * B).det ≠ 0 := by rw [Matrix.det_mul];exact mul_ne_zero u b.ne_zero
  have e : (a • B) = (a • (1:Local w)) * B := by rw [Matrix.smul_mul,one_mul]
  rw [e,vertex_eq _ _ k,Data.times _ u b.ne_zero,Data.central,one_mul]
  apply P.atBase
  apply inside_slot
  exact (splitAt M w).inside X.subgroups w.odd h b

def table {L : Fin d → ℝ} (h : ¬w.p ∣ A) (e : Equations X M w L) : Table P.target w L where
  T := neighborMatrix X M w e
  position B := P.image (vertex M w B)
  base := P.base w
  central B b := P.scalar w (Nat.cast_ne_zero.mpr w.prime.ne_zero) B b h
  test := P.local_test w h
  tally B b j := by
    have g (i : Index w.p) : (B*i.matrix ℤ_[w.p]).det ≠ 0 := by
      rw [Matrix.det_mul]
      exact mul_ne_zero b (Reindex.live i)
    rw [P.atClass _ (vertex_admissible _ _ b),counts X M w e h b]
    exact Finset.sum_congr rfl fun i _ => by rw [P.atClass _ (vertex_admissible _ _ (g i))]

end View

end Pollock.Canonical
