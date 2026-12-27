module

public import Pollock.Canonical.Rows
public import Pollock.Circuit.Fibers

/-! Read a position in the local tree using the same rotation as the
    one used for the translated spectral vectors. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Orbit.Split Orbit.Action Pollock.Even

variable {A d s : ℕ} {v : Valid A s} (X : Chart v d)
    {f : Fin d → ℝ} (M : Volume A d f) (w : Hurwitz.Place)

def splitAt := M.transport.diagram.space.D w

open scoped Classical in
def vertex (B : Circuit.Local w) : Action :=
  if h : B.det ≠ 0 then slot ((splitAt M w).send B h) else 1

theorem vertex_eq {B : Circuit.Local w} (e : B.det ≠ 0) :
    vertex M w B = slot ((splitAt M w).send B e) := by
  rw [vertex,dite_eq_left e]

theorem vertex_admissible {B : Circuit.Local w} (e : B.det ≠ 0) :
    Restricted (vertex M w B) := by
  rw [vertex_eq _ _ e]
  exact Orbit.single _

theorem vertex_one : vertex M w 1 = 1 := by
  rw [vertex_eq _ _ (by simp),Data.neutral]
  apply Action.ext
  intro p _
  by_cases e : p = w.p
  · subst p;exact center _
  exact off_center _ e

theorem vertex_hop (B : Circuit.Local w) (e : B.det ≠ 0) (i : Index w.p) :
    vertex M w (B*i.matrix _) = vertex M w B * hop (splitAt M w) i := by
  have h := Reindex.live i
  have t : (B*i.matrix ℤ_[w.p]).det ≠ 0 := by rw [Matrix.det_mul];exact mul_ne_zero e h
  rw [vertex_eq _ _ t,vertex_eq _ _ e,Data.times _ e h,hop,Reindex.arrow]
  apply Action.ext
  intro p _
  rw [run_mul]
  by_cases b : p = w.p
  · subst p; rw [center,center,center]
  rw [off_center _ b,off_center _ b,off_center _ b,mul_one]

def Equations (L : Fin d → ℝ) : Prop :=
  ∀ i : Fin d, X.Equation (splitAt M w) (fun x => (M.frame.U x i.succ:ℂ))
    ((Real.sqrt w.p * L i:ℝ):ℂ)

def neighborMatrix {L : Fin d → ℝ} (h : Equations X M w L) : Moment.Neighbors M w.p L where
  T i := row X (splitAt M w) (X.rep i)
  degree _ := degree _ _ _
  eigen i := real_row X (splitAt M w) (fun j => M.frame.U j i.succ) _ (h i)

theorem counts {L : Fin d → ℝ} (h : Equations X M w L) (hp : ¬w.p ∣ A)
    {B : Circuit.Local w} (hb : B.det ≠ 0) (j : Fin (d+1)) :
    (neighborMatrix X M w h).T (X.label (vertex M w B)) j =
      ∑ i : Index w.p, if X.label (vertex M w (B*i.matrix _)) = j then 1 else 0 := by
  change row X (splitAt M w) (X.rep (X.label (vertex M w B))) j = _
  rw [row_eq _ _ w.odd hp _ (vertex_admissible _ _ hb),row]
  simp_rw [vertex_hop M w B hb]

end Pollock.Canonical
