module

public import Pollock.Circuit.Window

/-! Every returning matrix has a torsor of rational rotations. -/
@[expose] public section
noncomputable section
namespace Pollock.Circuit.Window
open Hurwitz Edges Pollock.Even Moment.Paths

variable {A d : ℕ} {f : Fin d → ℝ} {M : Volume A d f} {u : Target M} {v : Place}
    (W : Window u v)

def label (i : Idx v) := M.transport.diagram.index (W.atIndex i)

abbrev Returning := {i : Idx v // W.label i = 0}

instance : Finite W.Returning := by unfold Returning;infer_instance

theorem iff_mover (i : Idx v) :
    W.label i = 0 ↔ ∃ g : G, g • u.obj = W.atIndex i := by
  have h₀ : M.transport.diagram.index u.obj = 0 := u.origin
  obtain ⟨r,hr⟩ := (M.transport.diagram.classify _ _).mp h₀
  rw [label,M.transport.diagram.classify]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g*r⁻¹,by rw [mul_smul,← hr,inv_smul_smul,hg]⟩
  rintro ⟨g,hg⟩
  exact ⟨g*r,by rw [mul_smul,hr,hg]⟩

def sectionAt (i : W.Returning) : G := ((W.iff_mover i.val).mp i.property).choose

theorem reaches (i : W.Returning) : W.sectionAt i • u.obj = W.atIndex i.val :=
  ((W.iff_mover i.val).mp i.property).choose_spec

def fiber : W.Visits ≃ W.Returning × u.GroupAt where
  toFun x :=
    let i : W.Returning := ⟨x.1,(W.iff_mover _).mpr ⟨x.2.val,x.2.property⟩⟩
    (i,⟨(W.sectionAt i)⁻¹*x.2.val,by
      rw [mul_smul,x.2.property]
      exact (congrArg (fun w => (W.sectionAt i)⁻¹ • w) (W.reaches i).symm).trans
        (inv_smul_smul _ _)⟩)
  invFun x := ⟨x.1.val,W.sectionAt x.1*x.2.val,by rw [mul_smul,x.2.property,W.reaches]⟩
  left_inv x := Sigma.subtype_ext rfl (mul_inv_cancel_left _ _)
  right_inv x := Prod.ext rfl (Subtype.ext (inv_mul_cancel_left _ _))

def carries (ha : A ∣ 3705) (hp : v.p.Coprime (2*A)) :
    Reps A v.p ≃ W.Returning × Reps A 1 := by
  refine (W.rows ha hp).trans <|
    ((Equiv.refl _).prodCongr W.fiber).trans ?_
  let e : Fin 2 × u.GroupAt ≃ Reps A 1 :=
    (u.home ha).symm.trans (enumerate ha (Nat.coprime_one_left _) (by decide : 0 < 1) u.atEdge)
  exact (Equiv.prodAssoc _ _ _).symm.trans <|
    ((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans <|
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr e)

end Pollock.Circuit.Window
