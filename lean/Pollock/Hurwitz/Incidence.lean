module

public import Pollock.Hurwitz.Action

/-! Incidence with a marked family of edges. V is the space of first
    vertices, O the oriented objects, C the underlying objects. -/
@[expose] public section
noncomputable section
namespace Pollock.Hurwitz

structure Diagram (T I E : Type) (s : I → ℕ) where
  V : Type
  O : Type
  C : Type
  [actV : MulAction G V]
  [actO : MulAction G O]
  [actC : MulAction G C]
  space : Model V
  source : O → V
  forget : O → C
  source_act : ∀ (g : G) (o : O), source (g • o) = g • source o
  forget_act : ∀ (g : G) (o : O), forget (g • o) = g • forget o
  index : C → I
  rep : I → C
  classify : ∀ (c : C) (i : I), index c = i ↔ ∃ g : G, g • rep i = c
  stab : ∀ i, {g : G // g • rep i = rep i} ≃ Fin (s i)
  directions : T ≃ {o : O // source o = space.base}
  orientations : ∀ i, {o : O // forget o = rep i} ≃ E

attribute [instance] Diagram.actV Diagram.actO Diagram.actC

namespace Diagram
variable {T I E : Type} {s : I → ℕ} (a : Diagram T I E s)

def obj (t : T) := (a.directions t).val
def target (t : T) := a.index (a.forget (a.obj t))

theorem based (t : T) : a.source (a.obj t) = a.space.base := (a.directions t).property

variable (i : I)

abbrev Fiber := {t // a.target t = i}
abbrev Iso (t : a.Fiber i) := {g : G // g • a.rep i = a.forget (a.obj t.val)}
abbrev Oriented := {o : a.O // a.forget o = a.rep i}

def transports (t : a.Fiber i) : a.Iso i t ≃ Fin (s i) := by
  have e := (a.classify _ i).mp t.property
  let k := e.choose
  have hk : k • a.rep i = a.forget (a.obj t.val) := e.choose_spec
  refine Equiv.trans ?_ (a.stab i)
  refine { toFun := fun g => ⟨k⁻¹*g.val,by rw [mul_smul,g.property,← hk,inv_smul_smul]⟩
           invFun := fun g => ⟨k*g.val,by rw [mul_smul,g.property,hk]⟩
           left_inv := fun g => Subtype.ext (mul_inv_cancel_left _ _)
           right_inv := fun g => Subtype.ext (inv_mul_cancel_left _ _) }

abbrev AtBase := Σ t : a.Fiber i, a.Iso i t
abbrev AtRep := Σ u : a.Oriented i, {g : G // g • a.source u.val = a.space.base}

def pull (z : a.AtBase i) : a.AtRep i := by
  let g := z.2.val
  let u := a.obj z.1.val
  have e : g • a.rep i = a.forget u := z.2.property
  refine ⟨⟨g⁻¹ • u,?_⟩,⟨g,?_⟩⟩
  · rw [a.forget_act,← e,inv_smul_smul]
  · rw [a.source_act,smul_inv_smul]
    exact a.based _

def push (z : a.AtRep i) : a.AtBase i := by
  let g := z.2.val
  let y : {o : a.O // a.source o = a.space.base} :=
    ⟨g • z.1.val,by rw [a.source_act];exact z.2.property⟩
  let t := a.directions.symm y
  have h : a.obj t = g • z.1.val := congrArg Subtype.val (a.directions.apply_symm_apply y)
  have e : g • a.rep i = a.forget (a.obj t) := by rw [h,a.forget_act,z.1.property]
  exact ⟨⟨t,(a.classify _ i).mpr ⟨g,e⟩⟩,g,e⟩

theorem push_obj (z : a.AtRep i) :
    a.obj (a.push i z).1.val = z.2.val • z.1.val :=
  congrArg Subtype.val (a.directions.apply_symm_apply _)

def recenter : a.AtBase i ≃ a.AtRep i where
  toFun := a.pull i
  invFun := a.push i
  left_inv z := by
    refine Sigma.subtype_ext (Subtype.ext (a.directions.injective (Subtype.ext ?_))) rfl
    change a.obj (a.push i (a.pull i z)).1.val = a.obj z.1.val
    rw [a.push_obj]
    exact smul_inv_smul z.2.val _
  right_inv z := by
    refine Sigma.subtype_ext (Subtype.ext ?_) rfl
    change z.2.val⁻¹ • a.obj (a.push i z).1.val = z.1.val
    rw [a.push_obj,inv_smul_smul]

def identify : (a.Fiber i × Fin (s i)) ≃ Fin 24 × E :=
  (Equiv.sigmaEquivProd _ _).symm.trans <|
  (Equiv.sigmaCongrRight (a.transports i)).symm.trans <|
  (a.recenter i).trans <|
  (Equiv.sigmaCongr (a.orientations i) fun u => a.space.movers (a.source u.val)).trans <|
  (Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)

end Diagram
end Pollock.Hurwitz
