module

public import Pollock.Circuit.Index

/-! All rational transporters to a specified local vertex, labeled
    by the integral rows of the norm count. -/
@[expose] public section
noncomputable section
namespace Pollock.Circuit
open Hurwitz Edges Pollock.Even Moment.Paths

variable {A d : ℕ} {f : Fin d → ℝ} {M : Volume A d f} {u : Target M} {v : Place}

/-- The action at an index-p² vertex is specified before deciding
    which vertices return to the global target class. -/
structure Window (u : Target M) (v : Place) where
  atIndex : Idx v → M.transport.diagram.C
  move : ∀ (q : Element), rat q ≠ 0 → ∀ i,
    (proj q • u.obj = atIndex i ↔ matchesAt M.transport.diagram.space.D u.tuple v q i)

namespace Window
variable (W : Window u v)

abbrev Movers (i : Idx v) := {g : G // g • u.obj = W.atIndex i}
abbrev Visits := Σ i, W.Movers i

theorem unique (ha : A ∣ 3705) (hp : v.p.Coprime (2*A)) (x : u.Source v.p) :
    ∃! i, proj x.val • u.obj = W.atIndex i := by
  have hx := nz ha v.prime.pos x.property.2
  simp_rw [W.move _ hx,matchesAt,and_iff_right (ordinary_rest x.property.2 _),
    and_iff_right x.property.1]
  exact prescribed hp x.property.2 _

theorem lift (ha : A ∣ 3705) (i : Idx v) (g : W.Movers i) :
    ∃ q, rat q ≠ 0 ∧ proj q = g.val ∧ correctSize A v.p q := by
  obtain ⟨x,hx,hg⟩ := has_primitive g.val
  have h := (W.move x hx.1 i).mp (by rw [hg];exact g.property)
  obtain ⟨y,hy,e,aw,l⟩ := represent v _ hx _ (basis_det i) h.2.2
  have t := (W.move y hy i).mp (by rw [e,hg];exact g.property)
  exact ⟨y,hy,e.trans hg,allowed_size ha aw t.1 t.2.1 l⟩

theorem lift_sign (ha : A ∣ 3705) (i : Idx v) (g : W.Movers i) (b : Fin 2) :
    ∃ q : u.Source v.p, proj q.val = g.val ∧ bit q.val = b := by
  obtain ⟨x,hx,e,h⟩ := W.lift ha i g
  have source (q : Element) (w : correctSize A v.p q) (eq : proj q = g.val) :
      byEdges M.transport.diagram.space.D u.tuple q :=
    ((W.move q (nz ha v.prime.pos w) i).mp (by rw [eq];exact g.property)).2.1
  by_cases hb : bit x = b
  · exact ⟨⟨x,source x h e,h⟩,e,hb⟩
  have t : correctSize A v.p (opposite x) := by
    simpa only [correctSize,size_opposite] using h
  have f := (proj_opposite x hx).trans e
  exact ⟨⟨opposite x,source _ t f,t⟩,f,by change bit (opposite x) = b;have := different _ hx;omega⟩

def record (ha : A ∣ 3705) (hp : v.p.Coprime (2*A)) (x : u.Source v.p) :
    Fin 2 × W.Visits :=
  ⟨bit x.val,⟨(W.unique ha hp x).exists.choose,proj x.val,(W.unique ha hp x).exists.choose_spec⟩⟩

def visits (ha : A ∣ 3705) (hp : v.p.Coprime (2*A)) :
    u.Source v.p ≃ Fin 2 × W.Visits := by
  apply Equiv.ofBijective (W.record ha hp)
  constructor
  · intro x y e
    exact Subtype.ext (bit_inj ha v.prime.pos x.property.2 y.property.2
      (congrArg (fun z => z.2.2.val) e) (congrArg Prod.fst e))
  rintro ⟨b,i,g⟩
  obtain ⟨x,e,t⟩ := W.lift_sign ha i g b
  refine ⟨x,Prod.ext t (Sigma.subtype_ext ?_ e)⟩
  exact (W.unique ha hp x).unique (W.unique ha hp x).exists.choose_spec (by rw [e];exact g.property)

def rows (ha : A ∣ 3705) (hp : v.p.Coprime (2*A)) :
    Reps A v.p ≃ Fin 2 × W.Visits :=
  (enumerate ha hp v.prime.pos u.atEdge).symm.trans (W.visits ha hp)

end Window
end Pollock.Circuit
