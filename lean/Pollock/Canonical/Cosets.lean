module

public import Pollock.Canonical.Embedding
public import Pollock.Orbit.Atlas

/-! Cosets of the local stabilizers, with the actual diagonal action.
    Every class has a representative of finite support. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Hurwitz
variable {S T : Subgroup Ad} {m : ℕ}

abbrev Cosets (S : Subgroup Ad) := Ad ⧸ S
def point (S : Subgroup Ad) (x : Ad) : Cosets S := QuotientGroup.mk x

instance rationalAction (S : Subgroup Ad) : MulAction G (Cosets S) :=
  MulAction.compHom _ embed

theorem acts_on (g : G) (x : Ad) :
    g • point S x = point S (embed g*x) := rfl

theorem points (S : Subgroup Ad) : Function.Surjective (point S) :=
  QuotientGroup.mk_surjective

theorem equals {x y : Ad} : point S x = point S y ↔ y⁻¹*x ∈ S :=
  eq_comm.trans QuotientGroup.eq

theorem translate {x y : Ad} (z : Ad) :
    point S (z*x) = point S (z*y) ↔ point S x = point S y := by
  rw [equals,equals,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

def project (h : S ≤ T) : Cosets S → Cosets T :=
  Quotient.lift (point T) fun _ _ e => QuotientGroup.eq.mpr (h (QuotientGroup.leftRel_apply.mp e))

theorem projected (h : S ≤ T) (x : Ad) : project h (point S x) = point T x := rfl

theorem projects (h : S ≤ T) (g : G) (x : Cosets S) :
    project h (g • x) = g • project h x := by
  obtain ⟨y,rfl⟩ := points S x
  rfl

def cut (x : Ad) (k : ℕ) : Action := ⟨fun p => if p ≤ k then evalAt p x else 1⟩

theorem cut_finite (x : Ad) (k : ℕ) : (cut x k).Restricted := by
  refine ⟨?_,k,fun p _ h => by simp [cut,h.not_ge]⟩
  intro p _
  by_cases h : p ≤ k
  · simp only [cut,ite_eq_left h]
    exact acts x p
  simp only [cut,ite_eq_right h]
  exact ⟨_,Alignment.Turn.identity_act.symm⟩

theorem shortened (C : Catalogue m) (hm : m ∣ 7410) (x : Ad) :
    ∃ a : Action, ∃ h : a.Restricted, point (U C) (fromTuple a h) = point (U C) x := by
  obtain ⟨t,g⟩ := x.property.2
  let k := max 7410 t
  refine ⟨_,cut_finite x k,equals.mpr (inU.mpr ?_)⟩
  intro p _
  rw [map_mul,map_inv]
  change (evalAt p x)⁻¹ * (if p ≤ k then evalAt p x else 1) ∈ C.U p
  split
  · rw [inv_mul_cancel];exact (C.U p).one_mem
  rename_i lt
  have hp : p%2=1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by unfold k at lt;omega)
  have hn : ¬p ∣ m := fun d => lt ((Nat.le_of_dvd (by decide) (d.trans hm)).trans (le_max_left _ _))
  obtain ⟨r,h,b⟩ := g p (by unfold k at lt;omega)
  rw [mul_one]
  apply (C.U p).inv_mem
  change x.val.run p ∈ C.U p
  rw [h]
  exact C.odd_in _ hp _ (Or.inl ⟨b,fun e => (hn e).elim⟩)

end Pollock.Canonical
