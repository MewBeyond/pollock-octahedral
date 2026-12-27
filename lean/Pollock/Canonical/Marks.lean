module

public import Pollock.Canonical.Orientation

/-! Assemble arbitrary local labels into tuples. The proof uses each
    marked odd prime exactly once, also when the set of primes is empty. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Hurwitz Edges Stabilizer
abbrev Marks (A : ℕ) (X : Place → Type) := ∀ v : Place, v.p ∣ A → X v
abbrev Pack (A : ℕ) (X : Place → Type) :=
  (Fin (flag A 3) → X p3) × (Fin (flag A 5) → X p5) ×
    (Fin (flag A 13) → X p13) × (Fin (flag A 19) → X p19)

variable {A : ℕ} {X : Place → Type} {v : Place}

theorem occurs (i : Fin (flag A v.p)) : v.p ∣ A := by
  by_contra h
  simpa [flag,h] using i.isLt

def pos (h : v.p ∣ A) : Fin (flag A v.p) := ⟨0,by simp [flag,h]⟩

theorem unique_pos {p : ℕ} (i j : Fin (flag A p)) : i = j := by
  have a := i.isLt
  have b := j.isLt
  have h : flag A p ≤ 1 := by unfold flag;split <;> decide
  omega

def collect (x : Marks A X) : Pack A X :=
  (fun i => x p3 (occurs i),fun i => x p5 (occurs i),
   fun i => x p13 (occurs i),fun i => x p19 (occurs i))

open scoped Classical in
def distribute (ha : A ∣ 3705) (x : Pack A X) : Marks A X := fun v h =>
  if e : v = p3 then e.symm ▸ x.1 (pos (v := p3) (e ▸ h)) else
  if f : v = p5 then f.symm ▸ x.2.1 (pos (v := p5) (f ▸ h)) else
  if g : v = p13 then g.symm ▸ x.2.2.1 (pos (v := p13) (g ▸ h)) else
  have t := (((prime_cases ha h).resolve_left e).resolve_left f).resolve_left g
  t.symm ▸ x.2.2.2 (pos (v := p19) (t ▸ h))

def marks (ha : A ∣ 3705) : Marks A X ≃ Pack A X where
  toFun := collect
  invFun := distribute ha
  left_inv x := by
    funext v h
    rcases prime_cases ha h with rfl|rfl|rfl|rfl <;>
      simp [distribute,collect,p3,p5,p13,p19]
  right_inv x := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> funext i <;>
      simp [distribute,collect,p3,p5,p13,p19] <;>
      exact congrArg _ (unique_pos _ i)

abbrev Lines (A : ℕ) := Marks A Edges.L
abbrev Bits (A : ℕ) := Marks A (fun _ => Fin 2)

theorem marked_iff_all (ha : A ∣ 3705) (t : Lines A) (F : ∀ v : Place, Edges.L v → Prop) :
    allLines (collect t) F ↔ ∀ v : Place, ∀ h : v.p ∣ A, F v (t v h) := by
  constructor
  · intro e v h
    rcases prime_cases ha h with rfl|rfl|rfl|rfl
    · exact e.1 (pos h)
    · exact e.2.1 (pos h)
    · exact e.2.2.1 (pos h)
    exact e.2.2.2 (pos h)
  exact fun e => ⟨fun _ => e _ _,fun _ => e _ _,fun _ => e _ _,fun _ => e _ _⟩

def changeLabels {Y Z : Type} [Finite Y] [Finite Z] (h : Nat.card Y = Nat.card Z) : Y ≃ Z :=
  (Finite.equivFinOfCardEq h).trans (Finite.equivFin Z).symm

def bits (ha : A ∣ 3705) : Bits A ≃ Choices A :=
  (marks ha).trans (changeLabels (by
    simp only [Pack,Nat.card_prod,Nat.card_fun,Nat.card_fin,places,pow_add]
    ring))

def labels (A r : ℕ) : Fin r × Tuples A ≃ Directions A r :=
  changeLabels (by
    simp only [Tuples,Directions,Nat.card_prod,Nat.card_fun,Nat.card_fin]
    have c (v : Place) : Nat.card (Edges.L v) = v.p+1 := by
      simp [Edges.L,Line,Nat.card_eq_fintype_card,ZMod.card]
    simp only [c]
    rfl)

def keys (ha : A ∣ 3705) (r : ℕ) : Fin r × Lines A ≃ Directions A r :=
  ((Equiv.refl _).prodCongr (marks ha)).trans (labels A r)

end Pollock.Canonical
