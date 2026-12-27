module

public import Pollock.Hurwitz.Shells

/-! Normalized isometries at a tuple of odd vertices. Two integral
    shells, with simultaneous sign removed, give 24 choices. -/
@[expose] public section
noncomputable section
namespace Pollock.Hurwitz

def positive (x : H) : Prop :=
  x.a > 0 ∨ (x.a = 0 ∧ (x.b > 0 ∨ (x.b = 0 ∧ (x.c > 0 ∨ (x.c = 0 ∧ x.d > 0)))))

def opposite (x : H) := sub (scalar 0) x

theorem twice (x : H) : opposite (opposite x) = x := by
  apply H.ext <;> simp [opposite,sub,scalar]

theorem sign (x : H) (hx : 0 < size x) : positive (opposite x) ↔ ¬positive x := by
  have h : x.a ≠ 0 ∨ x.b ≠ 0 ∨ x.c ≠ 0 ∨ x.d ≠ 0 := by
    by_contra! h
    simp [size,weight,h] at hx
  dsimp only [positive,opposite,sub,scalar]
  omega

theorem size_opposite (x : H) : size (opposite x) = size x := by
  apply Nat.cast_injective (R := ℚ)
  rw [rat_size,rat_size,opposite,rat_sub,rat_scalar,Int.cast_zero,zero_sub,Quaternion.normSq_neg]

namespace Vertex
variable (v : Vertex)

abbrev Lift (n : ℕ) := {x // v.ideal x ∧ size x = v.k*n}

def multiply (n : ℕ) (g : H) (hg : v.ideal g) (hn : size g = v.k) :
    Shell n → v.Lift n := fun x =>
  ⟨prod g x.val,v.closed.right hg _,by rw [size_prod,hn,x.property]⟩

theorem lift_card (n : ℕ) : Nat.card (v.Lift n) = Nat.card (Shell n) := by
  obtain ⟨g,hg,hn,div⟩ := v.generator
  have h : rat g ≠ 0 := mt (size_zero g).mpr (hn ▸ v.pos.ne' : size g ≠ 0)
  symm
  apply Nat.card_congr (Equiv.ofBijective (v.multiply n g hg hn) ?_)
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ e
    have he : prod g x = prod g y := congrArg Subtype.val e
    apply Subtype.ext
    apply rat_injective
    apply mul_left_cancel₀ h
    rw [← rat_prod,← rat_prod,he]
  · rintro ⟨x,hx,e⟩
    obtain ⟨q,rfl⟩ := div x hx
    rw [size_prod,hn] at e
    exact ⟨⟨q,Nat.eq_of_mul_eq_mul_left v.pos e⟩,rfl⟩

abbrev Signed := {x : H // v.ideal x ∧ (size x = v.k ∨ size x = v.k*2)}

def shells : (v.Lift 1 ⊕ v.Lift 2) ≃ v.Signed where
  toFun
    | .inl x => ⟨x.val,x.property.1,Or.inl (by simpa using x.property.2)⟩
    | .inr x => ⟨x.val,x.property.1,Or.inr x.property.2⟩
  invFun x := if h : size x.val = v.k then
    .inl ⟨x.val,x.property.1,by simpa using h⟩
    else .inr ⟨x.val,x.property.1,x.property.2.resolve_left h⟩
  left_inv := by
    rintro (⟨x,hx,e⟩|⟨x,hx,e⟩) <;> dsimp only
    · rw [dite_eq_left (by simpa using e)]
    · rw [dite_eq_right (by have := v.pos; omega)]
  right_inv := by
    intro x
    dsimp only
    by_cases h : size x.val = v.k
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]

theorem signed_card : Nat.card v.Signed = 48 := by
  have a := (v.lift_card 1).trans two_shells.1
  have b := (v.lift_card 2).trans two_shells.2
  have : Finite (v.Lift 1) := (Nat.card_ne_zero.mp (by omega : Nat.card (v.Lift 1) ≠ 0)).2
  have : Finite (v.Lift 2) := (Nat.card_ne_zero.mp (by omega : Nat.card (v.Lift 2) ≠ 0)).2
  rw [← Nat.card_congr v.shells,Nat.card_sum,a,b]

abbrev Rotation := {x : v.Signed // positive x.val}

theorem nz (x : v.Signed) : 0 < size x.val := by
  have := x.property.2
  have := v.pos
  omega

def flip (x : v.Signed) : v.Signed := by
  have h : v.ideal (scalar 0) := by
    have hz := v.closed.diff v.central v.central
    simpa [sub,scalar] using hz
  exact ⟨opposite x.val,v.closed.diff h x.property.1,by rw [size_opposite]; exact x.property.2⟩

theorem flip_twice (x : v.Signed) : v.flip (v.flip x) = x := Subtype.ext (twice x.val)

theorem flip_sign (x : v.Signed) : positive (v.flip x).val ↔ ¬positive x.val :=
  sign x.val (v.nz x)

def orient : v.Rotation × Bool ≃ v.Signed := by
  classical
  refine { toFun := fun x => if x.2 then v.flip x.1.val else x.1.val
           invFun := fun x => if h : positive x.val then (⟨x,h⟩,false)
             else (⟨v.flip x,(v.flip_sign x).mpr h⟩,true)
           left_inv := ?_
           right_inv := ?_ }
  · rintro ⟨⟨x,h⟩,b⟩
    cases b <;> simp [h,v.flip_sign,v.flip_twice]
  · intro x
    by_cases h : positive x.val <;> simp [h,v.flip_twice]

theorem rotations : Nat.card v.Rotation = 24 := by
  have e := Nat.card_congr v.orient
  rw [Nat.card_prod,v.signed_card,show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card]; rfl] at e
  omega

instance : Finite v.Rotation := (Nat.card_ne_zero.mp (by rw [v.rotations]; decide)).2

def label : v.Rotation ≃ Fin 24 := Finite.equivFinOfCardEq v.rotations

end Vertex
end Pollock.Hurwitz
