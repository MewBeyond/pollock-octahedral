module

public import Pollock.Canonical.Central

/-! The finite torus classes before forgetting the embedded axis.
    Two different classes may have the same underlying lattice class. -/
@[expose] public section
noncomputable section
namespace Pollock.Toric
open Orbit Pollock.Lattice Canonical
variable {m N : ℕ}

structure Setup (m N : ℕ) : Prop where
  level : m ∣ 7410
  multiple : m ∣ N
  pos : 0 < N
  seed : Seed N

variable (S : Setup m N) (C : Catalogue m)

include S in
theorem Setup.regular : sqn (initial N) ≠ 0 := by
  rw [initial_norm S.seed];exact Int.natCast_ne_zero.mpr S.pos.ne'

include S in
theorem Setup.valid : Aligned (Alignment.align (initial N) m) (initial N) m :=
  Alignment.aligned S.level S.multiple S.pos (initial_norm S.seed)

def pivot := fromTuple (Alignment.align (initial N) m) (Action.aligned _ S.level)

abbrev Axis (N : ℕ) := T (initial N)

def located (t : Axis N) := point (U C) (t.val * pivot S)

def relation : Setoid (Axis N) where
  r x y := ∃ g : Hurwitz.G, embed g ∈ anchor (initial N) ∧ g • located S C y = located S C x
  iseqv := by
    refine ⟨fun x => ⟨1,by rw [map_one];exact (anchor _).one_mem,one_smul ..⟩,?_,?_⟩
    · rintro x y ⟨g,h,e⟩
      exact ⟨g⁻¹,by rw [map_inv];exact (anchor _).inv_mem h,inv_smul_eq_iff.mpr e.symm⟩
    rintro x y z ⟨g,u,e⟩ ⟨k,v,w⟩
    exact ⟨g*k,by rw [map_mul];exact (anchor _).mul_mem u v,by rw [mul_smul,w,e]⟩

abbrev Site := Quotient (relation S C)
def site (t : Axis N) : Site S C := Quotient.mk _ t

theorem every : Function.Surjective (site S C) := Quotient.exists_rep

theorem same (x y : Axis N) : site S C x = site S C y ↔
    ∃ g : Hurwitz.G, embed g ∈ anchor (initial N) ∧ g • located S C y = located S C x :=
  Quotient.eq

theorem related {x y : Axis N} (e : site S C x = site S C y) (t : Axis N) :
    site S C (t*x) = site S C (t*y) := by
  obtain ⟨g,h,a⟩ := (same S C x y).mp e
  refine (same S C _ _).mpr ⟨g,h,?_⟩
  rw [located,located,acts_on] at a
  rw [located,located,acts_on,Subgroup.coe_mul,Subgroup.coe_mul,
    mul_assoc,mul_assoc,← mul_assoc (embed g),commutes S.regular h t.property,
    mul_assoc,Canonical.translate]
  exact a

instance : MulAction (Axis N) (Site S C) where
  smul t := Quotient.lift (fun x => site S C (t*x)) (fun _ _ e =>
    related S C (Quotient.sound e) t)
  one_smul z := by
    obtain ⟨x,rfl⟩ := every S C z
    exact congrArg (site S C) (one_mul x)
  mul_smul t u z := by
    obtain ⟨x,rfl⟩ := every S C z
    exact congrArg (site S C) (mul_assoc t u x)

theorem moves (x y : Site S C) : ∃ t : Axis N, t • x = y := by
  obtain ⟨a,rfl⟩ := every S C x
  obtain ⟨b,rfl⟩ := every S C y
  exact ⟨b*a⁻¹,congrArg (site S C) (inv_mul_cancel_right b a)⟩

end Pollock.Toric
