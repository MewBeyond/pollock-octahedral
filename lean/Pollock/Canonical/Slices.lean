module

public import Pollock.Canonical.Labels

/-! The two projections of an intersection of stabilizers. Local choices
    give the fibers over every base point. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit

structure Slice (S T : Subgroup Ad) (B : Type) where
  atKey : B → Ad
  mem : ∀ b, atKey b ∈ S
  covers : ∀ k ∈ S, ∃! b, (atKey b)⁻¹ * k ∈ T

namespace Slice
variable {S T J : Subgroup Ad} {B : Type} (F : Slice S T B)
    (sub : J ≤ S) (eq : J = S ⊓ T) (x : Ad)

def marked (b : B) : {y : Cosets J // project sub y = point S x} :=
  ⟨point J (x*F.atKey b),by
    rw [projected,equals,inv_mul_cancel_left]
    exact F.mem b⟩

include eq in
theorem marked_bijective : Function.Bijective (F.marked sub x) := by
  constructor
  · intro b c e
    have w : point J (x*F.atKey b) = point J (x*F.atKey c) := congrArg Subtype.val e
    rw [translate,equals,eq] at w
    exact (F.covers _ (F.mem b)).unique
      (by rw [inv_mul_cancel];exact T.one_mem) w.2
  rintro ⟨y,h⟩
  obtain ⟨z,rfl⟩ := points J y
  rw [projected,equals] at h
  obtain ⟨b,k,_⟩ := F.covers _ h
  refine ⟨b,Subtype.ext ?_⟩
  change point J (x*F.atKey b) = point J z
  rw [eq_comm,equals,mul_inv_rev,mul_assoc,eq]
  exact ⟨S.mul_mem (S.inv_mem (F.mem b)) h,k⟩

def atPoint (eq : J = S ⊓ T) (x : Ad) :
    B ≃ {y : Cosets J // project sub y = point S x} :=
  Equiv.ofBijective _ (F.marked_bijective sub eq x)

theorem atOrigin (eq : J = S ⊓ T) (b : B) :
    (F.atPoint sub eq 1 b).val = point J (F.atKey b) :=
  congrArg (point J) (one_mul _)

def fiber (eq : J = S ⊓ T) (c : Cosets S) :
    {y : Cosets J // project sub y = c} ≃ B := by
  let x := (points S c).choose
  have h : point S x = c := (points S c).choose_spec
  rw [← h]
  exact (F.atPoint sub eq x).symm

end Slice

end Pollock.Canonical
