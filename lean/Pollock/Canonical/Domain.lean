module

public import Pollock.Canonical.Atoms

/-! The finite-adelic torus modulo the subgroup of rational points.
    Its projection to the sites commutes with translation. -/
@[expose] public section
noncomputable section
namespace Pollock.Toric
open Orbit Pollock.Lattice Canonical
variable {m N : ℕ} (S : Setup m N) (C : Catalogue m)

def rationalSub (N : ℕ) : Subgroup (Axis N) :=
  embed.range.comap (anchor (initial N)).subtype

abbrev Domain (N : ℕ) := Axis N ⧸ rationalSub N

def projection : Domain N → Site S C :=
  Quotient.lift (site S C) (by
    intro x y h
    obtain ⟨g,e⟩ := show ∃ g : Hurwitz.G, embed g = (x⁻¹*y).val from
      QuotientGroup.leftRel_apply.mp h
    apply Eq.symm
    apply (same S C _ _).mpr
    refine ⟨g,e.symm ▸ (x⁻¹*y).property,?_⟩
    have b : embed g * x.val = y.val := by
      rw [e,commutes S.regular (x⁻¹*y).property x.property,← Subgroup.coe_mul,mul_inv_cancel_left]
    rw [located,located,acts_on,← mul_assoc,b])

theorem surjects : Function.Surjective (projection S C) := by
  intro z
  obtain ⟨x,rfl⟩ := every S C z
  exact ⟨QuotientGroup.mk x,rfl⟩

theorem equivariant (t : Axis N) (ω : Domain N) :
    projection S C (t • ω) = t • projection S C ω := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective ω
  rfl

theorem count_pos : 0 < count S C := Nat.card_pos

def weight := (1:ℝ) / count S C

theorem weight_pos : 0 < weight S C := one_div_pos.mpr (Nat.cast_pos.mpr (count_pos _ _))

theorem total : ∑ _i : Fin (count S C), weight S C = 1 := by
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,weight,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (count_pos S C).ne')]

def mean (f : Site S C → ℝ) :=
  ∑ i, weight S C * f (numbering S C i)

end Pollock.Toric
