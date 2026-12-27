module

public import Pollock.Canonical.Fixed

/-! The stabilizer of the axis inside the restricted product is
    abelian. Its rational subgroup is obtained by taking the preimage. -/
@[expose] public section
noncomputable section
namespace Pollock.Toric
open Orbit Orbit.Alignment Pollock.Lattice Canonical
variable {p : ℕ} [Fact p.Prime]

theorem axis_commute {a b : Turn p} {r s : ℤ_[p]} {v : V ℤ_[p]}
    (h : a.w = scale r v) (k : b.w = scale s v) : a.act*b.act = b.act*a.act := by
  have w : a.compose b = b.compose a := by
    have e : Turn.realPart a b = Turn.realPart b a := by simp only [Turn.realPart,dot];ring
    have f : Turn.imag a b = Turn.imag b a := by
      apply extV <;> simp only [Turn.imag,h,k,scale] <;> ring
    simp only [Turn.compose,e,f]
  rw [← Turn.act_compose,← Turn.act_compose,w]

def anchor (ξ : V ℤ) : Subgroup Ad where
  carrier := {x | Fixes x.val ξ}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b h k p _
    change evalAt p (a*b) (over ξ) = _
    rw [map_mul,Equiv.Perm.mul_apply]
    exact (congrArg (evalAt p a) (k p)).trans (h p)
  inv_mem' := by
    intro a h p _
    change evalAt p (a⁻¹) (over ξ) = _
    rw [map_inv]
    exact (Equiv.symm_apply_eq _).mpr (h p).symm

def rational (ξ : V ℤ) := (anchor ξ).comap embed
abbrev T (ξ : V ℤ) := ↥(anchor ξ)

variable {ξ : V ℤ} (n : sqn ξ ≠ 0)

include n in
theorem inside_iff {x : Ad} : x ∈ anchor ξ ↔ Centralizer.Inside x.val ξ := by
  refine ⟨?_,Centralizer.fixes⟩
  intro e p _
  obtain ⟨r,h⟩ := acts x p
  have hp : sqn (over ξ : V ℤ_[p]) ≠ 0 := by
    simpa [over,sqn] using (Int.cast_ne_zero.mpr n : (↑(sqn ξ):ℤ_[p]) ≠ 0)
  have t : r.act (raiseV (over ξ)) = raiseV (over ξ) := by
    rw [← h,raise_over]
    exact e p
  obtain ⟨u,z,k,l⟩ := local_inside r _ hp t
  exact ⟨u,z,h.trans k,l⟩

include n in
theorem commutes {x y : Ad} (a : x ∈ anchor ξ) (b : y ∈ anchor ξ) : x*y = y*x := by
  apply Subtype.ext
  apply Action.ext
  intro p _
  obtain ⟨r,u,e,h⟩ := (inside_iff n).mp a p
  obtain ⟨t,v,f,k⟩ := (inside_iff n).mp b p
  change x.val.run p*y.val.run p = y.val.run p*x.val.run p
  rw [e,f]
  exact axis_commute h k

end Pollock.Toric
