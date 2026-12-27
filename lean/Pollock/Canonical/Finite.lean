module

public import Pollock.Canonical.Vectors

/-! Finiteness of the quotient by the rational centralizer. A class
    is determined by an integral vector and the local directions after
    taking the vertex back to the standard one. -/
@[expose] public section
noncomputable section
namespace Pollock.Toric
open Orbit Pollock.Lattice Canonical Stabilizer
variable {m N : ℕ}

abbrev Vectors (N : ℕ) := {y : V ℤ // sqn y = N}

instance (N : ℕ) : Finite (Vectors N) := by
  let I := ↥(Set.Icc (-(N:ℤ)) (N:ℤ))
  have inBox (a : ℤ) (h : a^2 ≤ (N:ℤ)) : a ∈ Set.Icc (-(N:ℤ)) N := by
    exact ⟨by nlinarith,by nlinarith⟩
  have bound (y : Vectors N) : y.val.x^2 ≤ (N:ℤ) ∧ y.val.y^2 ≤ (N:ℤ) ∧ y.val.z^2 ≤ (N:ℤ) := by
    have e := y.property
    unfold sqn at e
    exact ⟨by nlinarith,by nlinarith,by nlinarith⟩
  let f : Vectors N → I × I × I := fun y =>
    (⟨_,inBox _ (bound y).1⟩,⟨_,inBox _ (bound y).2.1⟩,⟨_,inBox _ (bound y).2.2⟩)
  apply Finite.of_injective f
  intro a b e
  exact Subtype.ext (extV (congrArg (fun x => x.1.val) e) (congrArg (fun x => x.2.1.val) e)
    (congrArg (fun x => x.2.2.val) e))

theorem odd_level (hm : m ∣ 7410) : ∃ A r, Level m A r := by
  by_cases d : 2 ∣ m
  · obtain ⟨A,rfl⟩ := d
    exact ⟨A,3,Canonical.marked ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hm)⟩
  have c := (Nat.prime_two.coprime_iff_not_dvd.mpr d).symm
  exact ⟨m,1,Canonical.unmarked (c.dvd_of_dvd_mul_left (show m ∣ 2*3705 from hm))⟩

variable (S : Setup m N) (C : Catalogue m)
    {A r : ℕ} (F : Slice K (U C) (Directions A r))

def placed (z : Site S C) (y : Vectors N) (b : Directions A r) :=
  ∃ g : Hurwitz.G, (∀ p : ℕ, ∀ [Fact p.Prime], evalAt p (embed g) (over (initial N)) = over y.val) ∧
    ∃ t : Axis N, site S C t = z ∧ g • located S C t = point (U C) (F.atKey b)

theorem bounded (z : Site S C) : ∃ a : Vectors N × Directions A r, placed S C F z a.1 a.2 := by
  obtain ⟨t,rfl⟩ := every S C z
  obtain ⟨g,e⟩ := class_one (point K (t.val*pivot S))
  rw [acts_on,mul_one,eq_comm,equals,← map_inv] at e
  obtain ⟨y,w,f⟩ := integralized S t g⁻¹ e
  obtain ⟨b,h,_⟩ := F.covers _ e
  exact ⟨(⟨y,w⟩,b),g⁻¹,f,t,rfl,equals.mpr h⟩

theorem separates {z u : Site S C} {y : Vectors N} {b : Directions A r}
    (h : placed S C F z y b) (k : placed S C F u y b) : z = u := by
  obtain ⟨g,a,t,rfl,e⟩ := h
  obtain ⟨j,c,s,rfl,l⟩ := k
  refine (same S C _ _).mpr ⟨g⁻¹*j,?_,?_⟩
  · intro p _
    change evalAt p (embed (g⁻¹*j)) (over (initial N)) = _
    rw [map_mul,map_inv,map_mul,map_inv,Equiv.Perm.mul_apply,c]
    exact (Equiv.symm_apply_eq _).mpr (a p).symm
  rw [mul_smul,l,← e,inv_smul_smul]

instance finite_sites : Finite (Site S C) := by
  obtain ⟨A,r,L⟩ := odd_level S.level
  let F := direct Hurwitz.standard L C S.level
  choose f g using bounded S C F
  apply Finite.of_injective f
  intro z u e
  have a := g z
  rw [e] at a
  exact separates S C F a (g u)

instance inhabited_sites : Nonempty (Site S C) := ⟨site S C 1⟩

end Pollock.Toric
