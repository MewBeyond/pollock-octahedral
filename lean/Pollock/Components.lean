module

public import Pollock.Plane
public import Pollock.Nodal
public import Pollock.Lehmer

/-! An interface in which the genus-one input is needed only in the
    smooth case. The component is irreducible after every field extension.
    The two exceptional types have closed point-count proofs. -/
@[expose] public section
noncomputable section
namespace Pollock.PrimeBox

def Absolute (p l : ℕ) : Prop :=
  ∀ {K : Type} [Field K] (i : ZMod p →+* K),
    if p ∣ l then Irreducible (Plane.conic K)
    else Irreducible (Plane.cubic (i (l:ZMod p)))

def GenusOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ l : ℕ, Absolute p l → ¬ p ∣ l →
    243*(l:ZMod p)^2+8 ≠ 0 →
      |((fibre p l).card : ℝ) - ((p:ℝ)+1)| ≤ 2*Real.sqrt p + 3

def Additive : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ l : ℕ, Absolute p l → ∀ (z w : ZMod p),
    ¬ (z = 0 ∧ w = 0) → ‖S l z w‖ ≤ 6*Real.sqrt p + 9

variable {p : ℕ} [Fact p.Prime]

private theorem three (hp : 5 ≤ p) : (3:ZMod p) ≠ 0 := by
  rw [← Nat.cast_ofNat,ne_eq,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

theorem absolute (hp : 5 ≤ p) (l : ℕ) : Absolute p l := by
  intro K _ i
  have h₂ : (2:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h₆ : (6:ZMod p) ≠ 0 := by
    rw [show (6:ZMod p)=2*3 by ring]; exact mul_ne_zero h₂ (three hp)
  have hn : (6:K) ≠ 0 := by
    have e : i (6:ZMod p) ≠ 0 := by
      intro c
      exact h₆ (i.injective (c.trans (map_zero i).symm))
    simpa only [map_ofNat] using e
  split
  · exact Plane.conic_irreducible hn
  · rename_i h
    apply Plane.cubic_irreducible hn
    rw [ne_eq, map_eq_zero_iff i i.injective, ZMod.natCast_eq_zero_iff]
    exact h

theorem counts (smooth : GenusOne) : HasseWeil := by
  intro p _ hp l
  have h : Absolute p l := absolute hp l
  have h₃ := quadraticChar_dichotomy (neg_ne_zero.mpr (three hp))
  have h₁ := quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := ZMod p)))
  suffices e : |((fibre p l).card : ℝ) - ((p:ℝ)+1)| ≤ 4 ∨
      |((fibre p l).card : ℝ) - ((p:ℝ)+1)| ≤ 2*Real.sqrt p+3 by
    rcases e with e|e <;> linarith [Real.sqrt_nonneg (p:ℝ)]
  by_cases hl : p ∣ l
  · left
    have e := zero_count hp hl
    have eq : |((fibre p l).card : ℤ) - (p+1)| ≤ 4 := by rw [abs_le]; omega
    exact_mod_cast eq
  by_cases hd : 243*(l:ZMod p)^2+8 = 0
  · left
    have e := node_count hp hl hd
    have eq : |((fibre p l).card : ℤ) - (p+1)| ≤ 4 := by rw [abs_le]; omega
    exact_mod_cast eq
  exact Or.inr (smooth _ hp l h hl hd)

theorem components (s : GenusOne) (a : Additive) (d : Dusart) (n : ℕ) :
    Rep 8 n :=
  by_curves (counts s) (fun p _ hp l => a p hp l (absolute hp l)) d n

end Pollock.PrimeBox
