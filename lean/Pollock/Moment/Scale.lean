module

public import Pollock.Even.Hypothesis
public import Pollock.Moment.Powers
public import Pollock.Moment.Formula

/-! The interval (x, 1.017 x] with x cubed equal to n/50580. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Sharp Pollock.Even

theorem scale {F : LFamily} (W : Tent.GuinandWeil) (g : SquarefreeGRH F)
    (n : ℕ) (hn : 56*10^29 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 480000000 ≤ p ∧ 48080*p^3 ≤ n ∧ n ≤ 50580*p^3 ∧
      ¬ IsSquare (-(normD n:ZMod p)) := by
  let x := ((n:ℝ)/50580)^((↑(3:ℕ):ℝ)⁻¹)
  have xe : x^3 = (n:ℝ)/50580 :=
    Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have xp : 0 ≤ x := by unfold x; positivity
  have xl : 480000000 ≤ x := by
    apply (pow_le_pow_iff_left₀ (by norm_num) xp (by decide : (3:ℕ) ≠ 0)).mp
    rw [xe]
    have hh : 56*(10:ℝ)^29 ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨t,s⟩ := Tent.exists_size xl
  have hd : 0 < normD n := by unfold normD; omega
  obtain ⟨P,⟨T⟩⟩ := Tent.derive W g.dirichlet (normD n) hd x xl
  have he := Tent.disc_bound xl xe
  have pr : ∃ p : ℕ, p.Prime ∧ x < p ∧ (p:ℝ) ≤ 1.017*x ∧
      ¬ IsSquare (-(normD n:ZMod p)) := by
    by_contra! ht
    linarith only [s.large he P T,Tent.small P hd s he ht]
  obtain ⟨p,hp,h₁,h₂,e⟩ := pr
  have pl : (480000000:ℝ) ≤ p := xl.trans h₁.le
  have lo : (48080:ℝ)*(p:ℝ)^3 ≤ n := by
    have l := pow_le_pow_left₀ (by positivity) h₂ 3
    linarith only [l,xe,Nat.cast_nonneg (α := ℝ) n]
  have hi : (n:ℝ) ≤ 50580*(p:ℝ)^3 := by
    linarith only [pow_le_pow_left₀ xp h₁.le 3,xe]
  refine ⟨p,hp,by exact_mod_cast pl,by exact_mod_cast lo,by exact_mod_cast hi,?_⟩
  exact e

end Pollock.Moment
