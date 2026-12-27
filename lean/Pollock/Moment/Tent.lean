module

public import Pollock.Moment.Gamma
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! A positive test for zeta and the primitive character of the imaginary
    quadratic field. We state the two Guinand–Weil identities in their
    sum, with explicit gamma series and the exact zeta pole. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Sharp Pollock.Even

namespace Tent
def light (t : ℝ) := if t = 0 then h/2 else (1-Real.cos (h*t))/(h*t^2)
def center (x : ℝ) := Real.log x + h
def weight (u : ℝ) := max 0 (1-|u|/h)
def pole : ℝ := 4*(Real.cosh (h/2)-1)/h

/-- On this short interval there is at most one exponent at any given prime. -/
structure Support (d : ℕ) (x : ℝ) where
  S : Finset ℕ
  k : ℕ → ℕ
  χ : ℕ → ℝ
  conductor : ℕ
  conductor_pos : 0 < conductor
  conductor_le : conductor ≤ 4*d
  prime : ∀ p ∈ S, Nat.Prime p
  exp_pos : ∀ p ∈ S, 0 < k p
  interval : ∀ p ∈ S, x < (p:ℝ)^k p ∧ (p:ℝ)^k p ≤ x*Real.exp (2*h)
  quadratic : ∀ p ∈ S, |χ p| ≤ 1
  unit : ∀ p ∈ S, 2 < p → ¬ p ∣ d → χ p^2 = 1
  split : ∀ p ∈ S, 2 < p → ¬ p ∣ d → IsSquare (-(d:ZMod p)) → χ p = 1

variable {d : ℕ} {x : ℝ}
def summand (P : Support d x) (p : ℕ) :=
  L p * (1-P.χ p ^ P.k p) * weight (L (p^P.k p)-center x) / Real.sqrt ((p:ℝ)^P.k p)
def series (P : Support d x) := ∑ p ∈ P.S, summand P p

/-- Plus signs on the zeros of the character, minus signs on the zeros
    of zeta. Each sequence counts zeros with multiplicity. -/
structure Trace (P : Support d x) where
  a : ℝ
  b : ℝ
  ordinate : ℕ → ℝ
  sign : ℕ → ℝ
  signs : ∀ j, |sign j| = 1
  central : HasSum atZero a
  offset : HasSum (away x) b
  equality : HasSum (fun j => light (ordinate j) *
      (1 + sign j * Real.cos (center x * ordinate j)))
    (2*pole*(1-Real.cosh (center x/2)) + L P.conductor/2 -
     Real.eulerMascheroniConstant - Real.log (8*Real.pi) + a + b + series P / 2)

def Weil : Prop :=
  (∀ {D : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D), CriticalLine χ.LFunction) →
    ∀ (d : ℕ), 0 < d → ∀ x : ℝ, 480000000 ≤ x → ∃ P : Support d x, Nonempty (Trace P)

theorem light_pos (t : ℝ) : 0 ≤ light t := by
  have hh := hpos
  unfold light
  split
  · positivity
  · exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)

theorem polar : h/2 ≤ pole := by
  have g := Real.self_le_sinh_iff.mpr (show 0 ≤ h/4 from by linarith [hpos])
  rw [pole,le_div_iff₀ hpos, show h/2 = 2*(h/4) by ring,Real.cosh_two_mul]
  linarith only [pow_le_pow_left₀ (by linarith [hpos] : 0 ≤ h/4) g 2,Real.cosh_sq_sub_sinh_sq (h/4)]

theorem central {x : ℝ} (hx : 0 < x) : Real.sqrt x/2 ≤ Real.cosh (center x/2) := by
  have a : Real.log x/2 ≤ center x/2 := by unfold center; linarith [hpos]
  have t := Real.exp_le_exp.mpr a
  rw [Real.exp_half,Real.exp_log hx] at t
  rw [Real.cosh_eq]
  linarith only [t,Real.exp_pos (-(center x/2))]

theorem lower (P : Support d x) (T : Trace P) (hx : 480000000 ≤ x) :
    h*Real.sqrt x - L (4*d) - 18 ≤ series P := by
  have t : ∀ j, 0 ≤ light (T.ordinate j) * (1 + T.sign j * Real.cos (center x * T.ordinate j)) := by
    intro j
    apply mul_nonneg (light_pos _)
    have e : |T.sign j * Real.cos (center x * T.ordinate j)| ≤ 1 := by
      rw [abs_mul,T.signs,one_mul]
      exact Real.abs_cos_le_one _
    linarith only [(abs_le.mp e).1]
  have z := HasSum.nonneg t T.equality
  have g := central_bound T.central
  have v := off_bound (by linarith : 2 ≤ x) T.offset
  have a := Lmono P.conductor_pos P.conductor_le
  have u := mul_le_mul polar (sub_le_sub_left (show -Real.cosh (center x/2) ≤ -Real.sqrt x/2 by
    linarith only [central (by linarith : 0 < x)]) (-1))
    (show 0 ≤ -1 - -Real.sqrt x/2 by
      have : 2 ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      linarith)
    (by linarith only [hpos,polar])
  have m := Real.log_nonneg (show 1 ≤ 8*Real.pi by linarith [Real.pi_gt_d4])
  unfold h at z v u ⊢
  linarith only [z,g,v,a,u,m,gamma_lower]

end Tent

end Pollock.Moment
