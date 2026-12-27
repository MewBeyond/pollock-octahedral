module

public import Pollock.EulerBounds
public import Pollock.Quadratic.Discriminant

/-! Euler identities at 6/5 for a quadratic character, obtained from
    the von Mangoldt expansions of the Dirichlet L-series. -/
@[expose] public section
noncomputable section
namespace Pollock.Edge
open ArithmeticFunction

def slope (F : ℂ → ℂ) (x : ℝ) := (deriv F x / F x).re

/-- The two absolutely convergent identities needed on the right. -/
structure Expansions (F : ℂ → ℂ) (c : ℕ → ℝ) : Prop where
  logarithm : HasSum (fun n => -c n*price n) (-Real.log ‖F b‖)
  derivative : HasSum (fun n => -c n*rate n) (slope F b)

def Expansions.euler {F : ℂ → ℂ} {c : ℕ → ℝ} (e : Expansions F c)
    (h : ∀ n, -1 ≤ c n) : Euler F (slope F b) ∅ :=
  ⟨c,h,by simp,e.logarithm,e.derivative⟩

namespace Dirichlet
variable {D : ℕ} (χ : DirichletCharacter ℂ D)

def coeff (n : ℕ) := (χ n).re

theorem real_coeff (h : χ.IsQuadratic) (n : ℕ) :
    (coeff χ n : ℂ) = χ n ∧ |coeff χ n| ≤ 1 := by
  rcases h (n:ZMod D) with e|e|e <;> simp [coeff,e]

theorem weight (h : χ.IsQuadratic) (f : ℕ → ℝ) (hn : ∀ n, 0 ≤ f n)
    (hs : Summable f) : Summable (fun n => coeff χ n * f n) := by
  refine Summable.of_norm_bounded hs ?_
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn n)]
  exact mul_le_of_le_one_left (hn n) (real_coeff χ h n).2

theorem omitted (hd : 2 ∣ D) (n : ℕ) (hn : n ∈ deleted) : coeff χ n = 0 := by
  have h : 2 ∣ n := by fin_cases hn <;> decide
  have u : ¬ IsUnit (n : ZMod D) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,h,hd⟩
  rw [coeff,χ.map_nonunit u,Complex.zero_re]

theorem bgt : 1 < (b:ℂ).re := by norm_num [b]

variable [NeZero D]

theorem logarithm (h : χ.IsQuadratic) :
    Real.log ‖χ.LFunction b‖ = ∑' n, coeff χ n * price n := by
  let f := fun n : ℕ => coeff χ n * vonMangoldt n / L n
  have hf : (fun n : ℕ => (f n:ℂ)) =
      fun n : ℕ => χ n * (vonMangoldt n:ℂ) / (Real.log n:ℂ) := by
    funext n
    unfold f
    rw [Complex.ofReal_div,Complex.ofReal_mul,(real_coeff χ h n).1]
    rfl
  rw [χ.LFunction_eq_LSeries bgt,← χ.LSeries_eq_exp_LSeries bgt,← hf,
    as_series f (by simp [f]),Complex.norm_exp,Complex.ofReal_re,Real.log_exp]
  refine tsum_congr fun n => ?_
  unfold f price
  ring

theorem derivative (h : χ.IsQuadratic) :
    -slope χ.LFunction b = ∑' n, coeff χ n * rate n := by
  let f := fun n : ℕ => coeff χ n * vonMangoldt n
  have hf : (fun n : ℕ => (f n:ℂ)) =
      (fun n : ℕ => χ n) * fun n : ℕ => (vonMangoldt n:ℂ) := by
    funext n
    simp only [f,Complex.ofReal_mul,(real_coeff χ h n).1,Pi.mul_apply]
  have e := χ.LSeries_twist_vonMangoldt_eq bgt
  rw [← hf,as_series f (by simp [f]),neg_div,← χ.deriv_LFunction_eq_deriv_LSeries bgt,
      ← χ.LFunction_eq_LSeries bgt] at e
  unfold slope
  rw [← Complex.neg_re,← e,Complex.ofReal_re]
  refine tsum_congr fun n => ?_
  unfold f rate
  ring

theorem expansions (h : χ.IsQuadratic) : Expansions χ.LFunction (coeff χ) where
  logarithm := by
    rw [logarithm χ h]
    exact ((weight χ h price price_nonneg price_sum.summable).hasSum.neg).congr_fun
      (fun _ => neg_mul ..)
  derivative := by
    have t := (weight χ h rate rate_nonneg rate_sum.summable).hasSum.neg
    rw [← derivative χ h,neg_neg] at t
    exact t.congr_fun (fun _ => neg_mul ..)

def euler (h : χ.IsQuadratic) (hd : 2 ∣ D) :
    Euler χ.LFunction (slope χ.LFunction b) deleted :=
  ⟨coeff χ,fun n => (abs_le.mp (real_coeff χ h n).2).1,
    omitted χ hd,(expansions χ h).logarithm,(expansions χ h).derivative⟩

end Dirichlet
end Pollock.Edge
