module

public import Pollock.Explicit.Powers

/-! The prime terms for a Dirichlet character follow directly from the analytic L-series in mathlib. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open ArithmeticFunction

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The Euler identity holds for all characters in the half-plane of
    absolute convergence. Taking the real part does not require a parity
    or a critical-line hypothesis. -/
theorem dirichlet : Derivative χ.LFunction (fun n => (χ n).re) := by
  intro b hb
  let s : ℂ := 1/2+(b:ℂ)
  have hs : 1 < s.re := by norm_num [s];linarith
  let v := (fun n : ℕ => χ n) * fun n : ℕ => (vonMangoldt n:ℂ)
  have h : HasSum (LSeries.term v s) (LSeries v s) :=
    Summable.hasSum (χ.LSeriesSummable_twist_vonMangoldt hs)
  have e : LSeries v s = -deriv χ.LFunction s / χ.LFunction s := by
    rw [χ.LFunction_eq_LSeries hs,χ.deriv_LFunction_eq_deriv_LSeries hs]
    exact χ.LSeries_twist_vonMangoldt_eq hs
  rw [e,neg_div] at h
  have u := Complex.hasSum_re h
  rw [Complex.neg_re] at u
  apply u.congr_fun
  intro n
  by_cases hn : n = 0
  · simp [hn,mangoldt]
  have hq : (n:ℂ)^s = (((n:ℝ)^(1/2+b):ℝ):ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]
    simp [s]
  rw [LSeries.term_of_ne_zero hn,hq,Complex.div_ofReal_re,mangoldt]
  simp [v,Complex.mul_re]

end Pollock.Explicit
