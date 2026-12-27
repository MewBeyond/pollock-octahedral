module

public import Pollock.Jensen.Strip
public import Pollock.Jensen.GammaBound

/-! An elementary estimate in the half-plane of absolute convergence. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

open Poisson DirichletCharacter
namespace Chi

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ} {b : ℝ}

def upper (χ : DirichletCharacter ℂ q) :=
  ∑' n, ‖LSeries.term (fun k : ℕ => χ k) 2 n‖

omit [NeZero q] in
theorem upper_nonneg (χ : DirichletCharacter ℂ q) : 0 ≤ upper χ :=
  tsum_nonneg fun _ => norm_nonneg _

theorem L_bound (χ : DirichletCharacter ℂ q) (hz : 2 ≤ z.re) :
    ‖χ.LFunction z‖ ≤ upper χ := by
  have e (s : ℂ) (hs : 1 < s.re) : Summable (LSeries.term (fun k : ℕ => χ k) s) :=
    (LSeriesSummable_iff (NeZero.ne q) χ).mpr hs
  rw [LFunction_eq_LSeries χ (by linarith),LSeries]
  exact (norm_tsum_le_tsum_norm (e z (by linarith)).norm).trans
    ((e z (by linarith)).norm.tsum_le_tsum
      (LSeries.norm_term_le_of_re_le_re _ (s := 2) (s' := z) (by simpa))
      (e 2 (by norm_num)).norm)

omit [NeZero q] in
theorem gamma_factor (χ : DirichletCharacter ℂ q) (hz : 2 ≤ z.re) :
    ‖gammaFactor χ (1/2+z)‖ ≤ 2*(2*‖z‖)^(2*‖z‖) := by
  have t := Complex.re_le_norm z
  rcases χ.even_or_odd with h|h
  · rw [h.gammaFactor_def]
    exact gamma_real (hz.trans t) (by norm_num;linarith) (by norm_num;linarith)
  rw [h.gammaFactor_def]
  exact gamma_real (hz.trans t) (by norm_num;linarith) (by norm_num;linarith)

theorem polar_bound (q : ℕ) (hz : 2 ≤ z.re) :
    ‖polar q (1/2+z)‖ ≤ (2*‖z‖)^2 := by
  have h := hz.trans (Complex.re_le_norm z)
  unfold polar
  split_ifs
  · rw [norm_mul,sq]
    exact mul_le_mul ((shifted z).1.trans (by linarith)) ((shifted z).2.trans (by linarith))
      (norm_nonneg _) (by positivity)
  rw [norm_one]
  exact one_le_pow₀ (by linarith)

theorem power_bound (q : ℕ) [NeZero q] (z : ℂ) :
    ‖(q:ℂ)^(z/2)‖ ≤ (q:ℝ)^‖z‖ := by
  have hn : 1 ≤ (q:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  apply rpow_le_rpow_of_exponent_le hn
  norm_num
  linarith [Complex.re_le_norm z,norm_nonneg z]

def scale (q : ℕ) (R : ℝ) := (2*R)^2 * (q:ℝ)^R * (2*R)^(2*R)

theorem outer (χ : DirichletCharacter ℂ q) (hz : 2 ≤ z.re) :
    ‖whole χ z‖ ≤ scale q ‖z‖ * (2*upper χ) := by
  have h : 1/2+z ≠ 1 := by intro e;apply_fun Complex.re at e;norm_num at e;linarith
  rw [clean (by linarith) (fun _ => h),right (by norm_num;linarith),norm_mul,norm_mul,norm_mul]
  have e := mul_le_mul (polar_bound q hz) (power_bound q z) (norm_nonneg _) (by positivity)
  have t := mul_le_mul (gamma_factor χ hz) (L_bound χ (z := 1/2+z) (by norm_num;linarith))
    (norm_nonneg _) (by positivity)
  refine (mul_le_mul e t (by positivity) (by positivity)).trans_eq ?_
  unfold scale
  ring

end Chi

end Pollock.Jensen
