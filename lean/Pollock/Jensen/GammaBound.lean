module

public import Pollock.Jensen.Entire

/-! A direct integral bound on the gamma factor by one plus a factorial. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

open Poisson DirichletCharacter
namespace Chi

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {z : ℂ} {b : ℝ}

theorem gamma_upper {n : ℕ} (hl : 1 ≤ z.re) (hu : z.re ≤ (n:ℝ)+1) :
    ‖Complex.Gamma z‖ ≤ 1 + (n.factorial:ℝ) := by
  have e : 0 < (n:ℝ)+1 := by positivity
  have a := GammaIntegral_convergent (show 0 < (1:ℝ) by norm_num)
  have d := GammaIntegral_convergent e
  rw [Complex.Gamma_eq_integral (by linarith),← Gamma_one,
    ← Gamma_nat_eq_factorial, Gamma_eq_integral (by norm_num : 0 < (1:ℝ)),Gamma_eq_integral e,
    ← integral_add a d]
  refine norm_integral_le_of_norm_le (Integrable.add a d) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have ht : 0 < x := hx
  rw [norm_mul,Complex.norm_of_nonneg (exp_pos _).le,Complex.norm_cpow_eq_rpow_re_of_pos ht,
    Complex.sub_re,Complex.one_re,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rcases le_total x 1 with h|h
  · exact (rpow_le_rpow_of_exponent_ge ht h (by linarith : 1-1 ≤ z.re-1)).trans
      (le_add_of_nonneg_right (by positivity))
  exact (rpow_le_rpow_of_exponent_le h (by linarith : z.re-1 ≤ (n:ℝ)+1-1)).trans
    (le_add_of_nonneg_left (by positivity))

theorem gamma_real {R : ℝ} (hr : 2 ≤ R) (hl : 2 ≤ z.re) (hu : z.re ≤ 2*R) :
    ‖Complex.Gammaℝ z‖ ≤ 2*(2*R)^(2*R) := by
  let n := ⌈R⌉₊
  have hR : 0 ≤ R := by linarith
  have h : 1 ≤ 2*R := by linarith
  have hn : (n:ℝ) ≤ 2*R := by
    have hn := Nat.ceil_lt_add_one hR
    unfold n
    linarith
  have ht : (n.factorial:ℝ) ≤ (2*R)^(2*R) := calc
    _ ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    _ ≤ (2*R)^n := by gcongr
    _ ≤ (2*R)^(2*R) := by rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le h hn
  have hs := gamma_upper (z := z/2) (n := n) (by norm_num;linarith)
    (by norm_num;unfold n;linarith [Nat.le_ceil R])
  have hw : ‖(π:ℂ)^(-z/2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos pi_pos]
    exact rpow_le_one_of_one_le_of_nonpos (by linarith [pi_gt_three]) (by norm_num;linarith)
  rw [Complex.Gammaℝ_def,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hw).trans ?_
  linarith [one_le_rpow h (by linarith : 0 ≤ 2*R)]

end Chi

end Pollock.Jensen
