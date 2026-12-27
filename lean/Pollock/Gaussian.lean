module

public import Pollock.Waibel
public import Pollock.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Integrating the individual cusp bounds before summing over cosets. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel

open Real MeasureTheory Set

def speed : ℝ := 4*π/29640

theorem speed_pos : 0 < speed := by unfold speed; positivity

def integrand (x : ℝ) := x ^ ((1:ℝ)/2-1) * exp (-(speed*x))

theorem integrable : IntegrableOn integrand (Ioi 0) := by
  unfold integrand
  simpa only [rpow_one,neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1:ℝ)/2-1) (p := 1)
      (by norm_num) (by norm_num) speed_pos

theorem integrate : (∫ x in Ioi (0:ℝ), integrand x) < 87 := by
  unfold integrand
  rw [integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) speed_pos,
    Gamma_one_half_eq, ← sqrt_eq_rpow,
    ← Real.sqrt_mul (by have := speed_pos; positivity)]
  apply (Real.sqrt_lt' (by norm_num)).mpr
  unfold speed
  field_simp
  norm_num

theorem decay : exp (-(2*π/(43/50))) ≤ 1/1400 := by
  have h := highLog (x := 1400) (y := 1) (k := 73) (n := 10)
    (by decide) (by decide) (by decide +kernel)
  norm_num [L] at h
  rw [exp_neg, one_div]
  apply inv_anti₀ (by norm_num : (0:ℝ) < 1400)
  exact (Real.log_le_iff_le_exp (by norm_num)).mp (by linarith [Real.pi_gt_d4])

theorem ball {k : ℕ} (hk : k ≠ 0) : (1+2*√(k:ℝ))^3 ≤ 27*(k:ℝ)^2 := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have e : (1:ℝ) ≤ √(k:ℝ) := by simpa using Real.sqrt_le_sqrt h
  calc
    _ ≤ (3*√(k:ℝ))^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ ≤ 27*(√(k:ℝ))^4 := by rw [mul_pow]; gcongr <;> norm_num
    _ = _ := by rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (by positivity)]

/-- A uniform majorant for the numbers of nonzero lattice points
    of each squared length in any primal lattice in the genus. -/
structure Shells where
  r : ℕ → ℕ
  origin : r 0 = 0
  packing : ∀ k : ℕ, 0 < k → (r k:ℝ) ≤ (1+2*√(k:ℝ))^3

def primal (s : Shells) := 1 + ∑' k : ℕ, (s.r k:ℝ)*exp (-(2*π*k/(43/50)))

theorem primal_nonneg (s : Shells) : 0 ≤ primal s := by
  unfold primal
  positivity

theorem primal_bound (s : Shells) : primal s < 51/50 := by
  have h := (hasSum_sq_mul_geometric_of_norm_lt_one (r := (1:ℝ)/1400)
    (by rw [Real.norm_eq_abs,abs_of_pos (by norm_num)]; norm_num)).mul_left 27
  have e (k : ℕ) : (s.r k:ℝ)*exp (-(2*π*k/(43/50))) ≤ 27*((k:ℝ)^2*(1/1400:ℝ)^k) := by
    by_cases hk : k = 0
    · simp [hk,s.origin]
    rw [show -(2*π*k/(43/50)) = (k:ℝ)*(-(2*π/(43/50))) by ring,Real.exp_natCast_mul,
      ← mul_assoc]
    exact mul_le_mul ((s.packing k (Nat.pos_of_ne_zero hk)).trans (ball hk))
      (pow_le_pow_left₀ (exp_pos _).le decay _) (by positivity) (by positivity)
  have a := (Summable.of_nonneg_of_le (fun k => by positivity) e h.summable).tsum_le_tsum
    e h.summable
  rw [h.tsum_eq] at a
  unfold primal
  linarith

def K : ℝ := 4*(50/43)^3*(51/50)^2

end Pollock.Waibel
