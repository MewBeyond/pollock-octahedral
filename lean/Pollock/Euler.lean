module

public import Pollock.Zeta
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-! Comparison series for the logarithm and logarithmic derivative at 6/5.
    The identities use von Mangoldt's convolution over natural numbers. -/
@[expose] public section
noncomputable section
namespace Pollock.Edge

open ArithmeticFunction

def b : ℝ := 6/5
def price (n : ℕ) : ℝ := vonMangoldt n*w n / L n
def rate (n : ℕ) : ℝ := vonMangoldt n*w n

theorem price_nonneg (n : ℕ) : 0 ≤ price n :=
  div_nonneg (mul_nonneg vonMangoldt_nonneg (w_nonneg _ (Nat.cast_nonneg _)))
    (Real.log_natCast_nonneg _)

theorem rate_nonneg (n : ℕ) : 0 ≤ rate n :=
  mul_nonneg vonMangoldt_nonneg (w_nonneg _ (Nat.cast_nonneg _))

theorem price_majorant (n : ℕ) : price n ≤ w n := by
  unfold price L
  rcases eq_or_lt_of_le (Real.log_natCast_nonneg n) with h|h
  · rw [← h,div_zero]
    exact w_nonneg _ (Nat.cast_nonneg _)
  · rw [div_le_iff₀ h,mul_comm (w n)]
    exact mul_le_mul_of_nonneg_right vonMangoldt_le_log (w_nonneg _ (Nat.cast_nonneg _))

theorem rate_majorant (n : ℕ) : rate n ≤ dw n :=
  mul_le_mul_of_nonneg_right vonMangoldt_le_log (w_nonneg _ (Nat.cast_nonneg _))

theorem zeta_eq : riemannZeta (b:ℂ) = (Z:ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num [b])]
  unfold Z series
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  unfold w b
  rw [Real.rpow_neg (by positivity),Complex.ofReal_inv,Complex.ofReal_cpow (by positivity)]
  push_cast
  rw [one_div]

theorem price_sum : HasSum price (Real.log Z) := by
  have hs := Summable.of_nonneg_of_le price_nonneg price_majorant w_summable
  have e := log_riemannZeta_eq (show 1 < b by unfold b; norm_num)
  rw [zeta_eq,Complex.ofReal_re] at e
  convert hs.hasSum using 1
  rw [e]
  refine tsum_congr fun n => ?_
  unfold price w L b
  rw [Real.rpow_neg (Nat.cast_nonneg n)]
  ring

theorem as_series (f : ℕ → ℝ) (hf : f 0 = 0) :
    LSeries (fun n => (f n:ℂ)) (b:ℂ) = ((∑' n, f n*w n:ℝ):ℂ) := by
  rw [LSeries_def₀ (by simp [hf]),Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  unfold w b
  rw [Real.rpow_neg (by positivity),Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_cpow (by positivity),Complex.ofReal_natCast,div_eq_mul_inv]

theorem log_series :
    LSeries (fun n : ℕ => Complex.log n) (b:ℂ) = (Z':ℂ) := by
  have e : (fun n : ℕ => (L n:ℂ)) = (fun n : ℕ => Complex.log n) := by
    funext n
    exact Complex.natCast_log
  rw [← e,as_series L (by simp [L])]
  change ((∑' n : ℕ, dw n:ℝ):ℂ) = _
  rw [dw_sum_bound.1.tsum_eq_zero_add]
  have hd : dw (0:ℕ) = 0 := by simp [dw]
  rw [hd,zero_add]
  rfl

theorem rate_sum : HasSum rate (Z'/Z) := by
  have hs := Summable.of_nonneg_of_le rate_nonneg rate_majorant dw_sum_bound.1
  have hb : 1 < (b:ℂ).re := by norm_num [b]
  have e := LSeries_convolution' (LSeriesSummable_vonMangoldt hb) (LSeriesSummable_one_iff.mpr hb)
  rw [convolution_vonMangoldt_const_one,log_series,LSeries_one_eq_riemannZeta hb,
    zeta_eq,as_series (fun n : ℕ => vonMangoldt n) (by simp)] at e
  have hz : Z ≠ 0 := by linarith [Z_bounds.1]
  convert hs.hasSum using 1
  rw [div_eq_iff hz]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul]
  exact e

end Pollock.Edge
