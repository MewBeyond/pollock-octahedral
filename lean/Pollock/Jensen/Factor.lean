module

public import Pollock.Jensen.Divisor

/-! The canonical factor on the imaginary axis. Its difference is nonnegative inside the circle. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

def factor (R b t : ℝ) := (log (R^4+b^2*t^2) - log (R^2) - log (b^2+t^2))/2
def increment (b c t : ℝ) := (log (b^2+t^2)-log (c^2+t^2))/2

variable {R b c t : ℝ} {y : ℂ}

theorem canon (hy : y.re = 0) (hR : 0 < R) (hb : b ≠ 0) :
    log ‖Complex.canonicalFactor R y b‖ = factor R b y.im := by
  have e : ‖Complex.canonicalFactor R y b‖^2 =
      (R^4+b^2*y.im^2) / (R^2*(b^2+y.im^2)) := by
    rw [Complex.canonicalFactor_apply,norm_div,div_pow,norm_mul,mul_pow,Complex.sq_norm,
      Complex.sq_norm,Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,sq,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,hy]
    ring_nf
  have he := congrArg log e
  rw [log_pow,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at he
  norm_num at he
  rw [factor,log_pow R]
  push_cast
  linarith

theorem factor_neg (R b t : ℝ) : factor R (-b) t = factor R b t := by simp [factor]

theorem inc_nonneg (hc : 0 < c) (h : c ≤ b) (t : ℝ) : 0 ≤ increment b c t :=
  div_nonneg (sub_nonneg.mpr (log_le_log (by positivity) (by gcongr))) (by norm_num)

theorem factor_le (hR : 0 < R) (hc : 0 < c) (h : c ≤ b) (t : ℝ) :
    factor R c t - factor R b t ≤ increment b c t := by
  have e : log (R^4+c^2*t^2) ≤ log (R^4+b^2*t^2) := log_le_log (by positivity) (by gcongr)
  unfold factor increment
  linarith

theorem factor_pos (hc : 0 < c) (h : c ≤ b) (ht : |t| < R) :
    0 ≤ factor R c t - factor R b t := by
  have hb := hc.trans_le h
  have hr := (abs_nonneg _).trans_lt ht
  have k := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hc.le h 2))
    (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) ht.le 4))
  rw [show |t|^4 = t^4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs,sq];ring] at k
  have e : log ((R^4+b^2*t^2)/(R^4+c^2*t^2)) ≤ log ((b^2+t^2)/(c^2+t^2)) := by
    refine log_le_log (by positivity) ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
    linarith only [k]
  rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)] at e
  unfold factor
  linarith

theorem factor_limit (b c t : ℝ) :
    Tendsto (fun R => factor R c t - factor R b t) atTop (𝓝 (increment b c t)) := by
  have h (x : ℝ) : Tendsto (fun R : ℝ => log (1+x^2*t^2/R^4)) atTop (𝓝 0) := by
    have v : Tendsto (fun R : ℝ => x^2*t^2/R^4) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
    simpa using (v.const_add 1).log (by norm_num)
  have hu := (((h c).sub (h b)).div_const 2).add_const (increment b c t)
  simp only [sub_zero,zero_div,zero_add] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have e (x : ℝ) : log (1+x^2*t^2/R^4) = log (R^4+x^2*t^2)-log (R^4) := by
    rw [← log_div (by positivity) (by positivity),add_div,div_self (by positivity)]
  rw [e,e]
  unfold factor increment
  ring

end Pollock.Jensen
