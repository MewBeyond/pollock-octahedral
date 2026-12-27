module

public import Pollock.Jensen.Completion

/-! Real logarithms of the gamma factors. A unit gamma shift gives an unbounded difference. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

open Poisson

def archLog (x b : ℝ) := log (Gamma (x+b/2)) - (x+b/2)*log π
def archSlope (x b : ℝ) := (digam (x+b/2) - log π)/2

variable {x b : ℝ}

theorem arch_value (hx : 0 < x) (hb : 0 < b) :
    log ‖Complex.Gammaℝ (2*(x:ℂ)+b)‖ = archLog x b := by
  have he : (2*(x:ℂ)+b)/2 = ↑(x+b/2) := by push_cast;ring
  have ht := Gamma_pos_of_pos (show 0 < x+b/2 by positivity)
  rw [Complex.Gammaℝ_def,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos pi_pos,
    neg_div,he,Complex.Gamma_ofReal,Complex.norm_real,Real.norm_of_nonneg ht.le,
    log_mul (by positivity) ht.ne',log_rpow pi_pos,Complex.neg_re,Complex.ofReal_re,archLog]
  ring

theorem arch_deriv (hx : 0 < x) (hb : 0 < b) :
    HasDerivAt (archLog x) (archSlope x b) b := by
  have t := ((hasDerivAt_id' b).div_const (2:ℝ)).const_add x
  have d := (log_gamma_deriv (show 0 < x+b/2 by positivity)).comp b t
  convert d.sub (t.mul_const (log π)) using 1
  · rfl
  unfold archSlope
  ring

theorem arch_step (hx : 0 < x) (hb : 0 < b) :
    archLog x (b+2) - archLog x b = log (x+b/2) - log π := by
  have hp : 0 < x+b/2 := by positivity
  unfold archLog
  rw [show x+(b+2)/2 = x+b/2+1 by ring,Gamma_add_one hp.ne',
    log_mul hp.ne' (Gamma_pos_of_pos hp).ne']
  ring

theorem arch_rise (hx : 0 < x) :
    Tendsto (fun b => archLog x (b+2) - archLog x b) atTop atTop := by
  have h : Tendsto (fun b : ℝ => x+b/2) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.atTop_div_const (by norm_num))
  apply ((tendsto_log_atTop.comp h).atTop_add (tendsto_const_nhds (x := -log π))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  simp only [arch_step hx hb,Function.comp_apply,sub_eq_add_neg]

theorem log_limit {F : ℂ → ℂ} (h : Tendsto (along F) atTop (𝓝 1)) :
    Tendsto (fun b => logAbs F (b+2) - logAbs F b) atTop (𝓝 0) := by
  have t : Tendsto (logAbs F) atTop (𝓝 0) := by
    simpa using! h.norm.log (by simp)
  simpa using (t.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := 2)))).sub t

theorem slope_at {F : ℂ → ℂ} (hf : DifferentiableAt ℂ F (1/2+(b:ℂ))) (hn : along F b ≠ 0) :
    HasDerivAt (logAbs F) (realSlope F b) b := by
  have t : HasDerivAt (fun x : ℝ => 1/2+(x:ℂ)) 1 b := by
    simpa using ((hasDerivAt_id' (b:ℂ)).const_add (1/2)).comp_ofReal
  have d : HasDerivAt (along F) (deriv F (1/2+(b:ℂ))) b := by
    simpa only [mul_one] using! hf.hasDerivAt.comp b t
  have h := (d.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).div_const 2
  simp only [division,Real.log_pow,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact h

end Pollock.Jensen
