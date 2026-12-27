module

public import Pollock.Poisson.Integral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Pollock.Family

/-! On the ray to the right of the critical line, use the real
    derivative of the log norm. Integrate first on a finite segment
    and only then take the limit. -/
@[expose] public section
noncomputable section
namespace Pollock.Poisson
open Real MeasureTheory Set Filter Topology Side

def along (F : ℂ → ℂ) (a : ℝ) := F (1/2+(a:ℂ))
def logAbs (F : ℂ → ℂ) (a : ℝ) := Real.log ‖along F a‖
def realSlope (F : ℂ → ℂ) (a : ℝ) := (deriv F (1/2+(a:ℂ)) / along F a).re

theorem division (z w : ℂ) :
    (2*inner ℝ z w / ‖z‖^2)/2 = (w/z).re := by
  have h := norm_add_sq_real z w
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im] at h
  have e : inner ℝ z w = w.re*z.re+w.im*z.im := by linarith
  rw [Complex.div_re,Complex.sq_norm,e]
  ring

variable {F : ℂ → ℂ} {a : ℝ} {s : Side}

theorem logarithmic (hf : Differentiable ℂ F) (hn : along F a ≠ 0) :
    HasDerivAt (logAbs F) (realSlope F a) a := by
  have t : HasDerivAt (fun x : ℝ => 1/2+(x:ℂ)) 1 a := by
    simpa using ((hasDerivAt_id' (a:ℂ)).const_add (1/2)).comp_ofReal
  have d : HasDerivAt (along F) (deriv F (1/2+(a:ℂ))) a := by
    simpa only [mul_one] using! (hf _).hasDerivAt.comp a t
  have h := (d.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).div_const 2
  simp only [division,Real.log_pow,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact h

theorem regular_slope (hf : Differentiable ℂ F) (hn : along F a ≠ 0) :
    ContinuousAt (realSlope F) a := by
  have c : ContinuousAt (fun x : ℝ => 1/2+(x:ℂ)) a := by fun_prop
  exact Complex.continuous_re.continuousAt.comp
    ((hf.deriv.continuous.continuousAt.comp c).div (hf.continuous.continuousAt.comp c) hn)

theorem to_right (g : CriticalLine F) (h : ∀ t : ℝ, 1 ≤ t → F t ≠ 0) (ha : 0 < a) :
    along F a ≠ 0 := by
  by_cases hw : 1 ≤ 1/2+a
  · simpa [along] using h (1/2+a) hw
  intro he
  have v := g _ (by norm_num; linarith) (by norm_num;linarith) he
  norm_num at v
  linarith

theorem ray (g : CriticalLine F) (h : ∀ t : ℝ, 1 ≤ t → F t ≠ 0)
    (h₀ : along F s.start ≠ 0) (a : ℝ) (ha : s.start ≤ a) : along F a ≠ 0 := by
  rcases ha.eq_or_lt with h'|h'
  · rwa [← h']
  exact to_right g h ((start_nonneg _).trans_lt h')

theorem integrate_ray (s : Side) (hf : Differentiable ℂ F)
    (h : ∀ a, s.start ≤ a → along F a ≠ 0)
    (hl : Tendsto (along F) atTop (𝓝 1)) {u : ℝ → ℝ} {v : ℝ}
    (ev : Eval s.start u v) (bound : ∀ a, s.start < a → -s.sign*realSlope F a ≤ u a) :
    s.sign*logAbs F s.start ≤ v := by
  have lt : Tendsto (logAbs F) atTop (𝓝 0) := by
    simpa using! hl.norm.log (by simp)
  have left : Tendsto (fun t => -s.sign * logAbs F t - -s.sign * logAbs F s.start)
      atTop (𝓝 (s.sign*logAbs F s.start)) := by
    simpa using (lt.const_mul (-s.sign)).sub_const (-s.sign * logAbs F s.start)
  have right := intervalIntegral_tendsto_integral_Ioi s.start ev.ok tendsto_id
  rw [ev.value] at right
  apply le_of_tendsto_of_tendsto left right
  filter_upwards [eventually_ge_atTop s.start] with t ht
  have e : ∀ a ∈ uIcc s.start t, along F a ≠ 0 :=
    fun a ha => h a (by rw [uIcc_of_le ht] at ha;exact ha.1)
  have i : IntervalIntegrable (fun a => -s.sign*realSlope F a) volume s.start t :=
    ContinuousOn.intervalIntegrable (fun a ha =>
      (continuousAt_const.mul (regular_slope hf (e a ha))).continuousWithinAt)
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a ha =>
    (logarithmic hf (e a ha)).const_mul (-s.sign)) i
  change -s.sign*logAbs F t - -s.sign*logAbs F s.start ≤ ∫ x in s.start..t, u x
  rw [← d,intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  exact setIntegral_mono_on i.1 (ev.ok.mono_set Ioc_subset_Ioi_self)
    measurableSet_Ioc (fun a ha => bound a ha.1)

end Pollock.Poisson
