module

public import Pollock.Moment.Ramp

/-! Direct Fourier inversion on the three compact triangles. The
    normalization uses one half of the real cosine integral. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment.Tent
open Real MeasureTheory Set

def half (f : ℝ → ℝ) := ∫ t in (0:ℝ)..h, (1-t/h)*f t
def inverse (F f : ℝ → ℝ) := (∫ t : ℝ, F t * f t) / 2

def law (f : ℝ → ℝ) := ∀ a t, f (t+a) + f (-t+a) = 2*f a*f t

variable {f : ℝ → ℝ}

theorem continuous_weight : Continuous weight := by unfold weight;fun_prop

theorem weight_linear {t : ℝ} (ht : t ∈ uIcc 0 h) : weight t = 1-t/h := by
  rw [uIcc_of_le hpos.le] at ht
  rw [weight,abs_of_nonneg ht.1,max_eq_right (sub_nonneg.mpr ((div_le_one hpos).mpr ht.2))]

theorem weight_out {t : ℝ} (ht : t ∉ Ioc (-h) h) : weight t = 0 := by
  rcases le_or_gt t (-h) with e|e
  · exact left e
  exact right (le_of_not_gt (fun h' => ht ⟨e,h'.le⟩))

theorem translate_ok (hf : Continuous f) (a : ℝ) :
    Integrable (fun t => weight (t-a)*f t) := by
  have hc : Continuous (fun t => weight (t-a)*f t) :=
    (continuous_weight.comp (continuous_id'.sub continuous_const)).mul hf
  apply (hc.integrableOn_Icc (a := a-h) (b := a+h)).integrable_of_forall_notMem_eq_zero
  intro t ht
  have h' : t-a ∉ Ioc (-h) h := by
    intro h'
    exact ht ⟨by linarith [h'.1],by linarith [h'.2]⟩
  rw [weight_out h',zero_mul]

theorem translate (hf : Continuous f) (he : law f) (a : ℝ) :
    (∫ t : ℝ, weight (t-a)*f t) = 2*f a*half f := by
  let g := fun t => weight t * f (t+a)
  have hg : Continuous g := continuous_weight.mul (hf.comp (continuous_id'.add continuous_const))
  have eg : (∫ t : ℝ, weight (t-a)*f t) = (∫ t : ℝ, g t) := by
    rw [← integral_add_right_eq_self (fun t : ℝ => weight (t-a)*f t) a]
    simp only [add_sub_cancel_right,g]
  have en : (∫ t in (0:ℝ)..h, g (-t)) = ∫ t in -h..0, g t := by
    rw [intervalIntegral.integral_comp_neg,neg_zero]
  have ec : Continuous (fun t => g (-t)) := hg.comp continuous_neg
  rw [eg,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-h) h)
      (fun t ht => by simp [g,weight_out ht]),
    ← intervalIntegral.integral_of_le (show -h ≤ h by linarith [hpos]),
    ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ 0)
      (hg.intervalIntegrable 0 _),← en,add_comm,
    ← intervalIntegral.integral_add (hg.intervalIntegrable _ _) (ec.intervalIntegrable _ _),
    half,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have et : weight (-t) = weight t := by simp [weight]
  simp only [g,et,weight_linear ht]
  linear_combination (1-t/h)*he a t

theorem inversion (hf : Continuous f) (he : law f) (h₀ : f 0 = 1)
    (hn : ∀ u, f (-u) = f u) (ε x : ℝ) :
    inverse (transform ε x) f = half f * (1+ε*f (center x)) := by
  have e : (fun t => transform ε x t * f t) =
      (fun t => weight (t-0)*f t + ε/2*(weight (t-center x)*f t + weight (t- -center x)*f t)) := by
    funext t
    rw [transform,sub_zero,sub_neg_eq_add]
    ring
  have i := translate_ok hf 0
  have j := translate_ok hf (center x)
  have k := translate_ok hf (-center x)
  have jk : Integrable (fun t => weight (t-center x)*f t + weight (t- -center x)*f t) := j.add k
  rw [inverse,e,integral_add i (jk.const_mul (ε/2)),integral_const_mul,
    integral_add j k,translate hf he,translate hf he,translate hf he,h₀,hn]
  ring

end Pollock.Moment.Tent
