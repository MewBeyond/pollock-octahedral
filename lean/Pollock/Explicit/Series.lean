module

public import Pollock.Explicit.Unique

/-! Exponential bounds, continuity and termwise Laplace transformation of a series. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson Poisson.Side

variable {a b L : ℝ} {ι : Type*} {F : ι → ℝ → ℝ} {m : ι → ℝ}

def total (f : ι → ℝ → ℝ) (x : ℝ) := ∑' i, f i x

/-- One common exponential majorant with summable coefficients. -/
structure Envelope (a : ℝ) (F : ι → ℝ → ℝ) (m : ι → ℝ) : Prop where
  sum : Summable m
  cont : ∀ i, ContinuousOn (F i) (Ici 0)
  bound : ∀ i L, 0 ≤ L → |F i L| ≤ m i * exp (a*L)

theorem weight_le {f : ℝ → ℝ} {c : ℝ} (h : |f L| ≤ c * exp (a*L)) :
    ‖weight b f L‖ ≤ c * radius (b-a) L := by
  rw [Real.norm_eq_abs,weight,abs_mul,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← exp_add,radius]
  ring_nf

theorem integrable_weight {f : ℝ → ℝ} {c : ℝ}
    (hc : ContinuousOn f (Ici 0)) (h : ∀ L, 0 ≤ L → |f L| ≤ c * exp (a*L))
    (hb : a < b) : IntegrableOn (weight b f) (Ioi 0) := by
  have hw : ContinuousOn (weight b f) (Ici 0) := by unfold weight;fun_prop
  refine Integrable.mono' ((radius_integral (sub_pos.mpr hb) 0).ok.const_mul c)
    ((hw.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact weight_le (h x (le_of_lt hx))

namespace Envelope
variable (H : Envelope a F m)
include H

theorem summable (hL : 0 ≤ L) : Summable (fun i => F i L) :=
  .of_norm_bounded (H.sum.mul_right (exp (a*L))) fun i =>
    by rw [Real.norm_eq_abs];exact H.bound i L hL

theorem estimate (hL : 0 ≤ L) : |total F L| ≤ (∑' i, m i) * exp (a*L) := by
  have t := (H.summable hL).norm
  rw [← Real.norm_eq_abs,← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm t).trans (t.tsum_le_tsum
    (fun i => by rw [Real.norm_eq_abs];exact H.bound i L hL) (H.sum.mul_right _))

theorem continuous : ContinuousOn (total F) (Ici 0) := by
  have h : ContinuousOn (total (fun i => weight a (F i))) (Ici 0) := by
    unfold total
    refine continuousOn_tsum (fun i => ?_) H.sum (fun i L hL => ?_)
    · have := H.cont i
      unfold weight
      fun_prop
    simpa [radius] using weight_le (b := a) (H.bound i L hL)
  apply (h.div (g := fun L => exp (-(a*L))) (by fun_prop)
    (fun _ _ => (exp_pos _).ne')).congr
  intro x _
  simp only [Pi.div_apply,total,weight,tsum_mul_left]
  field_simp

theorem transform [Countable ι] {v : ι → ℝ} {V : ℝ}
    (hb : a < b) (he : ∀ i, Eval 0 (weight b (F i)) (v i)) (hs : HasSum v V) :
    Eval 0 (weight b (total F)) V := by
  have hr := radius_integral (sub_pos.mpr hb) 0
  have hi : Summable (fun i => ∫ L in Ioi (0:ℝ), ‖weight b (F i) L‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun i => ?_) (H.sum.mul_right (radius (b-a) 0/(b-a)))
    rw [← hr.value,← integral_const_mul]
    exact setIntegral_mono_on (he i).ok.norm (hr.ok.const_mul _) measurableSet_Ioi
      fun L hL => weight_le (H.bound i L (le_of_lt hL))
  have t := hasSum_integral_of_summable_integral_norm
    (F := fun i => weight b (F i)) (fun i => (he i).ok) hi
  refine ⟨integrable_weight H.continuous (fun _ h => H.estimate h) hb,?_⟩
  have e := t.unique (hs.congr_fun fun i => (he i).value)
  simpa only [weight,tsum_mul_left,total] using e

end Envelope

end Pollock.Explicit
