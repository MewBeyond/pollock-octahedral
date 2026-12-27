module

public import Pollock.Poisson.Integral
public import Pollock.Sharp.Series

/-! The bounded solution of the beta recurrence is the normalized
    exponential integral. Differentiate the factor with exponent j+1
    to obtain the ratio of two successive normalization constants. -/
@[expose] public section
noncomputable section
namespace Pollock.Poisson
open Real MeasureTheory Set Filter Topology Side Sharp

def beta (l z : ℝ) (j : ℕ) (a : ℝ) := radius (z*l) a * (1-radius l a)^j
def part (l z : ℝ) (j : ℕ) (a : ℝ) := beta l z j a/(1+radius l a)
def betaInt (l z : ℝ) (j : ℕ) := ∫ a in Ioi 0, beta l z j a
def partInt (l z : ℝ) (j : ℕ) := ∫ a in Ioi 0, part l z j a
def quotient (l z : ℝ) (j : ℕ) := partInt l z j / betaInt l z j

variable {l z : ℝ}

theorem dominated {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ a, 0 < a → 0 ≤ f a ∧ f a ≤ g a) :
    IntegrableOn f (Ioi 0) :=
  Integrable.mono_nonneg hg hf.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun a ha => (h a ha).1)
    ((ae_restrict_mem measurableSet_Ioi).mono fun a ha => (h a ha).2)

theorem beta_bounds (hl : 0 < l) (z : ℝ) (j : ℕ) {a : ℝ} (ha : 0 < a) :
    0 ≤ beta l z j a ∧ beta l z j a ≤ radius (z*l) a := by
  obtain ⟨h,g⟩ := radius_bounds hl ha
  have hx : 0 ≤ 1-radius l a := by linarith
  have h₀ : 0 < radius (z*l) a := exp_pos _
  exact ⟨mul_nonneg h₀.le (pow_nonneg hx j),mul_le_of_le_one_right h₀.le
    (pow_le_one₀ hx (by linarith))⟩

theorem part_bounds (hl : 0 < l) (z : ℝ) (j : ℕ) {a : ℝ} (ha : 0 < a) :
    0 ≤ part l z j a ∧ part l z j a ≤ beta l z j a := by
  have h := (beta_bounds hl z j ha).1
  have e : 0 < radius l a := exp_pos _
  unfold part
  exact ⟨by positivity,div_le_self h (by linarith)⟩

theorem beta_eval (hl : 0 < l) (hz : 0 < z) (j : ℕ) :
    Eval 0 (beta l z j) (betaInt l z j) := by
  refine ⟨dominated ?_ (radius_integral (mul_pos hz hl) 0).ok
    (fun _ h => beta_bounds hl z j h),rfl⟩
  unfold beta radius
  fun_prop

theorem part_eval (hl : 0 < l) (hz : 0 < z) (j : ℕ) :
    Eval 0 (part l z j) (partInt l z j) := by
  refine ⟨dominated ?_ (beta_eval hl hz j).ok (fun _ h => part_bounds hl z j h),rfl⟩
  unfold part beta radius
  fun_prop (disch := intro x; positivity)

theorem beta_base (hl : 0 < l) (hz : 0 < z) : betaInt l z 0 = 1/(z*l) := by
  have h := (radius_integral (mul_pos hz hl) 0).value
  simpa [betaInt,beta,radius] using h

theorem beta_deriv (l z a : ℝ) (j : ℕ) :
    HasDerivAt (beta l z (j+1))
      (((j:ℝ)+1)*l*beta l z j a - (z+(j:ℝ)+1)*l*beta l z (j+1) a) a := by
  convert (radius_deriv (z*l) a).mul (((radius_deriv l a).const_sub 1).pow (j+1)) using 1
  · funext a; rfl
  simp only [beta,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,
    Nat.cast_one,pow_succ]
  ring

theorem beta_ratio (hl : 0 < l) (hz : 0 < z) (j : ℕ) :
    betaInt l z (j+1) = Series.ratio z j * betaInt l z j := by
  have h := ((beta_eval hl hz j).scale (((j:ℝ)+1)*l)).sub
    ((beta_eval hl hz (j+1)).scale ((z+(j:ℝ)+1)*l))
  have ht : Tendsto (beta l z (j+1)) atTop (𝓝 0) := by
    simpa using! (radius_zero (mul_pos hz hl)).mul
      (((tendsto_const_nhds (x := (1:ℝ))).sub (radius_zero hl)).pow (j+1))
  have e := integral_Ioi_of_hasDerivAt_of_tendsto' (fun a _ => beta_deriv l z a j) h.ok ht
  rw [h.value,show beta l z (j+1) 0 = 0 by simp [beta,radius]] at e
  unfold Series.ratio
  push_cast
  field_simp
  apply mul_left_cancel₀ hl.ne'
  linarith only [e]

theorem beta_pos (hl : 0 < l) (hz : 0 < z) (j : ℕ) : 0 < betaInt l z j := by
  induction j with
  | zero => rw [beta_base hl hz]; positivity
  | succ j ih =>
    rw [beta_ratio hl hz j]
    unfold Series.ratio
    positivity

theorem quotient_bounds (hl : 0 < l) (hz : 0 < z) (j : ℕ) :
    0 ≤ quotient l z j ∧ quotient l z j ≤ 1 := by
  have hp := beta_pos hl hz j
  have h := part_eval hl hz j
  exact ⟨div_nonneg ((Eval.zero 0).mono h (fun _ ha => (part_bounds hl z j ha).1)) hp.le,
    (div_le_one hp).mpr (h.mono (beta_eval hl hz j) (fun _ ha => (part_bounds hl z j ha).2))⟩

theorem quotient_step (hl : 0 < l) (hz : 0 < z) (j : ℕ) :
    quotient l z j = (1+Series.ratio z j*quotient l z (j+1))/2 := by
  have e : 2*partInt l z j = betaInt l z j + partInt l z (j+1) := by
    have a := (part_eval hl hz j).scale 2
    have b := (beta_eval hl hz j).add (part_eval hl hz (j+1))
    rw [← a.value,← b.value]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    have h : 0 < radius l x := exp_pos _
    dsimp only [part,beta,pow_succ]
    field_simp
    ring
  have t := beta_pos hl hz j
  have s := beta_pos hl hz (j+1)
  have w := beta_ratio hl hz j
  unfold quotient
  field_simp
  linear_combination betaInt l z (j+1)*e + partInt l z (j+1)*w

theorem part_base (hl : 0 < l) (hz : 0 < z) :
    partInt l z 0 = Series.B z 0 / (z*l) := by
  have e := Series.unique _ hz (quotient_bounds hl hz) (quotient_step hl hz) 0
  rw [← e,quotient,beta_base hl hz]
  field_simp

end Pollock.Poisson
