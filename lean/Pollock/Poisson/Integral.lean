module

public import Pollock.Poisson.Comparison
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Evaluation on an open half-line. All integrals below are absolutely
    convergent Lebesgue integrals. -/
@[expose] public section
noncomputable section
namespace Pollock.Poisson
open Real MeasureTheory Set Filter Topology Side

structure Eval (b : ℝ) (f : ℝ → ℝ) (v : ℝ) : Prop where
  ok : IntegrableOn f (Ioi b)
  value : ∫ a in Ioi b, f a = v

namespace Eval
variable {b x y : ℝ} {f g : ℝ → ℝ}

theorem zero (b : ℝ) : Eval b (fun _ => 0) 0 := ⟨integrable_zero ..,integral_zero ..⟩

theorem add (hf : Eval b f x) (hg : Eval b g y) :
    Eval b (fun a => f a + g a) (x+y) :=
  ⟨hf.ok.add hg.ok,by rw [integral_add hf.ok hg.ok,hf.value,hg.value]⟩

theorem sub (hf : Eval b f x) (hg : Eval b g y) :
    Eval b (fun a => f a - g a) (x-y) :=
  ⟨hf.ok.sub hg.ok,by rw [integral_sub hf.ok hg.ok,hf.value,hg.value]⟩

theorem scale (hf : Eval b f x) (d : ℝ) : Eval b (fun a => d*f a) (d*x) :=
  ⟨Integrable.const_mul hf.ok d,by rw [integral_const_mul,hf.value]⟩

theorem change (hf : Eval b f x) (he : ∀ a, b < a → f a = g a) (h : x = y) : Eval b g y :=
  ⟨hf.ok.congr_fun (fun a ha => he a ha) measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi (show EqOn g f (Ioi b) from
      fun a ha => (he a ha).symm)).trans (hf.value.trans h)⟩

theorem mono (hf : Eval b f x) (hg : Eval b g y) (h : ∀ a, b < a → f a ≤ g a) : x ≤ y := by
  rw [← hf.value,← hg.value]
  exact setIntegral_mono_on hf.ok hg.ok measurableSet_Ioi h

theorem prim (g : ℝ → ℝ) (hd : ∀ a ∈ Ici b, HasDerivAt g (f a) a)
    (hp : ∀ a ∈ Ioi b, 0 ≤ f a) (hl : Tendsto g atTop (𝓝 0)) (he : -g b = x) :
    Eval b f x :=
  ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl,by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl,zero_sub,he]⟩

theorem finite {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (v : ι → ℝ)
    (h : ∀ i ∈ s, Eval b (f i) (v i)) :
    Eval b (fun a => ∑ i ∈ s, f i a) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero b
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem infinite (F : ℕ → ℝ → ℝ) (v : ℕ → ℝ)
    (hn : ∀ i, Eval b (F i) (v i)) (hs : HasSum v x) (hx : 0 < x)
    (hp : ∀ i a, b < a → 0 ≤ F i a) (hf : ∀ a, b < a → HasSum (fun i => F i a) (f a)) :
    Eval b f x := by
  have eq (i : ℕ) : (∫ a in Ioi b, ‖F i a‖) = v i := by
    rw [← (hn i).value]
    exact setIntegral_congr_fun measurableSet_Ioi
      (fun a ha => Real.norm_of_nonneg (hp i a ha))
  have h : Summable (fun i => ∫ a in Ioi b, ‖F i a‖) := by
    simp_rw [eq]
    exact hs.summable
  have z := hasSum_integral_of_summable_integral_norm (F := F) (fun i => (hn i).ok) h
  have e : (∫ a in Ioi b, f a) = x := by
    have r : (∫ a in Ioi b, ∑' i, F i a) = x :=
      z.unique (hs.congr_fun fun i => (hn i).value)
    exact (setIntegral_congr_fun measurableSet_Ioi (show EqOn f
      (fun a => ∑' i, F i a) (Ioi b) from fun a ha => (hf a ha).tsum_eq.symm)).trans r
  refine ⟨?_,e⟩
  by_contra hd
  exact hx.ne (by rw [← e,integral_undef hd])

end Eval

variable {l : ℝ}

theorem radius_deriv (l a : ℝ) :
    HasDerivAt (radius l) (-(l*radius l a)) a := by
  convert (((hasDerivAt_id' a).mul_const l).neg.exp) using 1
  all_goals first | rfl | (simp only [radius,Pi.neg_apply]; ring)

theorem radius_zero (hl : 0 < l) : Tendsto (radius l) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hl)

theorem linear_zero (hl : 0 < l) :
    Tendsto (fun a => a*radius l a) atTop (𝓝 0) := by
  have t := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.atTop_mul_const hl)).div_const l
  rw [zero_div] at t
  apply t.congr
  intro a
  simp only [Function.comp_apply,id,pow_one,radius]
  field_simp

theorem radius_integral (hl : 0 < l) (b : ℝ) : Eval b (radius l) (radius l b/l) := by
  apply Eval.prim (fun a => -radius l a/l)
  · intro a _
    convert ((radius_deriv l a).neg.div_const l) using 1
    field_simp
  · exact fun _ _ => (exp_pos _).le
  · simpa using (radius_zero hl).neg.div_const l
  · ring

theorem linear_integral (hl : 0 < l) : Eval 0 (fun a => a*radius l a) (1/l^2) := by
  apply Eval.prim (fun a => -(a*radius l a/l + radius l a/l^2))
  · intro a _
    convert ((((hasDerivAt_id' a).mul (radius_deriv l a)).div_const l).add
      ((radius_deriv l a).div_const (l^2))).neg using 1
    field_simp
    ring
  · exact fun a ha => mul_nonneg (le_of_lt ha) (exp_pos _).le
  · simpa using (((linear_zero hl).div_const l).add ((radius_zero hl).div_const (l^2))).neg
  · simp [radius]

end Pollock.Poisson
