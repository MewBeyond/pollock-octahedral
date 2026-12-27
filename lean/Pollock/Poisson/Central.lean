module

public import Pollock.Poisson.Beta

/-! Integrate the Fourier transform of the minorant. For n = p^k the
    factor L n / k is log p, with no k absorbed into the power sum. -/
@[expose] public section
noncomputable section
namespace Pollock.Poisson
open Real MeasureTheory Set Filter Topology Side Sharp

def squared (l z a : ℝ) := radius (z*l) a/(1+radius l a)^2

variable {l z : ℝ}

theorem squared_ok (hl : 0 < l) (hz : 0 < z) : IntegrableOn (squared l z) (Ioi 0) := by
  apply dominated _ (radius_integral (mul_pos hz hl) 0).ok
  · intro a _
    have h : 0 < radius l a := exp_pos _
    have e : 0 < radius (z*l) a := exp_pos _
    exact ⟨by unfold squared; positivity,div_le_self e.le (one_le_pow₀ (by linarith))⟩
  · unfold squared radius
    fun_prop (disch := intro x; positivity)

theorem part_deriv (l z a : ℝ) : HasDerivAt (part l z 0)
    (l*(1-z)*part l z 0 a - l*squared l z a) a := by
  have h : 0 < 1+radius l a := add_pos (by norm_num) (exp_pos _)
  convert (radius_deriv (z*l) a).div ((radius_deriv l a).const_add 1) h.ne' using 1
  · funext a
    simp [part,beta]
  · simp only [squared,part,beta,pow_zero,mul_one]
    field_simp
    ring

theorem squared_eval (hl : 0 < l) (hz : 0 < z) :
    Eval 0 (squared l z) (1/(2*l)+(1-z)*Series.B z 0/(z*l)) := by
  have h : Eval 0 (squared l z) (∫ a in Ioi 0, squared l z a) := ⟨squared_ok hl hz,rfl⟩
  have e := ((part_eval hl hz 0).scale (l*(1-z))).sub (h.scale l)
  have ht : Tendsto (part l z 0) atTop (𝓝 0) := by
    unfold part beta
    simp only [pow_zero,mul_one]
    simpa using! (radius_zero (mul_pos hz hl)).div
      ((tendsto_const_nhds (x := (1:ℝ))).add (radius_zero hl)) (by norm_num)
  have v := integral_Ioi_of_hasDerivAt_of_tendsto' (fun a _ => part_deriv l z a) e.ok ht
  rw [e.value,part_base hl hz,show part l z 0 0 = 1/2 by norm_num [part,beta,radius]] at v
  refine ⟨h.ok,?_⟩
  field_simp at v ⊢
  linarith only [v]

theorem numerator (l z a : ℝ) : radius l a ^ 2 * exp (a*(z*l)) = radius ((2-z)*l) a := by
  rw [radius,radius,sq,← exp_add,← exp_add]
  congr 1
  ring

theorem minorant_eval (hl : 0 < l) (hz : 0 < z) (hz' : z < 1) :
    Eval 0 (fun a => central.transform l a (z*l))
      (Series.concrete.kernel z/(z*l)) := by
  have h : 0 < 2-z := by linarith
  apply ((squared_eval hl hz).sub (squared_eval hl h)).change
  · intro a _
    have e : z*l < l := by nlinarith
    rw [transform,ite_eq_left e,numerator,sign,one_mul,squared,squared,← sub_div]
    rfl
  · simp only [Kernels.kernel,Series.concrete]
    field_simp
    ring

def coefficient (s : Side) (X n k : ℕ) (a : ℝ) :=
  L n/(k*Real.sqrt n) * s.transform (L X) a (L n)

theorem central_term {n X k : ℕ} (hn : 1 < n) (hk : 0 < k) :
    Eval 0 (coefficient central X n k) (Series.concrete.A X n k) := by
  by_cases hx : n < X
  · have l := Chandee.Lpos (hn.trans hx)
    have hz := (interval hn hx).2.2.1
    have hu : unitRatio X n < 1 := by
      rw [unitRatio,div_lt_one l]
      exact Real.log_lt_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hx)
    have h : unitRatio X n * L X = L n := div_mul_cancel₀ _ l.ne'
    have t := minorant_eval l hz hu
    rw [h] at t
    have hn' := Chandee.Lpos hn
    have hp : 0 < n := by omega
    apply (t.scale (L n/(k*Real.sqrt n))).change
    · exact fun _ _ => rfl
    · rw [Kernels.A,ite_eq_left hx]
      field_simp
  · have h : ¬ L n < L X := by
      by_cases h₀ : X = 0
      · rw [h₀,show L 0 = 0 by norm_num [L]]
        exact not_lt_of_ge (Chandee.Lpos hn).le
      · exact not_lt_of_ge (Lmono (by omega : 0 < X) (le_of_not_gt hx))
    apply (Eval.zero 0).change
    · intro a _
      rw [coefficient,transform,ite_eq_right h,mul_zero]
    · simp [Kernels.A,hx]

end Pollock.Poisson
