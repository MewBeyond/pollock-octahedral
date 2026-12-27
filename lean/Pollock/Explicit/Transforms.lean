module

public import Pollock.Explicit.Oscillation
public import Pollock.Poisson.Fourier

/-! Elementary Laplace transforms for each real ordinate and the two poles. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side
variable {b : ℝ}

theorem wave_eval (hb : 1 < b) (v : ℝ) : Eval 0 (weight b (wave v)) (base b v) := by
  have hp : 0 < b := by linarith
  have hi := integrable_weight (mild_wave v).cont.continuousOn
    (c := 1) (fun L hL => by simpa using (mild_wave v).bound L hL) hb
  have ht : Tendsto (primitive (-b) v) atTop (𝓝 0) := by
    let g := fun t => -b*cos (t*v)+v*sin (t*v)
    have hg : IsBoundedUnder (· ≤ ·) atTop (fun t => ‖g t‖) := by
      apply isBoundedUnder_of_eventually_le (a := |b|+|v|)
      filter_upwards with t
      rw [Real.norm_eq_abs]
      apply (abs_add_le ..).trans
      simp only [abs_mul,abs_neg]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
        (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
    have h : Tendsto (fun t => exp (-b*t)) atTop (𝓝 0) := by
      simpa only [radius,neg_mul,mul_comm b] using! radius_zero hp
    simpa only [zero_div] using! (h.zero_mul_isBoundedUnder_le (g := g) hg).div_const ((-b)^2+v^2)
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (f := primitive (-b) v)
    (fun t _ => ?_) hi ht]
  · simp [primitive,base,neg_div]
  simpa only [weight,wave,neg_mul] using primitive_deriv (neg_ne_zero.mpr hp.ne') v t

def pole (t : ℝ) := cosh (t/2)

theorem mild_pole : Mild pole := by
  refine ⟨by unfold pole;fun_prop, fun t ht => ?_⟩
  rw [pole,abs_of_pos (cosh_pos _),cosh_eq]
  linarith [exp_le_exp.mpr (show t/2 ≤ t by linarith),
    exp_le_exp.mpr (show -(t/2) ≤ t by linarith)]

def residues (b : ℝ) := (1/(b-1/2)+1/(b+1/2))/2

theorem pole_eval (hb : 1 < b) : Eval 0 (weight b pole) (residues b) := by
  refine (((radius_integral (show 0 < b-1/2 by linarith) 0).add
    (radius_integral (show 0 < b+1/2 by linarith) 0)).scale (1/2)).change
    (fun t _ => ?_) (by simp [radius,residues];ring)
  rw [weight,pole,cosh_eq,← mul_div_assoc,mul_add (exp _),← exp_add,← exp_add]
  unfold radius
  ring_nf

end Pollock.Explicit
