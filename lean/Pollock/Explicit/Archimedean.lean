module

public import Pollock.Explicit.Fubini
public import Pollock.Poisson.Laplace

/-! The subtraction at the origin gives summable bounds for the archimedean terms. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side

theorem mild_radius {r : ℝ} (hr : 0 < r) : Mild (radius r) := by
  refine ⟨by unfold radius;fun_prop,fun t ht => ?_⟩
  rw [radius,abs_of_pos (exp_pos _),exp_le_exp]
  nlinarith

theorem radius_weight {r b : ℝ} (h : 0 < r+b) :
    Eval 0 (weight b (radius r)) (1/(r+b)) := by
  refine (radius_integral h 0).change (fun t _ => ?_) (by simp [radius])
  unfold weight radius
  rw [← exp_add]
  ring_nf

namespace Profile
variable (H : Profile) {r b L : ℝ}

def arch (r L : ℝ) := laplace r (H.window L)

theorem arch_ok (hr : 0 < r) (L : ℝ) :
    IntegrableOn (fun t => radius r t * (H.window L 0-H.window L t)) (Ioi 0) := by
  refine IntegrableOn.congr_fun (((radius_integral hr 0).ok.mul_const (H.window L 0)).sub
    (H.product_ok (mild_radius hr) L)) (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.sub_apply]
  ring

theorem arch_eq (hr : 0 < r) (L : ℝ) :
    H.arch r L = (1/r)*H.value L - H.conv (radius r) L := by
  have h := radius_integral hr 0
  have e := integral_sub (h.ok.mul_const (H.window L 0)) (H.product_ok (mild_radius hr) L)
  rw [integral_mul_const,h.value,show radius r 0 = 1 by simp [radius],window,sub_zero] at e
  rw [arch,laplace,conv,integrate,← e]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by unfold window;rw [sub_zero];ring

theorem arch_bound (hr : 0 < r) (hL : 0 ≤ L) :
    |H.arch r L| ≤ H.C * (1/r^2) * exp (H.a*L) := by
  have h := linear_integral hr
  rw [arch,laplace,← Real.norm_eq_abs,mul_right_comm,← h.value,← integral_const_mul]
  refine norm_integral_le_of_norm_le (h.ok.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < radius r t from exp_pos _),
    window,sub_zero,window]
  exact (mul_le_mul_of_nonneg_left (H.difference hL (le_of_lt ht))
    (show 0 ≤ radius r t from (exp_pos _).le)).trans_eq (by ring)

theorem arch_continuous (hr : 0 < r) : Continuous (H.arch r) := by
  simp_rw [funext (H.arch_eq hr)]
  exact (continuous_const.mul H.continuous).sub (H.conv_continuous (mild_radius hr))

theorem arch_eval (hr : 0 < r) (hb : H.a < b) :
    Eval 0 (weight b (H.arch r)) (H.mass b * (1/r-1/(r+b))) := by
  refine (((H.weighted hb).scale (1/r)).sub
    (H.transmute hb (mild_radius hr) (radius_weight (by linarith [H.large])))).change
      (fun L _ => ?_) (by ring)
  rw [weight,weight,weight,H.arch_eq hr]
  ring

end Profile

end Pollock.Explicit
