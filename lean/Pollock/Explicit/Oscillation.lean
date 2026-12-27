module

public import Pollock.Explicit.Convolution

/-! A common quadratic decay estimate, including the removable value at frequency zero. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side
def wave (v t : ℝ) := cos (t*v)

theorem mild_wave (v : ℝ) : Mild (wave v) :=
  ⟨by unfold wave;fun_prop, fun t ht =>
    (abs_cos_le_one _).trans (one_le_exp_iff.mpr ht)⟩

namespace Profile
variable (H : Profile) {L : ℝ}

def oscillation (v L t : ℝ) :=
  H.f (L-t) * (v*sin (t*v)) - H.d (L-t)*cos (t*v)

theorem oscillation_deriv (v L t : ℝ) :
    HasDerivAt (H.oscillation v L)
    (v^2 * (H.f (L-t)*cos (t*v)) + H.g (L-t)*cos (t*v)) t := by
  have hd := (hasDerivAt_id' t).const_sub L
  have hv := (hasDerivAt_id' t).mul_const v
  have hf := (H.first _).comp t hd
  have hg := (H.second _).comp t hd
  convert ((hf.mul (hv.sin.const_mul v)).sub (hg.mul hv.cos)) using 1
  all_goals first | rfl | (simp only [Function.comp_apply]; ring)

theorem parts (v : ℝ) (hL : 0 ≤ L) :
    v^2*H.conv (wave v) L + (∫ t in (0:ℝ)..L, H.g (L-t)*cos (t*v)) =
      H.d L-H.d 0*cos (L*v) := by
  have hc := H.smooth
  have hr := H.raw
  have hu : Continuous (fun t => v^2*(H.f (L-t)*cos (t*v))) := by fun_prop
  have hg : Continuous (fun t => H.g (L-t)*cos (t*v)) := by fun_prop
  have w := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := L) (fun t _ => H.oscillation_deriv v L t)
    ((hu.add hg).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at w
  simp only [oscillation,sub_self,H.zero,sub_zero,zero_mul,mul_zero,cos_zero,sin_zero,
    mul_one] at w
  rw [H.compact hL]
  unfold wave
  linarith only [w]

theorem rest (v : ℝ) (hL : 0 ≤ L) :
    |∫ t in (0:ℝ)..L, H.g (L-t)*cos (t*v)| ≤ H.d L - H.d 0 := by
  have hd : ∀ t, HasDerivAt (fun x => -H.d (L-x)) (H.g (L-t)) t := by
    intro t
    convert ((H.second _).comp t ((hasDerivAt_id' t).const_sub L)).neg using 1
    all_goals first | rfl | ring
  have hg := H.smooth
  have hi : IntervalIntegrable (fun t => H.g (L-t)) volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  rw [sub_self,sub_zero,neg_sub_neg] at h
  rw [← h,← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hL
    (Eventually.of_forall fun t ht => ?_) hi
  have hp := H.convex _ (sub_nonneg.mpr ht.2)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp (abs_cos_le_one _)

theorem decay (v : ℝ) (hL : 0 ≤ L) :
    |H.conv (wave v) L| ≤ (3*H.C * base 2 v) * exp (H.a*L) := by
  have u := H.rest v hL
  have w := H.parts v hL
  have h := H.conv_bound (mild_wave v) L
  have hd := H.dBound L hL
  have hz := (H.dBound 0 le_rfl).1
  have hf := mul_le_mul_of_nonneg_left (cos_le_one (L*v)) hz
  have hg := mul_le_mul_of_nonneg_left (neg_one_le_cos (L*v)) hz
  have hv : v^2 * |H.conv (wave v) L| ≤ 2*(H.C*exp (H.a*L)) := by
    rw [← abs_of_nonneg (sq_nonneg v),← abs_mul,abs_le]
    rw [abs_le] at u
    constructor <;> linarith
  rw [base,mul_div_assoc',div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

end Profile

end Pollock.Explicit
