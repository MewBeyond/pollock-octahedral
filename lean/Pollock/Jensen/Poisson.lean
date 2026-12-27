module

public import Pollock.Jensen.Mean
public import Pollock.Jensen.Factor

/-! The two off-centre Poisson–Jensen identities, with every zero counted by its divisor. -/
@[expose] public section
noncomputable section
namespace Pollock.Jensen
open MeasureTheory Set Real Filter Topology Metric Meromorphic

open MeromorphicOn

def truncated (F : ℂ → ℂ) (R b : ℝ) (y : ℂ) :=
  if ‖y‖ < R then (mult F y : ℝ) * factor R b y.im else 0

def harmonic (F : ℂ → ℂ) (b R : ℝ) := circleAverage (poissonKernel 0 b * record F) 0 R

namespace Aligned
variable {F : ℂ → ℂ} (h : Aligned F) {b R : ℝ}
include h

theorem finite_trunc (R b : ℝ) : Function.HasFiniteSupport (truncated F R b) := by
  refine (h.finite R).subset ?_
  intro y hy
  rw [Function.mem_support,truncated] at hy
  by_cases hR : ‖y‖ < R
  · refine ⟨hR.le,fun e => hy ?_⟩
    simp [e]
  exact (hy (ite_eq_right hR)).elim

theorem poisson (hb : b ≠ 0) (hR : |b| < R) :
    height F b = harmonic F b R - ∑' y, truncated F R b y := by
  have hr : 0 < R := (abs_nonneg _).trans_lt hR
  have hz := h.not_zero (z := b) (by simpa using hb)
  have ha := h.entire.analyticAt b
  have t := MeromorphicOn.log_norm_meromorphicTrailingCoeffAt
    (w := b) (c := 0) (R := R)
    (mem_ball_zero_iff.mpr (by simpa [Complex.norm_real] using hR))
    (ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hz)
    (h.analytic _).meromorphicOn
  rw [ha.meromorphicTrailingCoeffAt_of_ne_zero hz] at t
  rw [height,t,tsum_eq_finsum (h.finite_trunc R b)]
  refine congrArg₂ (· - ·) rfl (finsum_congr fun y => ?_)
  rw [sub_zero,sub_zero,truncated]
  by_cases hy : ‖y‖ < R
  · rw [h.divisor_eq (mem_ball_zero_iff.mpr hy),ite_eq_left hy,Int.cast_natCast]
    by_cases e : mult F y = 0
    · simp [e]
    rw [canon (h.axis _ (h.at_zero e)) hr hb]
  rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _
    (fun a => hy (mem_ball_zero_iff.mp a)),Int.cast_zero,zero_mul,ite_eq_right hy]

theorem average (hb : 0 < b) (hR : b < R) :
    boundary F b R = harmonic F b R + harmonic F (-b) R -
      2*circleAverage (record F) 0 R := by
  have ht : ‖(b:ℂ)‖ < R := by simpa [Complex.norm_real,abs_of_pos hb] using hR
  have hu : ‖(-(b:ℂ))‖ < R := by rwa [norm_neg]
  have e : pair b * record F = poissonKernel 0 b * record F +
      poissonKernel 0 (-b) * record F - (2:ℝ) • record F := by
    ext z
    simp only [pair,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hi := h.integrable R
  have hx := hi.continuousOn_mul (poisson_continuous ht)
  have hy := hi.continuousOn_mul (poisson_continuous hu)
  rw [boundary,e,circleAverage_sub (hx.add hy) hi.const_smul,circleAverage_add hx hy,
    circleAverage_smul,smul_eq_mul,harmonic,harmonic,Complex.ofReal_neg]

theorem triangle (hb : 0 < b) (hR : b < R) :
    ∑' y, truncated F R b y =
      circleAverage (record F) 0 R + boundary F b R/2 - height F b := by
  have a := h.poisson hb.ne' (by rwa [abs_of_pos hb] : |b| < R)
  have d := h.poisson (neg_ne_zero.mpr hb.ne')
    (by rwa [abs_neg,abs_of_pos hb] : |-b| < R)
  have e : height F (-b) = height F b := by simp [height,h.reflection _ hb]
  have t : truncated F R (-b) = truncated F R b := by ext y; simp [truncated,factor_neg]
  rw [e,t] at d
  rw [h.average hb hR]
  linarith only [a,d]

end Aligned

end Pollock.Jensen
