module

public import Pollock.Central
public import Pollock.Poisson.Spectrum

/-! Chandee's shift to the right. Compare the Hadamard kernels on the
    finite interval by a linear function, avoiding division by the
    imaginary parts of the zeros. The gamma estimate here uses the two
    actual shifts of a weight-two form. -/
@[expose] public section
noncomputable section
namespace Pollock.Chandee.Contour
open Poisson Real Set Finset

def a (X : ℕ) : ℝ := 1/(2*L X)

def constant (q : ℕ) := log ((q:ℝ)/(2*π^2))/2

def zeros (q : ℕ) (F : ℂ → ℂ) (u : ℝ) :=
  L q/2 + Arch.standard.atRay u + realSlope F u

variable {q X : ℕ} {F : ℂ → ℂ} {v u : ℝ}

theorem scale (hx : 3 ≤ L X) : 0 < a X ∧ a X ≤ 1/6 := by
  have : 0 < L X := by linarith
  unfold a
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem arch_increase (hu : 0 < u) :
    Arch.standard.atRay u - Arch.standard.base ≤ u*Arch.standard.moment := by
  refine hasSum_le ?_ (Arch.standard.ray_series hu) (Arch.standard.moment_series.mul_left u)
  intro j
  unfold Arch.term
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have p := Arch.standard.pos i j
  rw [laplace,(radial_eval p hu).value]
  generalize Arch.standard.b i j = b at p ⊢
  field_simp
  nlinarith

theorem completion (hq : 0 < q) (hu : 0 < u) (h : u ≤ 1/6) :
    L q/2 + Arch.standard.atRay u ≤ constant q - 1/2 := by
  have e := arch_increase hu
  rw [Arch.central_base,Arch.central_moment,Sharp.shift,log_mul (by norm_num) pi_ne_zero] at e
  have r : π^2/6 ≤ 2 := by nlinarith [pi_lt_d4,pi_pos]
  have p : 0.6 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  unfold constant L
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  linarith only [e,p,h,Sharp.gamma_lower,mul_le_mul_of_nonneg_left r hu.le]

variable (S : Spectrum .standard (L q/2) F) (R : Regular F) (g : CriticalLine F)
include S R g

theorem count (hu : 0 < u) :
    HasSum (fun j => Side.base u (S.z j).im) (zeros q F u) :=
  S.real_sum g hu (to_right g R.boundary hu)

theorem total_nonneg (hu : 0 < u) : 0 ≤ zeros q F u :=
  (count S R g hu).nonneg (fun j => by unfold Side.base; positivity)

theorem compare (hu : 0 < u) (h : u ≤ v) : u/v*zeros q F v ≤ zeros q F u := by
  have hv := hu.trans_le h
  refine hasSum_le ?_ ((count S R g hv).mul_left (u/v)) (count S R g hu)
  intro j
  unfold Side.base
  rw [div_mul_div_comm,mul_comm u v,mul_div_mul_left _ _ hv.ne']
  gcongr

theorem shift (hq : 0 < q) (hm : F (1/2) ≠ 0) (hv : 0 < v) (he : v ≤ 1/6) :
    logAbs F 0 ≤ logAbs F v + v*(constant q-1/2) - v/2*zeros q F v := by
  let H := fun t => logAbs F t + (constant q-1/2)*t - zeros q F v/(2*v)*t^2
  let H' := fun t => realSlope F t + (constant q-1/2) - t/v*zeros q F v
  have d (t : ℝ) (ht : t ∈ Icc 0 v) : HasDerivAt H (H' t) t := by
    have ne : along F t ≠ 0 := by
      rcases ht.1.eq_or_lt with rfl | h
      · simpa [along] using hm
      exact to_right g R.boundary h
    convert ((logarithmic R.entire ne).add ((hasDerivAt_id' t).const_mul (constant q-1/2))).sub
      (((hasDerivAt_id' t).pow 2).const_mul (zeros q F v/(2*v))) using 1
    unfold H'
    norm_num
    ring
  have inc : MonotoneOn H (Icc 0 v) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := H') (convex_Icc ..)
      (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have c := compare S R g ht.1 ht.2.le
    unfold zeros at c
    unfold H' zeros
    linarith only [c,completion hq ht.1 (ht.2.le.trans he)]
  have w := inc (left_mem_Icc.mpr hv.le) (right_mem_Icc.mpr hv.le) hv.le
  simp only [H,mul_zero,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sub_zero] at w
  rw [show zeros q F v/(2*v)*v^2 = v/2*zeros q F v by field_simp] at w
  linarith only [w]

end Pollock.Chandee.Contour
