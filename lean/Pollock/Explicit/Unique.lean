module
public import Mathlib.Topology.ContinuousMap.Weierstrass

public import Pollock.Poisson.Integral

/-! Uniqueness on a real half-line by polynomial approximation after x = exp (−t). -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Polynomial

def weight (b : ℝ) (F : ℝ → ℝ) (x : ℝ) := exp (-(b*x))*F x

variable {w : ℝ → ℝ}

theorem polynomial_test (h : ∀ n : ℕ, Eval 0 (fun t => exp (-t)^n*w t) 0)
    (p : ℝ[X]) : Eval 0 (fun t => p.eval (exp (-t))*w t) 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add,add_mul,zero_add] using hp.add hq
  | monomial n a =>
    simpa only [eval_monomial,mul_assoc,mul_zero] using (h n).scale a

def probe (f : ℝ → ℝ) (x : ℝ) := x * (f (-log x) / (1+|f (-log x)|))

theorem probe_bound (f : ℝ → ℝ) (x : ℝ) : |probe f x| ≤ |x| := by
  rw [probe,abs_mul,abs_div,abs_of_pos (show 0 < 1+|f (-log x)| by positivity)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))

theorem probe_continuous (hw : ContinuousOn w (Ici 0)) :
    ContinuousOn (probe w) (Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with h|h
  · subst x
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε,hε,fun y _ hy => ?_⟩
    rw [Real.dist_eq,show probe w 0 = 0 by simp [probe],sub_zero]
    exact (probe_bound w y).trans_lt (by simpa [Real.dist_eq] using hy)
  have hm : MapsTo (fun y => -log y) (Icc 0 1) (Ici 0) :=
    fun y hy => neg_nonneg.mpr (log_nonpos hy.1 hy.2)
  have hc : ContinuousWithinAt (fun x => w (-log x)) (Icc 0 1) x :=
    (hw _ (hm hx)).comp (f := fun y => -log y) (continuousAt_log h.ne').neg.continuousWithinAt hm
  exact continuousWithinAt_id.mul
    (hc.div (continuousWithinAt_const.add hc.abs) (by dsimp;positivity))

theorem test_zero (h : ∀ n : ℕ, Eval 0 (fun t => exp (-t)^n*w t) 0)
    (hw : ContinuousOn w (Ici 0)) :
    EqOn w 0 (Ioi 0) := by
  have hi : IntegrableOn w (Ioi 0) := by simpa using (h 0).ok
  have mem (t : ℝ) (ht : t ∈ Ioi 0) : exp (-t) ∈ Icc 0 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt ht))⟩
  let F := fun t => probe w (exp (-t))
  have hc : ContinuousOn F (Ioi 0) :=
    (probe_continuous hw).comp (by fun_prop) mem
  have hf : IntegrableOn (fun t => F t*w t) (Ioi 0) := by
    apply Integrable.bdd_mul (c := 1) hi (hc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact (probe_bound w _).trans (by rw [abs_of_pos (exp_pos _)];exact (mem t ht).2)
  have he (t : ℝ) : F t*w t = exp (-t) * w t ^ 2 / (1+|w t|) := by
    simp only [F,probe,log_exp,neg_neg]
    ring
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun t => F t*w t) := by
    filter_upwards with t
    rw [he]
    change (0:ℝ) ≤ _
    positivity
  have hz : (∫ t in Ioi (0:ℝ), F t*w t) = 0 := by
    refine le_antisymm (le_of_forall_pos_lt_add ?_) (integral_nonneg_of_ae hn)
    intro ε hε
    let v := ∫ t in Ioi (0:ℝ), ‖w t‖
    have hv : 0 ≤ v := integral_nonneg fun _ => norm_nonneg _
    let e := ε/(v+1)
    have hp : 0 < e := by unfold e;positivity
    obtain ⟨p,t⟩ := exists_polynomial_near_of_continuousOn 0 1 _ (probe_continuous hw) e hp
    have hs := polynomial_test h p
    have hm : (∫ t in Ioi (0:ℝ), F t*w t - p.eval (exp (-t))*w t) ≤
        ∫ t in Ioi (0:ℝ), e*‖w t‖ := by
      refine setIntegral_mono_on (hf.sub hs.ok) (hi.norm.const_mul _) measurableSet_Ioi ?_
      intro x hx
      rw [← sub_mul,Real.norm_eq_abs]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (by rw [abs_sub_comm];exact (t _ (mem x hx)).le)
        (abs_nonneg _)
    rw [integral_sub hf hs.ok,hs.value,sub_zero,integral_const_mul] at hm
    exact hm.trans_lt (by
      change e*v < 0+ε
      have : e*(v+1) = ε := div_mul_cancel₀ ε (by positivity)
      linarith)
  have h₀ := Measure.eqOn_open_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg_ae hn hf).mp hz) isOpen_Ioi
    (hc.mul (hw.mono Ioi_subset_Ici_self)) continuousOn_const
  intro t ht
  have u : F t*w t = 0 := h₀ ht
  by_contra hne
  change w t ≠ 0 at hne
  rw [he] at u
  exact (ne_of_gt (by positivity)) u

/-- The integrals can be taken along any tail of the positive real axis. -/
theorem uniqueness {a : ℝ} {D : ℝ → ℝ} (hc : ContinuousOn D (Ici 0))
    (h : ∀ b, a < b → Eval 0 (weight b D) 0) (L : ℝ) (hL : 0 < L) :
    D L = 0 := by
  have hw : ContinuousOn (weight (a+1) D) (Ici 0) := by unfold weight; fun_prop
  have hn (n : ℕ) : Eval 0 (fun t => exp (-t)^n * weight (a+1) D t) 0 := by
    refine (h (a+1+n) (by linarith [Nat.cast_nonneg (α := ℝ) n])).change ?_ rfl
    intro t _
    rw [weight,weight,← exp_natCast_mul,← mul_assoc,← exp_add]
    ring_nf
  have u : weight (a+1) D L = 0 := test_zero hn hw hL
  exact (mul_eq_zero.mp u).resolve_left (exp_pos _).ne'

end Pollock.Explicit
