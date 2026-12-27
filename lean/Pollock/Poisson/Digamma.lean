module

public import Pollock.Poisson.Gamma
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-! The digamma expansion from real log-convexity and the shift
    identity. No asymptotic expansion is needed. -/
@[expose] public section
noncomputable section
namespace Pollock.Poisson
open Real MeasureTheory Set Filter Topology Finset

def digam (x : ℝ) := (Complex.digamma x).re

variable {x y z : ℝ}

theorem regular_arg (hx : 0 < x) : ∀ m : ℕ, (x:ℂ) ≠ -m := by
  intro m h
  have v := congrArg Complex.re h
  simp only [Complex.ofReal_re,Complex.neg_re,Complex.natCast_re] at v
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem log_gamma_deriv (hx : 0 < x) :
    HasDerivAt (Real.log ∘ Real.Gamma) (digam x) x := by
  have g := (Complex.differentiableAt_Gamma _ (regular_arg hx)).hasDerivAt
  have hs : Complex.Gamma x ∈ Complex.slitPlane := by
    rw [Complex.Gamma_ofReal,Complex.ofReal_mem_slitPlane]
    exact Gamma_pos_of_pos hx
  have f := (g.clog hs).real_of_complex
  simp only [Complex.Gamma_ofReal,Complex.log_ofReal_re] at f
  unfold digam
  rw [Complex.digamma_def,logDeriv_apply,Complex.Gamma_ofReal]
  exact f

theorem digam_mono (hx : 0 < x) (h : x ≤ y) : digam x ≤ digam y := by
  have hy := hx.trans_le h
  rw [← (log_gamma_deriv hx).deriv,← (log_gamma_deriv hy).deriv]
  exact convexOn_log_Gamma.monotoneOn_deriv (fun _ hz =>
    (log_gamma_deriv hz).differentiableAt) hx hy h

theorem digam_step (hx : 0 < x) : digam (x+1) = digam x + x⁻¹ := by
  unfold digam
  rw [Complex.ofReal_add,Complex.ofReal_one,Complex.digamma_apply_add_one _ (regular_arg hx),
    Complex.add_re,← Complex.ofReal_inv,Complex.ofReal_re]

theorem digam_shift (hx : 0 < x) (n : ℕ) :
    digam (n+x) = digam x + ∑ k ∈ range n, 1/((k:ℝ)+x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_right_comm,digam_step (by positivity),ih,sum_range_succ,one_div,add_assoc]

theorem digam_limit (hl : 1/2 ≤ z) :
    Tendsto (fun n : ℕ => digam (n+1)-digam (n+z)) atTop (𝓝 0) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max z 1)
  have t : Tendsto (fun n : ℕ => (k:ℝ)*((n:ℝ)+1/2)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1:ℝ)/2)))).const_mul (k:ℝ)
  have bound (n : ℕ) (a : ℝ) (ha : 1/2 ≤ a) (ha' : a < k) :
      digam (n+1/2) ≤ digam (n+a) ∧
      digam (n+a) ≤ digam (n+1/2) + k*((n:ℝ)+1/2)⁻¹ := by
    refine ⟨digam_mono (by positivity) (by linarith),?_⟩
    have p : 0 < (n:ℝ)+1/2 := by positivity
    apply (digam_mono (by linarith : 0 < (n:ℝ)+a)
      (by linarith : (n:ℝ)+a ≤ k+((n:ℝ)+1/2))).trans
    rw [digam_shift p]
    gcongr
    rw [← nsmul_eq_mul,← card_range k,← sum_const,card_range]
    refine sum_le_sum fun i _ => ?_
    rw [← one_div]
    exact one_div_le_one_div_of_le p (le_add_of_nonneg_left (Nat.cast_nonneg _))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using t.neg) t ?_ ?_
  all_goals
    intro n
    have a := bound n 1 (by norm_num) ((le_max_right z 1).trans_lt hk)
    have b := bound n z hl ((le_max_left z 1).trans_lt hk)
    dsimp
    linarith

theorem psi_expansion (hl : 1/2 ≤ z) :
    HasSum (psi z) (digam z+eulerMascheroniConstant) := by
  have h : digam 1 = -eulerMascheroniConstant := by
    simp [digam,Complex.digamma_one]
  have t : Tendsto (fun n => ∑ k ∈ range n, psi z k) atTop
      (𝓝 (digam z+eulerMascheroniConstant)) := by
    have r := (digam_limit hl).add_const (digam z+eulerMascheroniConstant)
    rw [zero_add] at r
    apply r.congr'
    filter_upwards with n
    unfold psi
    rw [sum_sub_distrib,digam_shift (by norm_num : (0:ℝ) < 1),
      digam_shift (by linarith : 0 < z),h]
    ring
  rcases le_total 1 z with hz|hz
  · refine (hasSum_iff_tendsto_nat_of_nonneg ?_ _).mpr t
    intro i
    rw [psi,sub_nonneg]
    gcongr
  have p : ∀ n, 0 ≤ -(psi z n) := by
    intro n
    have : 0 < z := by linarith
    rw [neg_nonneg,psi,sub_nonpos]
    gcongr
  have a := (hasSum_iff_tendsto_nat_of_nonneg p (-(digam z+eulerMascheroniConstant))).mpr
    (by simpa only [sum_neg_distrib] using t.neg)
  simpa using a.neg

end Pollock.Poisson
