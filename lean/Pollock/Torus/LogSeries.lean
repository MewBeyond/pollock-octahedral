module

public import Pollock.Torus.Factors
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Euler factors from the same traces used by the logarithmic
    estimates. The series converge for radius strictly below one,
    including split primes with repeated Satake roots. -/
@[expose] public section
noncomputable section
namespace Pollock.Torus.Factors
open Chandee Real

variable {A D q p : ℕ} {z : ℂ} {r ε : ℝ}

theorem series (hz : ‖z‖ = 1) (hr : 0 < r) (hu : r < 1) :
    HasSum (fun j : ℕ => (z^(j+1)).re*r^(j+1)/(j+1:ℝ))
      (-log ‖1-z*r‖) := by
  have e : ‖z*(r:ℂ)‖ < 1 := by
    rw [norm_mul,hz,one_mul,Complex.norm_real,norm_of_nonneg hr.le];exact hu
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' e)
  rw [Complex.neg_re,Complex.log_re] at h
  refine h.congr_fun fun j => ?_
  rw [mul_pow,← Complex.ofReal_pow,← Complex.ofReal_natCast,← Complex.ofReal_one,
    ← Complex.ofReal_add,Complex.div_ofReal_re,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem degree_one (h : |ε| = 1) (hr : 0 < r) (hu : r < 1) :
    fromTraces (fun k => ε^k) r = (1-ε*r)⁻¹ := by
  have hp : 0 < 1-ε*r := by
    linarith only [mul_le_mul_of_nonneg_right ((le_abs_self ε).trans_eq h) hr.le,hu]
  have a := (series (z := (ε:ℂ)) (by simpa using h) hr hu).tsum_eq
  simp only [← Complex.ofReal_pow,Complex.ofReal_re,← Complex.ofReal_one,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,norm_of_nonneg hp.le] at a
  rw [fromTraces,a,Real.exp_neg,Real.exp_log hp]

theorem degree_two (hz : ‖z‖ = 1) (hr : 0 < r) (hu : r < 1) :
    fromTraces (fun k => 2*(z^k).re) r = (1-2*z.re*r+r^2)⁻¹ := by
  have hs := (series hz hr hu).mul_left 2
  have t : HasSum (fun j : ℕ => 2*(z^(j+1)).re*r^(j+1)/(j+1:ℝ))
      (-(log (‖1-z*r‖^2))) := by
    rw [log_pow,Nat.cast_ofNat,← mul_neg]
    exact hs.congr_fun fun j => by ring
  have e : ‖1-z*r‖^2 = 1-2*z.re*r+r^2 := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,← Complex.sq_norm,
      norm_mul,hz,one_mul,Complex.norm_real,norm_of_nonneg hr.le,one_mul,
      Complex.conj_re,Complex.mul_re]
    simp
    ring
  have h : 0 < 1-2*z.re*r+r^2 := by
    linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hu.ne),
      mul_le_mul_of_nonneg_right ((Complex.re_le_norm z).trans_eq hz) hr.le]
  rw [fromTraces,t.tsum_eq,e,Real.exp_neg,Real.exp_log h]

variable (B : LocalData A D q)

theorem values (hp : p.Prime) (h : ¬p ∣ D) :
    (B.value p = 1 ∨ B.value p = -1) ∧ ∀ k, B.value (p^k) = B.value p^k := by
  have hu : IsUnit (p : ZMod D) := by
    rw [ZMod.isUnit_iff_coprime];exact hp.coprime_iff_not_dvd.mpr h
  have nz := (hu.map B.eta).ne_zero
  have t : B.eta (p:ZMod D) = 1 ∨ B.eta (p:ZMod D) = -1 :=
    (show B.eta.IsQuadratic from MulChar.isQuadratic_iff_sq_eq_one.mpr
      (Kronecker.quadratic B.pos B.disc)) _ |>.resolve_left nz
  unfold LocalData.value
  rcases t with e|e <;> simp [Nat.cast_pow,map_pow,e]
  intro k
  rw [← Complex.ofReal_one,← Complex.ofReal_neg,← Complex.ofReal_pow,Complex.ofReal_re]

theorem unramified (hp : p.Prime) (h : ¬p ∣ D) (ho : 2 < p) (hm : p ∉ removed A)
    (I : ℝ) :
    raw B p I =
      (1-B.value p*(1/p:ℝ))⁻¹ * sphericalAdj p (B.c p 1) * (1-(1/(p:ℝ))^2) /
        (sphericalBase p (B.c p 1) * sphericalBase p (B.value p*B.c p 1)) * I := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h2 : 1 < √p := (Real.lt_sqrt (by norm_num)).mpr (by simpa using h1)
  obtain ⟨hs,hk⟩ := values B hp h
  have e : |B.value p| = 1 := by rcases hs with v|v <;> simp [v]
  obtain ⟨w,hw,hc,_⟩ := B.spherical ho hp hm
  have hz : ‖(B.value p:ℂ)*w‖ = 1 := by rw [norm_mul,hw,mul_one,Complex.norm_real];exact e
  have hbase : fromTraces (fun k => B.value (p^k)) (1/p) = (1-B.value p*(1/p:ℝ))⁻¹ := by
    simp_rw [hk]
    exact degree_one e (by positivity) (by rw [div_lt_iff₀ (by positivity)];linarith)
  have htw : fromTraces (fun k => 2*B.ct p k) (1/√p) =
      sphericalBase p (B.value p * B.c p 1) := by
    have t := degree_two hz (by positivity : 0 < 1/√p)
      (by rw [div_lt_iff₀ (by positivity)];linarith)
    rw [Complex.re_ofReal_mul,div_pow,one_pow,Real.sq_sqrt (by positivity),
      ← div_eq_mul_one_div] at t
    rw [sphericalBase,(hc 1 (by decide)).1,pow_one,← t]
    unfold fromTraces
    congr 1
    apply tsum_congr
    intro j
    dsimp only
    rw [B.twist_all p hp _ (Nat.succ_pos j),hk,(hc _ (Nat.succ_pos j)).1,
      mul_pow,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  rw [raw,hbase,htw,std,adjoint,ite_eq_right ho.ne',ite_eq_right ho.ne',
    ite_eq_right (B.good ho hp hm),ite_eq_right (B.good ho hp hm)]

end Pollock.Torus.Factors
