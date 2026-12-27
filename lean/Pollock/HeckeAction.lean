module

public import Pollock.Spectral
public import Pollock.Orbit.Matrices

/-! The unramified Hecke recurrence for all index-p^e sublattices.
    Only the first Satake parameter and its norm are needed. The
    higher eigenvalues are computed from the matrix equations. -/
@[expose] public section
noncomputable section
namespace Pollock
open Finset

def firstEigen (p : ℕ) (a : ℂ) := (Real.sqrt p : ℂ)*(a+a⁻¹)

structure HeckeAction (s : ℕ) (h : ℝ) where
  alpha : ℕ → ℂ
  deligne : ∀ p ∈ s.primeFactors, ‖alpha p‖ = 1
  normalized : (h:ℂ) = ∏ p ∈ s.primeFactors,
    Orbit.Powers.poly p (firstEigen p (alpha p)) (s.factorization p) /
    (geom p (s.factorization p):ℂ)

namespace HeckeAction
variable {s : ℕ} {h : ℝ}

def T (P : HeckeAction s h) (p : ℕ) (e : ℕ) :=
  Orbit.Powers.poly p (firstEigen p (P.alpha p)) e

theorem action (P : HeckeAction s h) :
    (h:ℂ) = ∏ p ∈ s.primeFactors, P.T p (s.factorization p) / (geom p (s.factorization p):ℂ) :=
  P.normalized

theorem trivial (P : HeckeAction s h) (p : ℕ) : P.T p 0 = 1 := by
  rw [T,Orbit.Powers.poly]

theorem first (P : HeckeAction s h) (p : ℕ) :
    P.T p 1 = (Real.sqrt p : ℂ)*(P.alpha p+(P.alpha p)⁻¹) := by
  rw [T,Orbit.Powers.poly,firstEigen]

theorem step (P : HeckeAction s h) (p e : ℕ) :
    P.T p (e+2) = P.T p 1 * P.T p (e+1) - p * P.T p e := by
  simp only [T,Orbit.Powers.poly]

def sym (a : ℂ) : ℕ → ℂ
  | 0 => 1
  | j+1 => a*sym a j + a⁻¹^(j+1)

theorem recurrence {a : ℂ} (ha : a ≠ 0) (j : ℕ) :
    sym a (j+2) = (a+a⁻¹)*sym a (j+1)-sym a j := by
  have e : a⁻¹ * sym a (j+1) = sym a j + a⁻¹^(j+2) := by
    rw [sym, mul_add,← mul_assoc, inv_mul_cancel₀ ha,one_mul,pow_succ' _ (j+1)]
  rw [sym,add_mul,e]
  ring

theorem norm_sym {a : ℂ} (ha : ‖a‖ = 1) (j : ℕ) : ‖sym a j‖ ≤ j+1 := by
  induction j with
  | zero => simp [sym]
  | succ j ih =>
    rw [sym]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_pow,norm_inv,ha,inv_one,one_pow,one_mul,Nat.cast_succ]
    linarith

theorem coefficient (P : HeckeAction s h) {p : ℕ} (hp : p ∈ s.primeFactors) (e : ℕ) :
    P.T p e = (Real.sqrt p:ℂ)^e*sym (P.alpha p) e := by
  have ha : P.alpha p ≠ 0 := norm_ne_zero_iff.mp (by rw [P.deligne p hp]; norm_num)
  have sqp : (Real.sqrt p:ℂ)^2 = (p:ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  induction e using Nat.twoStepInduction with
  | zero => simp [P.trivial p,sym]
  | one => simp [P.first p,sym]
  | more j a b =>
    rw [P.step p j, P.first p, a, b, recurrence ha, pow_succ _ j, pow_add _ j 2, ← sqp]
    ring

theorem local_bound (P : HeckeAction s h) {p : ℕ} (hp : p ∈ s.primeFactors) (e : ℕ) :
    ‖P.T p e / (geom p e:ℂ)‖^2 ≤ primeRatio p e := by
  rw [norm_div,div_pow,Complex.norm_natCast,primeRatio]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [P.coefficient hp,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,← pow_mul,mul_comm e 2,pow_mul,
    Real.sq_sqrt (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sym (P.deligne p hp) e) _) (by positivity)

theorem bound (P : HeckeAction s h) : h^2 ≤ ratioSq s := by
  have eq : h^2 = ‖(h:ℂ)‖^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [eq,P.action,norm_prod,← Finset.prod_pow,ratioSq]
  apply Finset.prod_le_prod₀
  · exact fun _ _ => sq_nonneg _
  · exact fun _ hp => P.local_bound hp _

end HeckeAction
end Pollock
