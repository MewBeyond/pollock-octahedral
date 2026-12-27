module

public import Pollock.Hecke
public import Pollock.Weights.Based
public import Pollock.Frame
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Probability normalization, the Deligne multiplier and the constant in
    the global toric formula. No modular-form coefficient is tabulated. -/
@[expose] public section
noncomputable section
namespace Pollock

/-- A projective order-four matrix has trace squared twice its determinant.
    Up to a scalar its determinant has valuation zero or one. In the first
    case it fixes both vertices of a stabilized edge and reduces to an
    upper triangular matrix. In the second the trace equation gives 2v = 1. -/
def OrderFourReduction : Prop :=
  (∃ v : ℤ, 2*v = 1) ∨
  ∃ a b : ZMod 19, a*b ≠ 0 ∧ (a+b)^2 = 2*(a*b)

theorem no_quarter_turn : ¬ OrderFourReduction := by
  have e : ∀ a b : ZMod 19, a*b ≠ 0 → a^2+b^2 ≠ 0 := by decide +kernel
  rintro (⟨v,h⟩|⟨a,b,hab,t⟩)
  · omega
  · exact e a b hab (by linear_combination t)

structure Mass (A d : ℕ) (f : Fin d → ℝ) where
  μ : Fin (d+1) → ℝ
  stab : Fin (d+1) → ℕ
  transport : Stabilizer.Transport A 3 d stab μ
  edges : Weights.Scene transport
  frame : Orbit.Frame μ f

namespace Mass
variable {A d : ℕ} {f : Fin d → ℝ}

theorem positive (M : Mass A d f) (x : Fin (d+1)) : 0 < M.μ x :=
  M.transport.positive x

theorem total (M : Mass A d f) : ∑ x, M.μ x = 1 := M.transport.total (by decide)

theorem atom (M : Mass A d f) (x : Fin (d+1)) :
    H A * M.μ x * (2^flag A 19 * M.stab x : ℕ) = 8 := by
  have h := M.transport.atom x
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

theorem stabilizer (M : Mass A d f) (ha : A ∣ 3705) (x : Fin (d+1)) :
    2^flag A 19 * M.stab x ≤ 8 := Weights.with_line M.edges ha x

theorem lower (M : Mass A d f) (ha : A ∣ 3705) (x : Fin (d+1)) : 1 ≤ H A*M.μ x := by
  have hst : (↑(2^flag A 19 * M.stab x:ℕ):ℝ) ≤ 8 := by exact_mod_cast M.stabilizer ha x
  have e := mul_le_mul_of_nonneg_left hst (mul_nonneg (Nat.cast_nonneg (H A)) (M.positive x).le)
  rw [M.atom x] at e
  linarith only [e]

theorem classes (M : Mass A d f) (ha : A ∣ 3705) : d+1 ≤ H A := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => lower M ha x)
  rw [← Finset.mul_sum,M.total,mul_one,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  exact_mod_cast hs

theorem bessel (M : Mass A d f) (ha : A ∣ 3705) : ∑ i, f i ^ 2 ≤ (H A:ℝ) := by
  apply le_of_mul_le_mul_left _ (M.positive 0)
  linarith only [M.frame.complete,lower M ha 0,M.positive 0]

end Mass

def primeRatio (p j : ℕ) : ℝ := (j+1:ℝ)^2 * (p:ℝ)^j / (geom p j:ℝ)^2

def ratioSq (s : ℕ) : ℝ := ∏ p ∈ s.primeFactors, primeRatio p (s.factorization p)

theorem primeRatio_pos {p : ℕ} (hp : 0 < p) (j : ℕ) : 0 < primeRatio p j := by
  have g := geom_pos p j
  unfold primeRatio
  positivity

theorem primeRatio_log {p : ℕ} (hp : 0 < p) (j : ℕ) :
    Real.log (primeRatio p j) = loss p j - j*L p := by
  have g := geom_pos p j
  unfold primeRatio loss L
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  ring

theorem ratio_log {s : ℕ} (hs : 0 < s) : Real.log (ratioSq s) = heckeLoss s - L s := by
  have logsum : L s = ∑ p ∈ s.primeFactors, (s.factorization p:ℝ)*L p := by
    conv => lhs; rw [Nat.prod_primeFactors_pow_factorization hs.ne']
    unfold L
    rw [Nat.cast_prod, Real.log_prod]
    · simp [Nat.cast_pow, Real.log_pow]
    · intro p hp
      have pp := (Nat.prime_of_mem_primeFactors hp).pos
      positivity
  unfold ratioSq heckeLoss
  rw [Real.log_prod,logsum,← Finset.sum_sub_distrib]
  · exact Finset.sum_congr rfl fun _ hp => primeRatio_log (Nat.prime_of_mem_primeFactors hp).pos _
  · exact fun _ hp => (primeRatio_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne'

theorem multiplier {s : ℕ} (hs : 0 < s) {v : ℝ} (hv : v ≠ 0) (hd : v^2 ≤ ratioSq s) :
    Real.log (v^2) ≤ heckeLoss s - L s :=
  (Real.log_le_log (by positivity) hd).trans_eq (ratio_log hs)

theorem arch : Real.log (Real.pi^3/12) ≤ 0.95 := by
  have hi := highLog (x := 2585) (y := 1000) (k := 95) (n := 100)
    (by decide) (by decide) (by decide +kernel)
  unfold L at hi
  push_cast at hi
  rw [← Real.log_div (by norm_num) (by norm_num)] at hi
  have e := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 3
  exact (Real.log_le_log (by positivity)
    (show Real.pi^3/12 ≤ 2585/1000 by linarith)).trans (by linarith)

/-- The global normalization after cancellation of the archimedean factors.
    Here T is the positive product over the finite places, excluding the
    discriminant. The torus has mass 2L(1,η)/π and the ambient mass is 2. -/
theorem toric_normalization {D d t c e r : ℝ}
    (hd : 0 < d) (he : 0 < e) (hD : 0 < D)
    (h : ((2*e/Real.pi)*r)^2/2 = (Real.pi^2/6)/Real.pi * c/d * t/Real.sqrt D) :
    r^2 = Real.pi^3/12 / Real.sqrt D * t * c / d / e^2 := by
  have hs := Real.sqrt_pos_of_pos hD
  field_simp at h ⊢
  linarith

end Pollock
