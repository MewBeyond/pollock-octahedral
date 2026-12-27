module

public import Pollock.Moment.Local
public import Pollock.Moment.Decay

/-! First spectral moments. All constituents share the quadratic
    character. The diagonal of a Hecke counting matrix is nonnegative. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Sharp Pollock.Even

def totalFee (χ X : ℕ → ℝ) := ∑ p ∈ band, fee χ X p
def projection (χ X : ℕ → ℝ) := ∑ p ∈ band, (c p:ℝ)*z χ X p

theorem charge_projection {χ X : ℕ → ℝ}
    (he : ∀ p ∈ band, |χ p| ≤ 1) (hx : ∀ p ∈ band, |X p| ≤ 2) :
    Real.exp (-totalFee χ X) ≤ 1.07 - projection χ X := by
  apply decay
  · have a : ∀ p ∈ band, (c p:ℝ)*z χ X p ≤ (c p:ℝ)*4 := by
      intro p hp
      obtain ⟨hc,_,hr,_⟩ := cut hp
      obtain ⟨hm,hu⟩ := mult_bounds (he p hp)
      apply mul_le_mul_of_nonneg_left _ hc.le
      unfold z
      linarith only [hr,hu,mul_le_mul_of_nonneg_left (abs_le.mp (hx p hp)).2 hm]
    have u := sum_le_sum a
    rw [← sum_mul] at u
    unfold projection
    linarith only [u,sum_c]
  · let t := projection χ X
    have h : ∀ p ∈ band,
        (c p:ℝ)*z χ X p*(8*t) ≤ fee χ X p + (c p:ℝ)*(16*t^2) := by
      intro p hp
      have a := mul_nonneg (cut hp).1.le (sq_nonneg (z χ X p-4*t))
      unfold fee
      linarith only [a]
    have y := sum_le_sum h
    rw [sum_add_distrib,← sum_mul,← sum_mul] at y
    have m := mul_le_mul_of_nonneg_right sum_c (sq_nonneg t)
    change t * _ ≤ totalFee χ X + _ at y
    change 4*t^2 ≤ _
    linarith only [y,m,sq_nonneg t]

variable {d : ℕ} {f : Fin d → ℝ} {χ : ℕ → ℝ} {X : Fin d → ℕ → ℝ}

def FirstMoment (f : Fin d → ℝ) (X : Fin d → ℕ → ℝ) :=
  ∀ p ∈ band, 0 ≤ (p:ℝ)+1 + Real.sqrt p * ∑ i, f i^2 * X i p

theorem lower (h : FirstMoment f X) {p : ℕ} (hp : p ∈ band) :
    -23 ≤ ∑ i, f i^2 * X i p := by
  obtain ⟨a,b,_⟩ := member hp
  have t : 121 < (p:ℝ) := by exact_mod_cast a
  have u : (p:ℝ) < 500 := by exact_mod_cast b
  have sp : 0 < Real.sqrt p := Real.sqrt_pos_of_pos (by linarith)
  have k : (p:ℝ)+1 ≤ 23*Real.sqrt p := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  apply le_of_mul_le_mul_left _ sp
  linarith only [h p hp,k]

theorem one_prime (h : FirstMoment f X) {p : ℕ} (hp : p ∈ band) (he : |χ p| ≤ 1) :
    (b p:ℝ)/2 * (∑ i, f i^2) - 23*(c p:ℝ) ≤
      ∑ i, f i^2 * ((c p:ℝ)*z χ (X i) p) := by
  obtain ⟨hc,_,_,e⟩ := cut hp
  obtain ⟨hv,hu⟩ := mult_bounds he
  have h' : -23 ≤ mult χ p * ∑ i, f i^2 * X i p := by
    linarith only [hu,mul_le_mul_of_nonneg_left (lower h hp) hv]
  have hf : ∀ i : Fin d, f i^2 * ((c p:ℝ)*z χ (X i) p) =
      (b p:ℝ)/2 * (f i^2) + (c p:ℝ)*mult χ p*(f i^2*X i p) := by
    intro i
    rw [z,← e]
    ring
  simp_rw [hf, sum_add_distrib,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h' hc.le]

theorem average (h : FirstMoment f X) (hf : (∑ i, f i^2) ≤ 69)
    (he : ∀ p ∈ band, |χ p| ≤ 1) (hx : ∀ i p, p ∈ band → |X i p| ≤ 2) :
    (∑ i, f i^2 * Real.exp (-totalFee χ (X i))) ≤ 51 := by
  have t := sum_le_sum (fun p hp => one_prime h hp (he p hp))
  rw [sum_sub_distrib,← sum_mul,← Finset.mul_sum, sum_comm] at t
  have s := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (charge_projection he (hx i)) (sq_nonneg (f i)))
  simp only [mul_sub,projection,mul_sum,sum_sub_distrib,← sum_mul] at s
  have nonneg : 0 ≤ ∑ i, f i^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  linarith only [s,t,sum_c,hf,mul_le_mul_of_nonneg_right sum_b nonneg]

end Pollock.Moment
