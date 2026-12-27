module

public import Pollock.Sharp.Ideal

/-! Retain both log-log corrections in the prime ideal estimate. -/
@[expose] public section
noncomputable section
namespace Pollock.Even
open Finset Sharp

def err (y : ℝ) (D n : ℕ) :=
  Real.sqrt y * ((1/(2*Real.pi)+(5.8-Real.log (Real.log y)/Real.pi)/Real.log y)*L D +
    (Real.log y/(8*Real.pi)+3-Real.log (Real.log y)/(2*Real.pi))*n + 0.3 + 13.3/Real.log y)

/-- Grenié–Molteni, Corollary 1.4, for the rational and quadratic fields.
    The principal discriminant bound is 4d. -/
def PrimeIdeal : Prop :=
  (∀ {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d), CriticalLine χ.LFunction) →
    ∀ (d : ℕ), 0 < d → ∀ (x y : ℝ), 100 ≤ x → x ≤ y → ∃ M : ℝ,
      (y-x)/Real.log y ≤ M ∧
      M - err y 1 1 ≤ ((primes x y).card:ℝ) ∧
      2*((splitSet d x y).card:ℝ) ≤ M + err y (4*d) 2

theorem log_scale {y : ℝ} (hy : 6400000000 ≤ y) :
    22.5 ≤ Real.log y ∧ 156 * (Real.log y)^2 ≤ Real.sqrt y := by
  let a : ℝ := 6400000000
  have ha : 0 < a := by unfold a; positivity
  have he : 1 ≤ y/a := (one_le_div ha).mpr hy
  have lt : 0 < y := ha.trans_le hy
  have low : 22.5 ≤ Real.log a := by
    have h := lowLog (x := 6400000000) (y := 1) (k := 225) (n := 10)
      (by decide) (by decide) (by decide +kernel)
    norm_num [L] at h
    unfold a
    linarith
  have upp : Real.log a ≤ 22.6 := by
    have h := highLog (x := 6400000000) (y := 1) (k := 226) (n := 10)
      (by decide) (by decide) (by decide +kernel)
    norm_num [L] at h
    unfold a
    linarith
  have hy' : 22.5 ≤ Real.log y := low.trans (Real.log_le_log ha hy)
  refine ⟨hy',?_⟩
  let t := Real.sqrt (Real.sqrt (y/a))
  have ht : 1 ≤ t := by
    simpa [t] using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt he)
  have hu : Real.log y ≤ 22.6*t := by
    have e := Real.log_le_sub_one_of_pos (show 0 < t by linarith)
    change Real.log (Real.sqrt (Real.sqrt (y/a))) ≤ t-1 at e
    rw [Real.log_sqrt (by positivity),Real.log_sqrt (by positivity),
      Real.log_div lt.ne' ha.ne'] at e
    change (Real.log y-Real.log a)/2/2 ≤ t-1 at e
    linear_combination 4*e + upp + 18.6*ht
  have hr : t^2*Real.sqrt a = Real.sqrt y := by
    unfold t
    rw [Real.sq_sqrt (by positivity),Real.sqrt_div lt.le,
      div_mul_cancel₀ _ (Real.sqrt_pos_of_pos ha).ne']
  have hl : 80000 ≤ Real.sqrt a := by
    rw [Real.le_sqrt (by norm_num) ha.le]
    unfold a
    norm_num
  have hh := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log y) hu 2
  linarith only [hh,hr,sq_nonneg t,mul_le_mul_of_nonneg_left hl (sq_nonneg t)]

theorem combined {y : ℝ} {D : ℕ} (hy : 6400000000 ≤ y) (hd : 0 < D)
    (hl : L D ≤ 7.3*Real.log y) :
    2*err y 1 1 + err y D 2 ≤ 3.48 * Real.sqrt y * Real.log y := by
  have h := (log_scale hy).1
  have lp : 0 < Real.log y := by linarith
  have hv : 3 ≤ Real.log (Real.log y) := by
    have l := Chandee.log_lo (x := 45) (y := 2) (k := 3) (d := 1)
      (by decide) (by decide) (by decide) (by decide +kernel)
    norm_num at l
    exact l.trans (Real.log_le_log (by norm_num) (by linarith))
  have ho : 0.95 ≤ Real.log (Real.log y)/Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d4]
  have ho' : 0.475 ≤ Real.log (Real.log y)/(2*Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_d4]
  have a : 1/(2*Real.pi) + (5.8-Real.log (Real.log y)/Real.pi)/Real.log y ≤ 0.376 := by
    have f : 1/(2*Real.pi) ≤ 0.16 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [Real.pi_gt_d4]
    have g : (5.8-Real.log (Real.log y)/Real.pi)/Real.log y ≤ 0.216 := by
      rw [div_le_iff₀ lp]
      linarith
    linarith
  have b : Real.log y/(8*Real.pi) ≤ 0.04*Real.log y := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left Real.pi_gt_d4.le lp.le,lp]
  have c : 13.3/Real.log y ≤ 0.6 := by rw [div_le_iff₀ lp]; linarith
  have v := mul_le_mul a hl (Lnonneg hd) (by norm_num)
  unfold err
  rw [show L 1 = 0 by norm_num [L], ← mul_assoc 2, mul_comm (2:ℝ) (Real.sqrt y),
    mul_assoc, ← mul_add, mul_comm (3.48:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  push_cast
  linarith only [h,v,b,c,ho']

theorem bad_count (d : ℕ) (hd : 0 < d) (x y : ℝ) (hx : 6400000000 ≤ x)
    (hs : (d:ℝ) ≤ x^8) :
    ((primes x y).filter (fun p => p ∣ d)).card ≤ 8 := by
  let S := (primes x y).filter (fun p => p ∣ d)
  have sub : S ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp h).2.1,hp,hd.ne'⟩
  have a : (∏ p ∈ S, p) ≤ d := by
    refine le_trans ?_ (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d))
    exact prod_le_prod_of_subset_of_one_le sub (fun _ h _ => (Nat.prime_of_mem_primeFactors h).one_lt.le)
  have xp : 1 < x := by linarith
  have b : x^S.card ≤ (d:ℝ) := by
    rw [← prod_const]
    apply le_trans _ (Nat.cast_le (α := ℝ) |>.mpr a)
    rw [Nat.cast_prod]
    apply prod_le_prod₀ (by intros; linarith)
    intro p hp
    exact (mem_filter.mp (mem_filter.mp hp).1).2.2.1.le
  exact (pow_le_pow_iff_right₀ xp).mp (b.trans hs)

end Pollock.Even
