module

public import Pollock.Periods
public import Pollock.Sharp.Inert
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The only counting input is a specialization of the explicit prime ideal
    theorem of Grenié and Molteni to the rational and quadratic fields.
    We keep the discriminant of the cubic separate from the field conductor. -/
@[expose] public section
noncomputable section
namespace Pollock.Sharp
open Finset

def primes (x y : ℝ) : Finset ℕ :=
  (range (⌊y⌋₊+1)).filter fun p => p.Prime ∧ x < p ∧ (p:ℝ) ≤ y

def splitSet (d : ℕ) (x y : ℝ) : Finset ℕ := by
  classical
  exact (primes x y).filter fun p => ¬ p ∣ d ∧ IsSquare (-(d:ZMod p))

def GM (y : ℝ) (D n : ℕ) :=
  Real.sqrt y * ((1/(2*Real.pi)+5.8/Real.log y)*L D +
    (1/(8*Real.pi)+3/Real.log y)*n*Real.log y + 0.3 + 13.3/Real.log y)

/-- Corollary 1.4, dropping the negative terms with log log y. The field
    discriminant divides 4d. Split primes give two degree-one ideals each.
    The common main term M is the integral of the reciprocal logarithm. -/
def GrenieMolteni : Prop :=
  (∀ {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d), CriticalLine χ.LFunction) →
    ∀ (d : ℕ), 0 < d → ∀ (x y : ℝ), 100 ≤ x → x ≤ y → ∃ M : ℝ,
      (y-x)/Real.log y ≤ M ∧
      M - GM y 1 1 ≤ ((primes x y).card:ℝ) ∧
      2*((splitSet d x y).card:ℝ) ≤ M + GM y (4*d) 2

theorem log_scale {y : ℝ} (hy : 10^13 ≤ y) :
    20 ≤ Real.log y ∧ 1000 * (Real.log y)^2 ≤ Real.sqrt y := by
  let a : ℝ := 10^13
  have ha : 0 < a := by unfold a; positivity
  have he : 1 ≤ y/a := (one_le_div ha).mpr hy
  have lt : 0 < y := ha.trans_le hy
  have low : 20 ≤ Real.log a := by
    have h := lowLog (x := 10) (y := 1) (k := 2) (n := 1)
      (by decide) (by decide) (by decide +kernel)
    norm_num [L] at h
    unfold a
    rw [Real.log_pow]
    norm_num
    linarith
  have upp : Real.log a ≤ 30 := by
    have h := highLog (x := 10) (y := 1) (k := 461) (n := 200)
      (by decide) (by decide) (by decide +kernel)
    norm_num [L] at h
    unfold a
    rw [Real.log_pow]
    norm_num
    linarith
  have hy' : 20 ≤ Real.log y := low.trans (Real.log_le_log ha hy)
  refine ⟨hy',?_⟩
  let t := Real.sqrt (Real.sqrt (y/a))
  have ht : 1 ≤ t := by
    simpa [t] using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt he)
  have hu : Real.log y ≤ 30*t := by
    have e := Real.log_le_sub_one_of_pos (show 0 < t by linarith)
    change Real.log (Real.sqrt (Real.sqrt (y/a))) ≤ t-1 at e
    rw [Real.log_sqrt (by positivity),Real.log_sqrt (by positivity),
      Real.log_div lt.ne' ha.ne'] at e
    change (Real.log y-Real.log a)/2/2 ≤ t-1 at e
    linear_combination 4*e + upp + 26*ht
  have hr : t^2*Real.sqrt a = Real.sqrt y := by
    unfold t
    rw [Real.sq_sqrt (by positivity),Real.sqrt_div lt.le,
      div_mul_cancel₀ _ (Real.sqrt_pos_of_pos ha).ne']
  have hl : 900000 ≤ Real.sqrt a := by
    rw [Real.le_sqrt (by norm_num) ha.le]
    unfold a
    norm_num
  have hh := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log y) hu 2
  linarith only [hh,hr,mul_le_mul_of_nonneg_left hl (sq_nonneg t)]

theorem gm_bound {y : ℝ} {D n : ℕ} (hy : 10^13 ≤ y) (hd : 0 < D)
    (hs : (D:ℝ) ≤ y^7) (hn : n ≤ 2) : GM y D n ≤ Real.sqrt y * (4*Real.log y) := by
  have hl := (log_scale hy).1
  have l : 0 < Real.log y := by linarith
  have h : L D ≤ 7*Real.log y := by
    have b := Real.log_le_log (by positivity : 0 < (D:ℝ)) hs
    rw [Real.log_pow] at b
    norm_num [L] at *
    exact b
  have a : 1/(2*Real.pi)+5.8/Real.log y ≤ 0.5 := by
    have h₁ : 1/(2*Real.pi) ≤ 1/6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Real.pi_gt_three]
    have h₂ : 5.8/Real.log y ≤ 0.3 := by rw [div_le_iff₀ l]; linarith
    linarith
  have b : 1/(8*Real.pi)+3/Real.log y ≤ 0.2 := by
    have h₁ : 1/(8*Real.pi) ≤ 1/20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Real.pi_gt_three]
    have h₂ : 3/Real.log y ≤ 0.15 := by rw [div_le_iff₀ l]; linarith
    linarith
  have c : 13.3/Real.log y ≤ 1 := by rw [div_le_iff₀ l]; linarith
  have e : (n:ℝ) ≤ 2 := by exact_mod_cast hn
  unfold GM
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have g := mul_le_mul a h (Lnonneg hd) (by norm_num)
  have f := mul_le_mul_of_nonneg_right (mul_le_mul b e (by positivity) (by norm_num)) l.le
  linarith

theorem bad_count (d : ℕ) (hd : 0 < d) (x y : ℝ) (hx : 10^13 ≤ x)
    (hs : (d:ℝ) ≤ x^7) :
    ((primes x y).filter (fun p => p ∣ d)).card ≤ 7 := by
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

end Pollock.Sharp
