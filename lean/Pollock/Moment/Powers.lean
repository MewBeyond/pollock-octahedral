module

public import Pollock.Moment.Size

/-! Discriminant primes and prime powers of exponent at least three.
    Their combined contribution is less than two. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Sharp Pollock.Even

namespace Tent

variable {x t : ℝ} {d : ℕ} (P : Support d x)

theorem crude {p : ℕ} (hp : p ∈ P.S) (hx : 0 < x) :
    summand P p * Real.sqrt x ≤ 2*L p := by
  have a := P.quadratic p hp
  have e : |P.χ p ^ P.k p| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) a
  have l := Lnonneg (P.prime p hp).pos
  have w : weight (L (p ^ P.k p)-center x) ≤ 1 := by
    unfold weight
    exact max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) hpos.le))
  obtain ⟨lo,hi⟩ := abs_le.mp e
  have u : L p*(1-P.χ p ^ P.k p)*weight (L (p^P.k p)-center x) ≤ 2 * L p := by
    have s := mul_le_of_le_one_right (mul_nonneg l (sub_nonneg.mpr hi)) w
    linarith only [s,mul_le_mul_of_nonneg_left lo l]
  have g := Real.sqrt_le_sqrt (P.interval p hp).1.le
  have y := lt_of_lt_of_le (Real.sqrt_pos_of_pos hx) g
  rw [summand,div_mul_eq_mul_div,div_le_iff₀ y]
  exact (mul_le_mul_of_nonneg_right u (Real.sqrt_nonneg _)).trans
    (mul_le_mul_of_nonneg_left g (by positivity))

theorem ramified_sum (hd : 0 < d) :
    (∑ p ∈ P.S with p ∣ d, L p) ≤ L d := by
  let T := P.S.filter fun p => p ∣ d
  have sub : T ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨v,w⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨P.prime p v,w,hd.ne'⟩
  have pos : ∀ p ∈ T, 0 < p := fun _ hp => (Nat.prime_of_mem_primeFactors (sub hp)).pos
  have bound : (∏ p ∈ T, p) ≤ d := by
    apply le_trans _ (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d))
    exact prod_le_prod_of_subset_of_one_le sub (fun _ hp _ =>
      (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  have a := Lmono (prod_pos pos) bound
  unfold L at a
  rw [Nat.cast_prod,Real.log_prod (fun i hi => by exact_mod_cast (pos i hi).ne')] at a
  exact a

def smallSet (t : ℝ) := P.S.filter fun (p : ℕ) => (p:ℝ) ≤ 790*t^2

theorem small_count (t : ℝ) : ((smallSet P t).card:ℝ) ≤ 790*t^2 := by
  have sub : smallSet P t ⊆ Icc 1 ⌊790*t^2⌋₊ := by
    intro p hp
    obtain ⟨v,w⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(P.prime p v).one_lt.le,Nat.le_floor w⟩
  have e := card_le_card sub
  rw [Nat.card_Icc,Nat.add_sub_cancel] at e
  exact (Nat.cast_le.mpr e).trans (Nat.floor_le (by positivity))

theorem small_sum (s : Size x t) :
    (∑ p ∈ smallSet P t, L p) ≤ (790*t^2)*(21*t) := by
  have bound : ∀ p ∈ smallSet P t, L p ≤ 21*t := by
    intro p hp
    have h := (mem_filter.mp hp).1
    have a : (1:ℝ) ≤ p := by exact_mod_cast (P.prime p h).one_lt.le
    have b := pow_le_pow_right₀ a (show 1 ≤ P.k p from P.exp_pos p h)
    rw [pow_one] at b
    exact (Real.log_le_log (by linarith) (b.trans (P.interval p h).2)).trans s.top
  have e := sum_le_card_nsmul _ _ _ bound
  rw [nsmul_eq_mul] at e
  exact e.trans (mul_le_mul_of_nonneg_right (small_count P t) (by linarith [s.pos]))

theorem small (hd : 0 < d) (s : Size x t) (hs : L (4*d) ≤ 29 + 6*Real.log x)
    (bad : ∀ p : ℕ, Nat.Prime p → x < p → (p:ℝ) ≤ 1.017*x → IsSquare (-(d:ZMod p))) :
    series P ≤ 2 := by
  have hx : 0 < x := by linarith [s.base]
  have h (p : ℕ) (hp : p ∈ P.S) : summand P p * Real.sqrt x ≤
      (if p ∣ d then 2*L p else 0) + (if (p:ℝ) ≤ 790*t^2 then 2*L p else 0) := by
    have pp := P.prime p hp
    have ep := P.exp_pos p hp
    have lp := Lnonneg pp.pos
    have g := crude P hp hx
    split_ifs with dv sh sh
    · linarith only [g,lp]
    · linarith only [g]
    · linarith only [g]
    have hh : 2 < p := by
      have tt := one_le_pow₀ s.pos (n := 2)
      exact_mod_cast (show (2:ℝ) < p by linarith)
    have h₁ := (P.interval p hp).1
    have h₂ := (P.interval p hp).2
    have hn : P.k p < 3 := by
      by_contra! h
      have pr : (1:ℝ) ≤ p := by exact_mod_cast pp.one_lt.le
      have z := (pow_le_pow_right₀ pr h).trans (h₂.trans s.cube)
      exact sh ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp z)
    have hu : P.χ p ^ P.k p = 1 := by
      have q : P.k p = 1 ∨ P.k p = 2 := by omega
      rcases q with k|k
      · rw [k,pow_one] at h₁ h₂ ⊢
        have hy := h₂.trans (mul_le_mul_of_nonneg_left width hx.le)
        rw [mul_comm x] at hy
        exact P.split p hp hh dv (bad p pp h₁ hy)
      · rw [k]
        exact P.unit p hp hh dv
    simp only [summand,hu,sub_self,mul_zero,zero_mul,zero_div,add_zero,le_refl]
  have v := sum_le_sum h
  rw [← sum_mul,sum_add_distrib,← sum_filter,← sum_filter,← Finset.mul_sum,← Finset.mul_sum] at v
  have b := small_sum P s
  unfold smallSet at b
  have u := (ramified_sum P hd).trans ((Lmono hd (show d ≤ 4*d by omega)).trans (s.bound hs))
  rw [series,← mul_le_mul_iff_left₀ (Real.sqrt_pos_of_pos hx)]
  linarith only [v,u,b,s.root,s.t3,s.pos]

end Tent

end Pollock.Moment
