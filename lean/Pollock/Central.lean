module

public import Pollock.Euler.Data

/-! Combination of the prime-power polynomial with the odd local factors.
    The external inputs are the unrounded logarithmic inequality, conductor
    formulas, and local Euler data. -/
@[expose] public section
noncomputable section
namespace Pollock.Chandee

open Finset

def atPrime (c : Coeff) (X p : ℕ) : ℝ :=
  ∑ j ∈ range 12, if p^(j+1) ≤ X then c p (j+1)*V X (p^(j+1)) (j+1) else 0

def polynomial (c : Coeff) (X : ℕ) : ℝ :=
  atPrime c X 2 + ∑ p ∈ range (X+1), if 2 < p ∧ p.Prime then atPrime c X p else 0

theorem atPrime_le {c : Coeff} {X p : ℕ} {r : ℝ} (hx : 1 < X) (hp : 0 < p)
    (h : ∀ k : ℕ, 0 < k → c p k ≤ r) : atPrime c X p ≤ r*W X p := by
  unfold W atPrime
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  split
  · exact mul_le_mul_of_nonneg_right (h _ (by omega))
      (V_nonneg hx (by positivity) (by assumption) _)
  · simp

theorem leading {c : Coeff} {p X : ℕ} (hp : 0 < p) (hx : p ≤ X) (hx' : 1 < X)
    (h : ∀ k : ℕ, 0 < k → c p k ≤ 1) :
    atPrime c X p ≤ W X p + (c p 1-1)*V X p 1 := by
  unfold W atPrime
  rw [show 12 = 11+1 by decide,sum_range_succ' _ 11,sum_range_succ' _ 11]
  simp only [zero_add,pow_one,ite_eq_left hx]
  rw [show c p 1-1 = c p 1+(-1) by ring,add_mul,neg_one_mul]
  rw [← add_assoc,add_right_comm _ (V X p 1), add_neg_cancel_right]
  refine add_le_add_left (sum_le_sum ?_) _
  intro j _
  split
  · exact mul_le_of_le_one_left (V_nonneg hx' (by positivity) (by assumption) _)
      (h _ (by omega))
  · exact le_rfl

theorem four_sum (A : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ removed A, f p = weighted A (f 3) (f 5) (f 13) (f 19) := by
  unfold removed
  rw [sum_filter]
  norm_num [sum_insert,weighted,flag]
  split_ifs <;> ring

theorem assembly {c : Coeff} {X A : ℕ} {d : ℝ} {f : ℕ → ℝ}
    (hx : 19 ≤ X) (hd : atPrime c X 2 ≤ d)
    (h : ∀ p, 2 < p → p.Prime → atPrime c X p ≤ W X p + if p ∈ removed A then f p else 0) :
    polynomial c X ≤ total X + d + ∑ p ∈ removed A, f p := by
  have sub : removed A ⊆ range (X+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le ((four_primes hp).2.2.trans hx))
  have e : (∑ p ∈ range (X+1), if 2 < p ∧ p.Prime then atPrime c X p else 0) ≤
      ∑ p ∈ range (X+1), ((if 2 < p ∧ p.Prime then W X p else 0)
        + (if p ∈ removed A then f p else 0)) := by
    refine sum_le_sum fun p _ => ?_
    split
    · rename_i he
      exact h p he.1 he.2
    · rename_i hn
      have he : p ∉ removed A := fun hp => hn ⟨(four_primes hp).1,(four_primes hp).2.1⟩
      simp [he]
  rw [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr sub] at e
  unfold polynomial total
  linarith only [hd,e]

variable {A D q : ℕ}

theorem LocalData.q_pos (B : LocalData A D q) : 0 < q := B.twoData.positive

theorem LocalData.q_le (B : LocalData A D q) (ha : 0 < A) : q ≤ 4*A :=
  Nat.le_of_dvd (by positivity) B.twoData.divides

theorem LocalData.absent (B : LocalData A D q) (p : ℕ) (h : p = 2 ∨ p ∈ removed A)
    (k : ℕ) (hk : 0 < k) : B.ct p k = 0 := by
  rcases h with rfl|h
  · exact B.wild.vanish k hk
  exact B.oddAbsent p h k hk

theorem LocalData.atTwo (B : LocalData A D q) (k : ℕ) (hk : 0 < k) :
    B.c 2 k ≤ 1/(2*Real.sqrt (2^k:ℕ)) :=
  B.twoData.std_bound k hk

theorem LocalData.localFactor (B : LocalData A D q) (p : ℕ) (hp : p ∈ removed A) :
    OddFactor p (B.c p 1) (B.b p) :=
  (B.localModel p hp).factor (four_primes hp).2.1.one_lt

def badLog (B : LocalData A D q) := ∑ p ∈ removed A, Real.log (B.b p)

theorem dyadic (B : LocalData A D q) : atPrime B.c 30 2 ≤ 0.5 := by
  refine le_trans (atPrime_le (by decide) (by decide) ?_) dyadic_sum
  intro k hk
  refine (B.atTwo k hk).trans ?_
  have e : (2:ℕ) ≤ 2^k := Nat.le_self_pow hk.ne' _
  have h : 1.4 ≤ Real.sqrt (↑(2^k:ℕ):ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    have h' : (2:ℝ) ≤ (↑(2^k:ℕ):ℝ) := by exact_mod_cast e
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem base (B : LocalData A D q) (ha : 0 < A) {v : ℝ}
    (h : v ≤ polynomial B.c 30 + conductor 30 q) :
    v + badLog B ≤ 2.07 + 0.221*L A + weighted A 1.38 1.32 1.24 1.19 := by
  have e := assembly (A := A) (f := fun p => charge p - Real.log (B.b p))
    (by decide) (dyadic B) (by
      intro p hp pr
      split
      · rename_i hm
        have a := correction (mem_filter.mp hm).1 (B.localFactor p hm) (B.basic p pr 1 (by decide))
        have b := leading pr.pos ((four_primes hm).2.2.trans (by decide : 19 ≤ 30)) (by decide) (B.basic p pr)
        linarith only [a,b]
      · simpa using atPrime_le (X := 30) (by decide) pr.pos (B.basic p pr))
  rw [sum_sub_distrib,four_sum A charge] at e
  norm_num [charge] at e
  unfold badLog
  linarith only [untwisted_part ha B.q_pos (B.q_le ha),h,e]

theorem absent_at (B : LocalData A D q) {p : ℕ} (h : p = 2 ∨ p ∈ removed A) :
    atPrime B.ct 4000 p = 0 := by
  exact sum_eq_zero (fun _ _ => by simp [B.absent p h _ (Nat.succ_pos _)])

theorem twisted (B : LocalData A D q) (hd : 0 < D) {v : ℝ}
    (h : v ≤ polynomial B.ct 4000 + conductor 4000 B.qt) :
    v ≤ 9.52 + 0.181*L D - weighted A 1.24 0.77 0.35 0.25 := by
  have e := assembly (A := A) (f := fun p => -saving p) (by decide)
    (absent_at B (Or.inl rfl)).le (by
      intro p hp pr
      split
      · rename_i hm
        rw [absent_at B (Or.inr hm)]
        exact sub_nonneg.mpr (savings p (mem_filter.mp hm).1)
      · simpa using atPrime_le (X := 4000) (by decide) pr.pos (B.twist p pr))
  rw [sum_neg_distrib,four_sum A saving] at e
  norm_num [saving] at e
  linarith only [twisted_part hd B.qt_pos B.qt_le,h,e]

end Pollock.Chandee
