module

public import Pollock.Basic

/-! Exact reachability with unbounded natural-number bit sets.
    All closed computations in this file are checked by kernel reduction. -/
@[expose] public section
namespace Pollock

def spread (b : ℕ) : ℕ → ℕ
  | 0 => b
  | j+1 => spread b j ||| (b <<< oct (j+1))

def table (j : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => spread (table j k) j

theorem spread_spec {b k : ℕ} (hb : ∀ n, b.testBit n = true → Rep k n)
    (j n : ℕ) (h : (spread b j).testBit n = true) : Rep (k+1) n := by
  induction j with
  | zero => exact (hb n h).pad
  | succ j ih =>
    simp only [spread, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨he,h⟩
    · exact ih h
    · exact ⟨j+1, n-oct (j+1), by omega, hb _ h⟩

theorem table_spec (j k n : ℕ) (h : (table j k).testBit n = true) : Rep k n := by
  induction k generalizing n with
  | zero =>
    change (2^0 : ℕ).testBit n = true at h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact h.symm
  | succ k ih => exact spread_spec ih j n h

def band (a len : ℕ) : ℕ := (2^len-1) <<< a

theorem certify (j k a len : ℕ) (h : table j k &&& band a len = band a len) :
    ∀ n, a ≤ n → n < a+len → Rep k n := by
  intro n ha hb
  have bit : (band a len).testBit n = true := by
    simp only [band, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq]
    omega
  have e := congrArg (fun t : ℕ => t.testBit n) h
  simp only [Nat.testBit_and, bit, Bool.and_true] at e
  exact table_spec j k n e

set_option maxHeartbeats 2000000 in
theorem small_five : Covers 5 11580 65535 := by
  have h := certify 46 5 11580 53956 (by decide +kernel)
  exact fun n a b => h n a (by omega)

theorem small_seven : Covers 7 0 11579 := by
  have h := certify 26 7 0 11580 (by decide +kernel)
  exact fun n a b => h n a (by omega)

theorem finite_eight : Covers 8 0 10000000000000 := by
  have g₁ := greedy small_five 164 (by decide)
  have g₂ := greedy g₁ 1224 (by decide)
  have g₃ := greedy g₂ 24754 (by decide)
  intro n _ b
  by_cases hs : n ≤ 11579
  · exact (small_seven n (Nat.zero_le _) hs).pad
  · exact g₃ n (by omega) (b.trans (by decide))

end Pollock
