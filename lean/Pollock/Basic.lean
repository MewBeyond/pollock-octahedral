module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.BigOperators.Fin

/-! Octahedral numbers, padded representations, and interval extension. -/

@[expose] public section

namespace Pollock

def raw (x : ℕ) : ℕ := 2*x^3+x
def oct (x : ℕ) : ℕ := raw x / 3
def tri (x : ℕ) : ℕ := x*(x+1)/2

@[simp] theorem oct_zero : oct 0 = 0 := by rfl

theorem triple (n : ℕ) : 3 * oct n = raw n := by
  apply Nat.mul_div_cancel'
  induction n with
  | zero => exact dvd_zero _
  | succ n ih =>
    have h : raw (n+1) = raw n + 3*(2*n*(n+1)+1) := by unfold raw; ring
    rw [h]
    exact dvd_add ih (dvd_mul_right _ _)

theorem doubleTri (x : ℕ) : 2 * tri x = x*(x+1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd x with ⟨k,h⟩ | ⟨k,h⟩
  · exact ⟨k*(x+1), by rw [h]; ring⟩
  · exact ⟨x*(k+1), by rw [h]; ring⟩

theorem oct_succ (n : ℕ) : oct (n+1) = oct n + (2*n*(n+1)+1) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  rw [Nat.mul_add, triple, triple]
  unfold raw
  ring

theorem oct_mod_four (n : ℕ) : oct n ≡ n [MOD 4] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [oct_succ, Nat.mul_assoc, ← doubleTri, ← Nat.mul_assoc, show 2*2 = 4 from rfl]
    exact ih.add (by simp [Nat.ModEq])

theorem raw_congr {a b m : ℕ} (h : a ≡ b [MOD m]) : raw a ≡ raw b [MOD m] :=
  ((h.pow 3).mul_left 2).add h

/-- Zero indices pad a sum to the indicated length. -/
def Rep : ℕ → ℕ → Prop
  | 0, n => n = 0
  | k+1, n => ∃ i r, n = oct i + r ∧ Rep k r

theorem Rep.add {k n : ℕ} (h : Rep k n) (i : ℕ) : Rep (k+1) (oct i + n) :=
  ⟨i, n, rfl, h⟩

theorem Rep.pad {k n : ℕ} (h : Rep k n) : Rep (k+1) n := by
  simpa using h.add 0

theorem rep_iff (k n : ℕ) : Rep k n ↔ ∃ f : Fin k → ℕ, n = ∑ i, oct (f i) := by
  induction k generalizing n with
  | zero =>
    simp [Rep]
  | succ k ih =>
    constructor
    · rintro ⟨i,r,h,hr⟩
      obtain ⟨f,hf⟩ := (ih r).mp hr
      exact ⟨Fin.cons i f, by simp [Fin.sum_univ_succ, h, hf]⟩
    · rintro ⟨f,h⟩
      rw [Fin.sum_univ_succ] at h
      exact ⟨f 0, _, h, (ih _).mpr ⟨fun j => f j.succ, rfl⟩⟩

def Covers (k a b : ℕ) := ∀ n : ℕ, a ≤ n → n ≤ b → Rep k n

/-- Adjacent translates meet or touch as long as the last gap fits. -/
theorem greedy {a b k : ℕ} (h : Covers k a b) (j : ℕ)
    (fit : 2*j*(j-1)+a ≤ b) : Covers (k+1) a (b+oct j) := by
  induction j with
  | zero =>
    intro n ha hb
    rw [oct_zero, Nat.add_zero] at hb
    exact (h n ha hb).pad
  | succ j ih =>
    rw [Nat.add_sub_cancel] at fit
    have hs : 2*j*(j-1)+a ≤ b := by
      have he := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_succ j)) (Nat.sub_le j 1)
      exact (Nat.add_le_add_right he _).trans fit
    intro n ha hb
    by_cases hle : n ≤ b+oct j
    · exact ih hs n ha hle
    have hn : oct (j+1) + a ≤ n := by
      rw [oct_succ, show 2*j*(j+1) = 2*(j+1)*j by ring]
      omega
    have e : n = oct (j+1) + (n-oct (j+1)) := by omega
    exact ⟨j+1, _, e, h _ (by omega) (by omega)⟩

end Pollock
