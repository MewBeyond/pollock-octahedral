module

public import Pollock.Strict
public import Pollock.Finite
public import Mathlib.Data.Finset.Card

/-! The distinction between at most seven terms and exactly seven positive
    terms. The list of small exceptions is checked in both directions. -/
@[expose] public section
namespace Pollock.Strict

theorem forget {k n : ℕ} (h : Sum k n) : Rep k n := by
  obtain ⟨f,_,e⟩ := h
  exact (rep_iff k n).mpr ⟨f,e⟩

theorem uncons {k n : ℕ} (h : Sum (k+1) n) :
    ∃ i r, n = oct (i+1)+r ∧ Sum k r := by
  obtain ⟨f,hp,hf⟩ := h
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero (hp 0).ne'
  rw [Fin.sum_univ_succ,e] at hf
  exact ⟨i,_,hf,fun j => f j.succ,fun j => hp _,rfl⟩

def spreadPos (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => spreadPos v j ||| (v <<< oct (j+1))

def tablePos (j : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => spreadPos (tablePos j k) j

theorem shifts (v n j : ℕ) : (spreadPos v j).testBit n = true ↔
    ∃ i r, i < j ∧ n = oct (i+1)+r ∧ v.testBit r = true := by
  induction j with
  | zero => simp [spreadPos]
  | succ j ih =>
    simp only [spreadPos,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (⟨i,r,e,k,h⟩|⟨e,g⟩)
      · exact ⟨i,r,by omega,k,h⟩
      · exact ⟨j,_,by omega,by omega,g⟩
    · rintro ⟨i,r,e,k,h⟩
      by_cases he : i < j
      · exact Or.inl ⟨i,r,he,k,h⟩
      rw [show i = j by omega] at k
      exact Or.inr ⟨by omega,by rwa [show n-oct (j+1) = r by omega]⟩

theorem positive_exact (k j n : ℕ) (hu : n < oct (j+1)) :
    (tablePos j k).testBit n = true ↔ Sum k n := by
  induction k generalizing n with
  | zero =>
    change (2^0:ℕ).testBit n = true ↔ _
    rw [Nat.testBit_two_pow,decide_eq_true_eq]
    simp [Sum,eq_comm]
  | succ k ih =>
    rw [tablePos,shifts]
    constructor
    · rintro ⟨i,r,_,e,hr⟩
      rw [e]
      exact add ((ih r (by omega)).mp hr) i
    · intro h
      obtain ⟨i,r,e,hr⟩ := uncons h
      have hi : i < j := by
        by_contra! ha
        have a : oct (j+1) ≤ oct (i+1) := by
          have mono : Monotone oct := by
            apply monotone_nat_of_le_succ
            intro a
            rw [oct_succ]
            omega
          exact mono (by omega)
        omega
      exact ⟨i,r,hi,e,(ih r (by omega)).mpr hr⟩

theorem interval (k j a b : ℕ) (h : b < oct (j+1))
    (e : tablePos j k &&& band a (b+1-a) = band a (b+1-a)) : Range k a b := by
  intro n hn hu
  have bit : (band a (b+1-a)).testBit n = true := by
    simp only [band,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true,decide_eq_true_eq]
    omega
  have t := congrArg (fun s : ℕ => s.testBit n) e
  simp only [Nat.testBit_and,bit,Bool.and_true] at t
  exact (positive_exact k j n (hu.trans_lt h)).mp t

def exceptions : Finset ℕ :=
  {1,2,3,4,5,6,8,9,10,11,13,14,15,16,18,19,20,21,23,24,26,28,
   29,31,33,34,36,38,39,41,44,46,47,49,51,52,54,56,57,59,62,64,
   67,69,72,74,77,82,85,87,90,92,95,99,100,105,110,112,117,123,
   125,128,130,135,138,143,148,153,161,166,171,174,176,178,191,
   196,201,204,209,212,214,217,219,244,250}

set_option maxRecDepth 4096 in
theorem exception_list : exceptions.card = 85 ∧ 250 ∈ exceptions ∧
    ∀ n ∈ exceptions, 1 ≤ n ∧ n ≤ 250 := by decide +kernel

set_option maxRecDepth 4096 in
theorem initial_iff {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 250) :
    ¬ Sum 7 n ↔ n ∈ exceptions := by
  have h : ∀ i : Fin 251, 1 ≤ i.val →
      ((tablePos 7 7).testBit i.val ≠ true ↔ i.val ∈ exceptions) := by decide +kernel
  rw [← positive_exact 7 7 n (hi.trans_lt (by decide))]
  exact h ⟨n,by omega⟩ lo

set_option maxHeartbeats 4000000 in
theorem initial : Range 7 251 65285686 := by
  have u := interval 7 13 251 1509 (by decide) (by decide +kernel)
  have v := interval 6 90 1509 500000 (by decide) (by decide +kernel)
  have w := greedy v 499 (by decide) (by decide)
  intro n hn hu
  rcases le_or_gt n 1509 with h|h
  · exact u n hn h
  · exact w n h (hu.trans (by decide))

theorem positive_seven {x i j l : ℕ} (h : Range 4 65285684 x)
    (p : 0 < i ∧ 0 < j ∧ 0 < l)
    (a : 2*i*(i-1)+65285684 ≤ x)
    (b : 2*j*(j-1)+65285685 ≤ x+oct i)
    (c : 2*l*(l-1)+65285686 ≤ x+oct i+oct j) :
    Range 7 251 (x+oct i+oct j+oct l) := by
  exact join _ _ _ _ initial (greedy (greedy (greedy h i p.1 a) j p.2.1 b) l p.2.2 c)

theorem characterize {u : ℕ} (h : Range 7 251 u) (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ u) :
    ¬ Sum 7 n ↔ n ∈ exceptions := by
  by_cases he : n ≤ 250
  · exact initial_iff hn he
  · exact iff_of_false (not_not.mpr (h n (by omega) hu))
      (fun e => he (exception_list.2.2 n e).2)

theorem at_most {u : ℕ} (h : Range 7 251 u) (n : ℕ) (hu : n ≤ u) :
    ∃ f : Fin 7 → ℕ, n = ∑ i, oct (f i) := by
  rcases le_or_gt n 250 with he|he
  · exact (rep_iff 7 n).mp (small_seven n (by omega) (by omega))
  · exact (rep_iff 7 n).mp (forget (h n he hu))

end Pollock.Strict
