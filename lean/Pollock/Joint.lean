module

public import Pollock.JointLocal

/-! Finite disjoint accounting for the central values, finite period
    multipliers and inverse adjoint value. -/
@[expose] public section
noncomputable section
namespace Pollock.Chandee

open Finset

def retained := insert 2 (insert 4 primes)

theorem removed_subset (A : ℕ) : removed A ⊆ primes := by
  intro p h
  obtain ⟨a,b,c⟩ := four_primes h
  exact mem_primes.mpr ⟨by omega,a,b⟩

theorem partition (A : ℕ) (c : ℕ → ℝ) :
    ∑ n ∈ retained, Edge.gain c n =
      Edge.gain c 2 + Edge.gain c 4 + ∑ p ∈ removed A, Edge.gain c p +
        ∑ p ∈ primes \ removed A, Edge.gain c p := by
  have h₂ : 2 ∉ primes := by rw [mem_primes]; decide
  have h₄ : 4 ∉ primes := by rw [mem_primes]; decide
  rw [retained,sum_insert (by simp [h₂]),sum_insert h₄,
    ← sum_sdiff (removed_subset A) (f := Edge.gain c)]
  ring

variable {A D q : ℕ} {B : LocalData A D q} {τ : DyadicType} {c : ℕ → ℝ}

theorem base_joint (Hc : Compatible B τ c) (ha : 0 < A) {v : ℝ}
    (h : v ≤ polynomial B.c 30 + conductor 30 q) :
    v + badLog B - Edge.gain c 2 - Edge.gain c 4 - ∑ p ∈ removed A, Edge.gain c p ≤
      2.07 - 0.70 + 0.221*L A + weighted A 0.38 0.65 0.96 1 := by
  have e := assembly (A := A) (f := fun p =>
    jointCharge p - Real.log (B.b p) + Edge.gain c p)
    (X := 30) (by decide) (le_refl (atPrime B.c 30 2)) (by
      intro p hp pr
      split
      · rename_i hm
        have b := leading pr.pos ((four_primes hm).2.2.trans
          (by decide : 19 ≤ 30)) (by decide) (B.basic p pr)
        linarith only [bad_joint Hc hm,b]
      · simpa using atPrime_le (X := 30) (by decide) pr.pos (B.basic p pr))
  rw [sum_add_distrib,sum_sub_distrib,four_sum A jointCharge] at e
  norm_num [jointCharge] at e
  unfold badLog
  linarith only [untwisted_part ha B.q_pos (B.q_le ha),h,e,dyadic_joint Hc]

theorem twist_joint (Hc : Compatible B τ c) (hd : 0 < D) {v : ℝ}
    (h : v ≤ polynomial B.ct 4000 + conductor 4000 B.qt) :
    v - ∑ p ∈ primes \ removed A, Edge.gain c p ≤
      9.52 + 0.181*L D - 5.308 + weighted A 0.775 0.521 0.238 0.171 -
        weighted A 1.24 0.77 0.35 0.25 := by
  have e : (∑ p ∈ primes \ removed A, (atPrime B.ct 4000 p - Edge.gain c p)) ≤
      ∑ p ∈ primes \ removed A, (W 4000 p - creditR p) :=
    sum_le_sum fun _ hp => good_joint Hc (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
  rw [sum_sub_distrib,sum_sub_distrib] at e
  have a : (∑ p ∈ primes \ removed A, atPrime B.ct 4000 p) = polynomial B.ct 4000 := by
    have z : ∑ p ∈ removed A, atPrime B.ct 4000 p = 0 :=
      sum_eq_zero fun _ hp => absent_at B (Or.inr hp)
    rw [← add_zero (∑ p ∈ primes \ removed A, _),← z,sum_sdiff (removed_subset A),
      primes,sum_filter,polynomial,absent_at B (Or.inl rfl),zero_add]
  rw [a] at e
  have g := sum_sdiff (removed_subset A) (f := W 4000)
  have k := sum_sdiff (removed_subset A) (f := creditR)
  have j : ∑ p ∈ primes, W 4000 p = total 4000 := by rw [primes,sum_filter]; rfl
  have w : weighted A 1.24 0.77 0.35 0.25 ≤ ∑ p ∈ removed A, W 4000 p := by
    have s := sum_le_sum (s := removed A) (fun p hp =>
      show saving p ≤ W 4000 p from savings p (mem_filter.mp hp).1)
    rw [four_sum A saving] at s
    norm_num [saving] at s ⊢
    exact s
  linarith only [twisted_part hd B.qt_pos B.qt_le,h,e,g,k,j,w,total_credit,removed_credit A]

end Pollock.Chandee
