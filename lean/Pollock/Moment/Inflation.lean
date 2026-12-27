module

public import Pollock.Even.Packet

/-! Only a first power at eleven or seventeen or an exponent from
    one to three at seven can increase the square-part budget at A=3705. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Sharp Pollock.Even

def active (s : ℕ) := s.factorization 7 = 1 ∨ s.factorization 7 = 2 ∨ s.factorization 7 = 3

instance (s : ℕ) : Decidable (active s) := by unfold active; infer_instance

def charge (s : ℕ) : ℝ :=
  (if active s then 0.302 else 0) + (if s.factorization 11 = 1 then 0.206 else 0) +
    (if s.factorization 17 = 1 then 0.083 else 0)

theorem coarse (s : ℕ) : charge s ≤ 0.60 := by
  unfold charge
  split_ifs <;> norm_num

theorem initial {p j : ℕ} (hp : p = 7 ∧ 4 ≤ j ∨ (p = 11 ∨ p = 17) ∧ 2 ≤ j) (hj : j ≤ 4) :
    Sharp.excess p j ≤ 0 := by
  have pp : 0 < p := by omega
  have pos := geom_pos p j
  have test : ((j+1)*p^j)^100 ≤ geom p j^100 * p^(21*j) := by
    rcases hp with ⟨rfl,h⟩|⟨rfl|rfl,h⟩ <;> interval_cases j <;> decide +kernel
  have h := Lmono (by positivity) test
  rw [Lmul (by positivity) (by positivity),Lpow,Lpow,Lpow,
      Lmul (by positivity) (by positivity),Lpow] at h
  unfold Sharp.excess loss
  push_cast at h
  linarith only [h]

theorem inactive {p j : ℕ} (hp : p = 7 ∧ 4 ≤ j ∨ (p = 11 ∨ p = 17) ∧ 2 ≤ j) :
    Sharp.excess p j ≤ 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : 4 ≤ j
    · exact (Sharp.excess_step (by omega) (Or.inr h)).trans (ih (by omega))
    · exact initial hp (by omega)

variable {r : ℕ} (q : Shape r)

theorem term_bound (ha : q.A = 3705) {p : ℕ} (hp : p ∈ q.s.primeFactors) :
    Sharp.excess p (q.s.factorization p) ≤
      (if p = 7 then (if active q.s then 0.302 else 0) else 0) +
      (if p = 11 then (if q.s.factorization 11 = 1 then 0.206 else 0) else 0) +
      (if p = 17 then (if q.s.factorization 17 = 1 then 0.083 else 0) else 0) := by
  have h := square_disjoint q hp
  rw [ha] at h
  have hn := Nat.prime_of_mem_primeFactors hp
  have hq : 3 ≤ p := by have := hn.two_le; by_contra! e; interval_cases p; contradiction
  have ht := Sharp.all_excess hn hq (q.s.factorization p)
  have pos := hn.factorization_pos_of_dvd q.sp.ne' (Nat.dvd_of_mem_primeFactors hp)
  by_cases h₇ : p = 7
  · subst p
    by_cases hs : active q.s
    · norm_num [hs,Sharp.allowance] at ht ⊢
      linarith
    · norm_num [hs]
      unfold active at hs
      exact inactive (by omega)
  by_cases h₁ : p = 11
  · subst p
    by_cases hs : q.s.factorization 11 = 1
    · norm_num [hs,Sharp.allowance] at ht ⊢
      linarith
    · norm_num [hs]
      exact inactive (by omega)
  by_cases h₂ : p = 17
  · subst p
    by_cases hs : q.s.factorization 17 = 1
    · norm_num [hs,Sharp.allowance] at ht ⊢
      linarith
    · norm_num [hs]
      exact inactive (by omega)
  have hz : Sharp.allowance p = 0 := by
    by_contra hc
    have hg := Sharp.supported p hc
    simp [Sharp.charged,h₇,h₁,h₂] at hg
    rcases hg with rfl|rfl|rfl|rfl <;> exact h (by decide)
  simpa [hz,h₇,h₁,h₂] using ht

theorem budget (ha : q.A = 3705) :
    heckeLoss q.s ≤ 0.42 * L q.s + charge q.s := by
  have logsum : L q.s = ∑ p ∈ q.s.primeFactors, (q.s.factorization p:ℝ)*L p := by
    conv => lhs; rw [Nat.prod_primeFactors_pow_factorization q.sp.ne']
    unfold L
    rw [Nat.cast_prod,Real.log_prod]
    · simp [Nat.cast_pow,Real.log_pow]
    · intro p hp
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity
  have g := Finset.sum_le_sum (fun _ hp => term_bound q ha hp)
  simp only [Sharp.excess,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum, sum_add_distrib,
    sum_ite_eq',← logsum] at g
  unfold heckeLoss charge
  split_ifs at g ⊢ <;> linarith

end Pollock.Moment
