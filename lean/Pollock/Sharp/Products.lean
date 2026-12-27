module

public import Pollock.Sharp.Bad

/-! The four local Euler factors at every prime power. The second trace
    is that of the adjoint, the third is the real quadratic character.
    No eigenvalues are read from an external file. -/
@[expose] public section
noncomputable section
namespace Pollock.Sharp

open Chandee (LocalData four_primes exceptional)
open Finset

variable {A D q : ℕ}

structure Roots (B : LocalData A D q) (τ : DyadicType) (adj χ : ℕ → ℝ) : Prop where
  bound : ∀ p, 2 < p → p.Prime → ∀ k, 0 < k → |2*B.c p k| ≤ 2
  eta : ∀ p, 2 < p → p.Prime → ∀ k, 0 < k → |χ (p^k)| ≤ 1
  absence : ∀ p, p = 2 ∨ p ∈ removed A → ∀ k, 0 < k → χ (p^k) = 0
  twist : ∀ p, p.Prime → ∀ k, 0 < k → B.ct p k = χ (p^k)*B.c p k
  symmetric : ∀ p, 2 < p → p.Prime → ∀ k, 0 < k → (2*B.c p k)^2-1 ≤ adj (p^k)
  localTwo : B.twoData.Matches τ adj

theorem dataRoots (B : LocalData A D q) {τ : DyadicType}
    (ht : B.twoData.τ = τ) : Roots B τ B.adj B.value where
  bound := B.bound
  eta p _ _ k _ := B.magnitude (p^k)
  absence := B.absence
  twist := B.twist_all
  symmetric := B.symmetric
  localTwo := ⟨ht,B.adjTwo⟩

theorem Roots.two {B : Chandee.LocalData A D q} {τ : DyadicType} {adj χ : ℕ → ℝ}
    (h : Roots B τ adj χ) : DyadicTrace τ B.c adj :=
  B.twoData.trace h.localTwo

theorem Roots.atTwo {B : Chandee.LocalData A D q} {τ : DyadicType} {adj χ : ℕ → ℝ}
    (h : Roots B τ adj χ) :
    match τ with
    | .steinberg => ∀ k, 0 < k → 0 ≤ adj (2^k)
    | .tame => ∀ k, 0 < k → B.c 2 k = 0 ∧ adj (2^k) = if k%2 = 1 then -1 else 1 := by
  cases τ
  · intro k hk
    rw [h.two.special k hk]
    positivity
  · exact h.two.tame

def power (K : Kernels) (B : LocalData A D q) (adj χ : ℕ → ℝ) (p k : ℕ) :=
  K.A 121 (p^k) k*(2*B.c p k) + K.A 900 (p^k) k*(2*B.ct p k) -
    K.D (p^k) k*(adj (p^k)+2*χ (p^k))

def powers (f : ℕ → ℕ → ℝ) (p : ℕ) :=
  ∑ j ∈ range 10, if p^(j+1) < 1600 then f p (j+1) else 0

def oddPrimes := (range 1600).filter fun p => 2 < p ∧ p.Prime

def polynomial (K : Kernels) (B : LocalData A D q) (adj χ : ℕ → ℝ) :=
  powers (power K B adj χ) 2 + ∑ p ∈ oddPrimes, powers (power K B adj χ) p

theorem charges_bound {f : ℕ → ℕ → ℝ} {u : ℕ → ℕ → ℚ} (p : ℕ)
    (h : ∀ k : ℕ, 0 < k → p^k < 1600 → f p k ≤ u p k) :
    powers f p ≤ (charges u p:ℝ)/mark := by
  have mm : (0:ℝ) < mark := by norm_num [mark]
  unfold powers charges
  rw [le_div_iff₀' mm,mul_sum,Nat.cast_sum]
  apply sum_le_sum
  intro i _
  by_cases e : p^(i+1) < 1600
  · rw [ite_eq_left e,ite_eq_left e]
    have he := Nat.le_ceil ((mark:ℚ)*u p (i+1))
    have ht := Rat.cast_le (K := ℝ) |>.mpr he
    rw [Rat.cast_mul,Rat.cast_natCast,Rat.cast_natCast] at ht
    exact (mul_le_mul_of_nonneg_left (h _ (by omega) e) mm.le).trans ht
  · simp [e]

variable {K : Kernels} {B : LocalData A D q} {τ : DyadicType} {adj χ : ℕ → ℝ}

theorem Kernels.A_nonneg (K : Kernels) {n : ℕ} (hn : 1 < n) (k X : ℕ) :
    0 ≤ K.A X n k := by
  unfold A
  split
  next h =>
    obtain ⟨_,_,a,b⟩ := interval hn h
    exact div_nonneg (K.kernel_nonneg a b) (by positivity)
  exact le_rfl

theorem Kernels.D_nonneg (K : Kernels) {n : ℕ} (hn : 1 < n) (hs : n < 1600) (k : ℕ) :
    0 ≤ K.D n k := (lowD_nonneg n k).trans (K.reciprocal hn hs).1

theorem Roots.dyadic (K : Kernels) (h : Roots B τ adj χ) :
    powers (power K B adj χ) 2 ≤ 0.56 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,gs,gt,_⟩ := grid
  have t := h.atTwo
  cases τ
  · change ∀ k, 0 < k → 0 ≤ adj (2^k) at t
    refine le_trans (charges_bound (u := stein) 2 ?_) ?_
    · intro k hk hs
      have hn := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hk.ne'
      have he := B.atTwo k hk
      have hi : 2*B.c 2 k ≤ 1/Real.sqrt (↑(2^k:ℕ):ℝ) := by
        rw [show (2:ℝ)*Real.sqrt (↑(2^k:ℕ):ℝ) =
          Real.sqrt (↑(2^k:ℕ):ℝ)*2 by ring,← div_div] at he
        linarith
      have an := K.A_nonneg hn k 121
      have av := (K.central hn hk 121).2
      have pos : 0 < (2:ℕ)^k := by positivity
      have g := (Chandee.root_comparison (2^k)).1
      have s := Chandee.scale_pos
      have v := Chandee.root_pos pos
      have r : 1/Real.sqrt (↑(2^k:ℕ):ℝ) ≤ (Chandee.scale:ℝ)/Chandee.root (2^k) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
        exact g
      have hh := mul_le_mul_of_nonneg_left (hi.trans r) an
      have hv := mul_le_mul_of_nonneg_right av
        (show 0 ≤ (Chandee.scale:ℝ)/Chandee.root (2^k) by positivity)
      unfold power stein
      rw [B.absent 2 (Or.inl rfl) k hk,h.absence 2 (Or.inl rfl) k hk]
      push_cast
      rw [mul_div_assoc]
      linarith only [hh,hv,mul_nonneg (K.D_nonneg hn hs k) (t k hk)]
    · have e := Nat.cast_le (α := ℝ) |>.mpr gs
      rw [show mark = 1000000 by rfl]
      push_cast at e ⊢
      linarith
  · change ∀ k, 0 < k → B.c 2 k = 0 ∧ adj (2^k) = if k%2 = 1 then -1 else 1 at t
    refine le_trans (charges_bound (u := tame) 2 ?_) ?_
    · intro k hk hs
      have hn := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hk.ne'
      unfold power tame
      rw [B.absent 2 (Or.inl rfl) k hk,h.absence 2 (Or.inl rfl) k hk,
        (t k hk).1,(t k hk).2]
      by_cases he : k%2 = 1
      · simpa [he] using (K.reciprocal (k := k) hn hs).2
      · simpa [he] using K.D_nonneg hn hs k
    · have e := Nat.cast_le (α := ℝ) |>.mpr gt
      rw [show mark = 1000000 by rfl]
      push_cast at e ⊢
      linarith

theorem Roots.good_bound (K : Kernels) (h : Roots B τ adj χ)
    {p : ℕ} (hp : 2 < p) (pr : p.Prime) :
    powers (power K B adj χ) p ≤ (charges good p:ℝ)/mark := by
  apply charges_bound
  intro k hk hs
  have e := K.good_power (by omega : 1 < p) hk hs (h.bound p hp pr k hk) (h.eta p hp pr k hk)
  have hn := one_lt_pow₀ (by omega : 1 < p) hk.ne'
  have r := mul_le_mul_of_nonneg_left (h.symmetric p hp pr k hk) (K.D_nonneg hn hs k)
  unfold power
  rw [h.twist p pr k hk]
  linarith only [r,e]

theorem Roots.bad_bound (K : Kernels) (h : Roots B τ adj χ) {p : ℕ} (hp : p ∈ removed A) :
    powers (power K B adj χ) p + Real.log (B.b p) ≤ (charges bad p:ℝ)/mark := by
  obtain ⟨a,b,c⟩ := four_primes hp
  let f := fun (p k : ℕ) => power K B adj χ p k + if k = 1 then Real.log (B.b p) else 0
  have eq : powers f p = powers (power K B adj χ) p + Real.log (B.b p) := by
    have e : p < 1600 := by omega
    unfold powers f
    rw [show 10 = 9+1 by decide,sum_range_succ' _ 9,sum_range_succ' _ 9]
    simp [e,add_assoc]
  rw [← eq]
  apply charges_bound
  intro k hk hs
  unfold f power
  rw [h.absence p (Or.inr hp) k hk,B.absent p (Or.inr hp) k hk]
  simp only [mul_zero,add_zero]
  apply K.bad_power (mem_filter.mp hp).1 hk hs (h.bound p a b k hk) (h.symmetric p a b k hk)
  intro h₁
  rw [h₁,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact B.localFactor p hp

end Pollock.Sharp
