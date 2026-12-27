module

public import Pollock.Even.Grid
public import Pollock.Sharp.Sum

/-! Steinberg at two, and both possible unramified signs at odd primes. -/
@[expose] public section
noncomputable section
namespace Pollock.Even
open Sharp
open Chandee (exceptional)

theorem inv_sqrt {p : ℕ} (hp : p ∈ exceptional) :
    (invFloor p:ℝ)/1000 ≤ 1/Real.sqrt p ∧
    1/Real.sqrt p ≤ ((invFloor p:ℝ)+1)/1000 := by
  have pp : 0 < p := by fin_cases hp <;> decide
  obtain ⟨a,b,_⟩ := stein_grid hp
  have a' : (p:ℝ)*(invFloor p:ℝ)^2 ≤ 1000^2 := by exact_mod_cast a
  have b' : (1000:ℝ)^2 ≤ (p:ℝ)*((invFloor p:ℝ)+1)^2 := by exact_mod_cast b
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [a']
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [b']

theorem log_signs {p : ℕ} (hp : p ∈ exceptional) :
    Real.log (2*(1-1/(p:ℝ))) ≤ (plus p:ℝ)/1000 ∧
    Real.log (2*(1+1/(p:ℝ))) ≤ (minus p:ℝ)/1000 := by
  have pp : 1 < p := by fin_cases hp <;> decide
  have po : 0 < p := by omega
  obtain ⟨_,_,a,b,_⟩ := stein_grid hp
  have e := Chandee.log_hi (show 0 < 2*(p-1) by omega) po (by decide) a
  have f := Chandee.log_hi (by positivity) po (by decide) b
  rw [Nat.cast_mul,Nat.cast_sub pp.le,Nat.cast_one] at e
  push_cast at e f
  rw [show 2*(1-1/(p:ℝ)) = 2*(p-1)/(p:ℝ) by field_simp,
      show 2*(1+1/(p:ℝ)) = 2*(p+1)/(p:ℝ) by field_simp]
  exact ⟨e,f⟩

variable {A D q : ℕ} {B : Chandee.LocalData A D q} {adj χ : ℕ → ℝ}

/-- This records the local Euler factors directly, in unitary normalization. -/
def St (B : Chandee.LocalData A D q) (adj : ℕ → ℝ) (p : ℕ) :=
  (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 2*B.c p 1 = ε/Real.sqrt p ∧
    B.b p = 2*(1-ε/(p:ℝ))) ∧ adj p = 1/(p:ℝ) ∧
  ∀ k, 0 < k → 2*B.c p k ≤ 1/Real.sqrt (p^k:ℕ) ∧ 0 ≤ adj (p^k)

theorem st_first (K : Kernels) (h : Roots B .steinberg adj χ) {p : ℕ} (hp : p ∈ removed A)
    (s : St B adj p) :
    power K B adj χ p 1 + Real.log (B.b p) ≤ (first p:ℝ) := by
  have ex := (Finset.mem_filter.mp hp).1
  have pp : 1 < p := by fin_cases ex <;> decide
  have po : 0 < p := by omega
  obtain ⟨a,b⟩ := K.central pp (by decide : 0 < 1) 121
  have an := K.A_nonneg pp 1 121
  have dc := (K.reciprocal (k := 1) pp (by fin_cases ex <;> decide)).1
  have dt := mul_le_mul_of_nonneg_right dc (show 0 ≤ 1/(p:ℝ) by positivity)
  rw [mul_one_div] at dt
  obtain ⟨il,iu⟩ := inv_sqrt ex
  obtain ⟨pl,ml⟩ := log_signs ex
  obtain ⟨⟨ε,hev,hx,ht⟩,hd,_⟩ := s
  unfold power first
  rw [B.absent p (Or.inr hp) 1 (by decide),h.absence p (Or.inr hp) 1 (by decide),
      pow_one,hd,hx,ht,Rat.cast_sub,Rat.cast_max, le_sub_iff_add_le]
  rcases hev with rfl|rfl
  · apply le_max_of_le_left
    have hd' := mul_le_mul b iu (by positivity) (an.trans b)
    push_cast
    linarith only [hd',dt,pl]
  · apply le_max_of_le_right
    have hd' := (mul_le_mul_of_nonneg_right a (show 0 ≤ (invFloor p:ℝ)/1000 by positivity)).trans
      (mul_le_mul_of_nonneg_left il an)
    push_cast
    rw [neg_div,neg_div,sub_neg_eq_add]
    linarith only [hd',dt,ml]

theorem standard_tail (K : Kernels) {p k : ℕ} (pp : 1 < p) (hk : 0 < k)
    (hi : 2*B.c p k ≤ 1/Real.sqrt (p^k:ℕ)) :
    K.A 121 (p^k) k * (2*B.c p k) ≤ (stein p k:ℝ) := by
  have hn := one_lt_pow₀ pp hk.ne'
  have an := K.A_nonneg hn k 121
  have av := (K.central hn hk 121).2
  have pos : 0 < p^k := by omega
  have g := (Chandee.root_comparison (p^k)).1
  have s := Chandee.scale_pos
  have v := Chandee.root_pos pos
  have r : 1/Real.sqrt (↑(p^k:ℕ):ℝ) ≤ (Chandee.scale:ℝ)/Chandee.root (p^k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact g
  have hh := mul_le_mul_of_nonneg_left (hi.trans r) an
  have hv := mul_le_mul_of_nonneg_right av
    (show 0 ≤ (Chandee.scale:ℝ)/Chandee.root (p^k) by positivity)
  unfold stein
  push_cast
  rw [mul_div_assoc]
  exact hh.trans hv

theorem dyadic (K : Kernels) (h : Roots B .steinberg adj χ)
    (e : ∀ k, 0 < k → adj (2^k) = 1/(↑(2^k:ℕ):ℝ)) :
    powers (power K B adj χ) 2 ≤ 0.241 := by
  refine le_trans (charges_bound (u := dy) 2 ?_) ?_
  · intro k hk hs
    have he := B.atTwo k hk
    have hi : 2*B.c 2 k ≤ 1/Real.sqrt (↑(2^k:ℕ):ℝ) := by
      rw [show (2:ℝ)*Real.sqrt (↑(2^k:ℕ):ℝ) =
          Real.sqrt (↑(2^k:ℕ):ℝ)*2 by ring,← div_div] at he
      linarith
    have hn := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hk.ne'
    have dt := div_le_div_of_nonneg_right (K.reciprocal (k := k) hn hs).1
      (show 0 ≤ (↑(2^k:ℕ):ℝ) by positivity)
    unfold power dy
    rw [B.absent 2 (Or.inl rfl) k hk,h.absence 2 (Or.inl rfl) k hk,e k hk]
    rw [Rat.cast_sub,Rat.cast_div,Rat.cast_natCast]
    rw [mul_zero,add_zero,mul_one_div]
    linarith only [dt,standard_tail K (by decide : 1 < 2) hk hi]
  · have g := Nat.cast_le (α := ℝ) |>.mpr extra_grid.1
    unfold Sharp.mark
    push_cast at g ⊢
    linarith

theorem special_bound (K : Kernels) (h : Roots B .steinberg adj χ) {p : ℕ} (hp : p ∈ removed A)
    (s : St B adj p) :
    powers (power K B adj χ) p + Real.log (B.b p) ≤ (badCap p:ℝ) := by
  let f := fun (p k : ℕ) => power K B adj χ p k + if k = 1 then Real.log (B.b p) else 0
  have ⟨a,_,_⟩ := Chandee.four_primes hp
  have eq : powers f p = powers (power K B adj χ) p + Real.log (B.b p) := by
    have e : p < 1600 := by have := (Chandee.four_primes hp).2.2; omega
    unfold powers f
    rw [show 10 = 9+1 by decide,Finset.sum_range_succ' _ 9,Finset.sum_range_succ' _ 9]
    simp [e,add_assoc]
  rw [← eq]
  refine le_trans (charges_bound (u := special) p ?_) ?_
  · intro k hk hs
    by_cases he : k = 1
    · subst k
      simpa [f,special] using st_first K h hp s
    · obtain ⟨u,v⟩ := s.2.2 k hk
      have hn := one_lt_pow₀ (by omega : 1 < p) hk.ne'
      have w := mul_nonneg (K.D_nonneg hn hs k) v
      unfold f power special
      rw [ite_eq_right he,ite_eq_right he,B.absent p (Or.inr hp) k hk,h.absence p (Or.inr hp) k hk]
      linarith only [w,standard_tail K (by omega : 1 < p) hk u]
  · have g := Rat.cast_le (K := ℝ) |>.mpr
      (stein_grid (Finset.mem_filter.mp hp).1).2.2.2.2
    push_cast at g
    exact (div_le_iff₀' (by norm_num [Sharp.mark] : (0:ℝ) < Sharp.mark)).mpr g

end Pollock.Even
