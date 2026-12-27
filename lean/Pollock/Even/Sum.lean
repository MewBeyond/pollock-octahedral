module

public import Pollock.Even.Level
public import Pollock.Even.Three
public import Pollock.Even.Stein

/-! Sum the improvements. The prime-level rebate occurs once and the
    discounts at small primes are returned if that prime divides A. -/
@[expose] public section
noncomputable section
namespace Pollock.Even
open Finset Sharp

def discount (p : ℕ) : ℝ := (if p = 3 then 0.5 else 0) +
  (if p = 5 then 0.25 else 0) + (if p = 7 then 0.14 else 0) + (if p = 11 then 0.055 else 0)

theorem discounts : ∑ p ∈ oddPrimes, discount p = 0.945 := by
  have h₃ : 3 ∈ oddPrimes := mem_filter.mpr ⟨mem_range.mpr (by decide),by decide⟩
  have h₅ : 5 ∈ oddPrimes := mem_filter.mpr ⟨mem_range.mpr (by decide),by decide⟩
  have h₇ : 7 ∈ oddPrimes := mem_filter.mpr ⟨mem_range.mpr (by decide),by decide⟩
  have h₁ : 11 ∈ oddPrimes := mem_filter.mpr ⟨mem_range.mpr (by decide),by decide⟩
  unfold discount
  simp only [sum_add_distrib,sum_ite_eq']
  norm_num [h₃,h₅,h₇,h₁]

theorem correction (A : ℕ) :
    (∑ p ∈ removed A, ((badCap p:ℝ) + discount p - quota good p)) ≤
      weighted A (-0.017) 0.289 0.473 0.548 := by
  rw [Chandee.four_sum]
  obtain ⟨g₁,g₂,g₃,g₄⟩ := lower_grid
  have e₁ := Nat.cast_le (α := ℝ) |>.mpr g₁
  have e₂ := Nat.cast_le (α := ℝ) |>.mpr g₂
  have e₃ := Nat.cast_le (α := ℝ) |>.mpr g₃
  have e₄ := Nat.cast_le (α := ℝ) |>.mpr g₄
  unfold quota Sharp.mark
  push_cast at e₁ e₂ e₃ e₄
  apply weighted_mono <;> norm_num [discount,badCap] <;> linarith

variable {A D q : ℕ} {B : Chandee.LocalData A D q} {adj χ : ℕ → ℝ}

structure Euler (B : Chandee.LocalData A D q) (adj χ : ℕ → ℝ) : Prop where
  roots : Roots B .steinberg adj χ
  steinberg : ∀ p ∈ removed A, p ∣ q → St B adj p
  spherical : 3 ∈ removed A → ¬ 3 ∣ q → 2*B.c 3 2 = (2*B.c 3 1)^2-2
  pairs : ∀ p, small p → p ∉ removed A → CompatiblePair B χ p

theorem dataEuler (d : Chandee.LocalData A D q) (h : d.twoData.τ = .steinberg) :
    Euler d d.adj d.value where
  roots := dataRoots d h
  steinberg p hm hd :=
    have e := Chandee.four_primes hm
    ((d.odd p e.1 e.2.1).bad hd).st e.2.1.one_lt
  spherical _ hn := ((d.odd 3 (by decide) (by decide)).good hn).pair
  pairs p sm hn := by
    have ⟨hp,pr⟩ : 2 < p ∧ p.Prime := by
      rcases sm with rfl|rfl|rfl|rfl <;> decide
    rcases d.signs p with z|u|m
    · exact Or.inl (Or.inl z)
    · exact Or.inl (Or.inr u)
    exact Or.inr ⟨m,d.square p m,(d.spherical hp pr hn).pair⟩

theorem spherical_bound (K : Kernels) (e : Euler B adj χ) {p : ℕ}
    (hp : p ∈ removed A) (hn : ¬ p ∣ q) :
    powers (power K B adj χ) p + Real.log (B.b p) - rebate q p ≤ (badCap p:ℝ) := by
  have w := e.roots.bad_bound K hp
  obtain ⟨_,_,_,_,_,_,b₂,b₃,b₄,_⟩ := grid
  unfold rebate
  rw [ite_eq_right hn]
  rw [show Sharp.mark = 1000000 by rfl] at w
  push_cast at w
  have h := (mem_filter.mp hp).1
  fin_cases h
  · have a := spherical_three K e.roots hp (e.spherical hp hn)
    have l := lowLog (x := 3) (y := 1) (k := 109) (n := 100) (by decide) (by decide) (by decide +kernel)
    have f := Nat.cast_le (α := ℝ) |>.mpr extra_grid.2.1
    norm_num [quota,Sharp.mark,badCap] at a l ⊢
    push_cast at f
    linarith only [a,l,f]
  · have l := lowLog (x := 5) (y := 1) (k := 160) (n := 100) (by decide) (by decide) (by decide +kernel)
    have f := Nat.cast_le (α := ℝ) |>.mpr b₂
    norm_num [badCap] at l ⊢
    push_cast at f
    linarith only [w,l,f]
  · have l := lowLog (x := 13) (y := 1) (k := 256) (n := 100) (by decide) (by decide) (by decide +kernel)
    have f := Nat.cast_le (α := ℝ) |>.mpr b₃
    norm_num [badCap] at l ⊢
    push_cast at f
    linarith only [w,l,f]
  · have l := lowLog (x := 19) (y := 1) (k := 294) (n := 100) (by decide) (by decide) (by decide +kernel)
    have f := Nat.cast_le (α := ℝ) |>.mpr b₄
    norm_num [badCap] at l ⊢
    push_cast at f
    linarith only [w,l,f]

theorem Euler.bad (K : Kernels) (e : Euler B adj χ) {p : ℕ} (hp : p ∈ removed A) :
    powers (power K B adj χ) p + (Real.log (B.b p) - rebate q p) ≤ (badCap p:ℝ) := by
  by_cases hd : p ∣ q
  · simpa [rebate,hd] using special_bound K e.roots hp (e.steinberg p hp hd)
  · linarith only [spherical_bound K e hp hd]

theorem Euler.ordinary (K : Kernels) (e : Euler B adj χ)
    {p : ℕ} (hp : p ∈ oddPrimes) (hn : p ∉ removed A) :
    powers (power K B adj χ) p ≤ quota good p - discount p := by
  apply le_sub_iff_add_le.mpr
  by_cases hm : small p
  · have hd : discount p = (save p:ℝ) := by
      rcases hm with rfl|rfl|rfl|rfl <;> norm_num [save,discount]
    rw [hd]
    exact small_bound K e.roots hm (e.pairs p hm hn)
  · have hd : discount p = 0 := by
      unfold small at hm
      push Not at hm
      simp [discount,hm.1,hm.2.1,hm.2.2.1,hm.2.2.2]
    obtain ⟨_,h,r⟩ := mem_filter.mp hp
    rw [hd,add_zero]
    exact e.roots.good_bound K h r

theorem Euler.aggregate (K : Kernels) (e : Euler B adj χ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hs : S ⊆ oddPrimes) (hx : Disjoint S (removed A))
    (hw : ∀ p ∈ S, powers (power K B adj χ) p + w p ≤ quota good p - discount p) :
    polynomial K B adj χ + Chandee.badLog B - (∑ p ∈ removed A, rebate q p) + (∑ p ∈ S, w p) ≤
      0.241 + 6.85 - 0.945 + weighted A (-0.017) 0.289 0.473 0.548 := by
  have h : ∀ p ∈ oddPrimes, (powers (power K B adj χ) p +
      (if p ∈ removed A then Real.log (B.b p) - rebate q p else 0)) +
      (if p ∈ S then w p else 0) ≤ quota good p - discount p +
      (if p ∈ removed A then (badCap p:ℝ) + discount p - quota good p else 0) := by
    intro p hp
    by_cases t : p ∈ removed A
    · have no : p ∉ S := fun u => Finset.disjoint_left.mp hx u t
      rw [ite_eq_left t,ite_eq_left t,ite_eq_right no]
      linarith only [e.bad K t]
    · rw [ite_eq_right t,ite_eq_right t,add_zero,add_zero]
      split
      · exact hw p (by assumption)
      · simpa only [add_zero] using e.ordinary K hp t
  have a := sum_le_sum h
  have id : (∑ p ∈ oddPrimes, if p ∈ S then w p else 0) = ∑ p ∈ S, w p := by
    rw [← sum_filter,show oddPrimes.filter (fun p => p ∈ S) = S from ?_]
    ext p
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun h => hs h)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,id,restrict_sum A,restrict_sum A,
      sum_sub_distrib,sum_sub_distrib] at a
  unfold polynomial Chandee.badLog
  linarith only [a,dyadic K e.roots e.roots.two.special,good_total,discounts,correction A]

theorem Euler.total (K : Kernels) (e : Euler B adj χ) :
    polynomial K B adj χ + Chandee.badLog B - (∑ p ∈ removed A, rebate q p) ≤
      0.241 + 6.85 - 0.945 + weighted A (-0.017) 0.289 0.473 0.548 := by
  simpa using e.aggregate K ∅ (fun _ => 0) (empty_subset _) (by simp) (by simp)

end Pollock.Even
