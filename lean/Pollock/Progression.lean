module

public import Pollock.Arc

/-! The normalized L1 bound with progression step four. -/
@[expose] public section
noncomputable section
namespace Pollock.PrimeBox
open Finset ZMod

def halfWeight (p k : ℕ) : ℝ :=
  (if k ≤ p/2 then 1/(2*(k:ℝ)) else 0) - if k = 1 then 0.329 else 0

variable {p : ℕ}

theorem half_nonneg (hp : 5 ≤ p) (k : ℕ) : 0 ≤ halfWeight p k := by
  unfold halfWeight
  by_cases e : k = 1
  · subst k
    rw [ite_eq_left (by omega : 1 ≤ p/2),ite_eq_left rfl]
    norm_num
  rw [ite_eq_right e,sub_zero]
  split <;> positivity

theorem sum_values [NeZero p] (f : ℕ → ℝ) :
    ∑ z : ZMod p, f z.val = ∑ k ∈ range p, f k := by
  apply sum_bij (fun z _ => z.val)
  · intro i _
    exact mem_range.mpr i.val_lt
  · intro a _ b _ h
    exact (ZMod.val_injective p) h
  · intro b hb
    exact ⟨b,mem_univ _, by simp [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hb)]⟩
  · intros
    rfl

theorem half_sum [NeZero p] (hp : 5 ≤ p) :
    ∑ z : ZMod p, halfWeight p z.val = (harmonic (p/2) : ℝ)/2 - 0.329 := by
  rw [sum_values]
  have sub : range (p/2+1) ⊆ range p := range_mono (by omega)
  have eq := sum_subset (f := halfWeight p) sub (by
    intro x _ hx
    simp only [mem_range] at hx
    unfold halfWeight
    rw [ite_eq_right (by omega : ¬x ≤ p/2),ite_eq_right (by omega : x ≠ 1),sub_zero])
  rw [← eq]
  unfold halfWeight
  rw [sum_sub_distrib]
  have one : 1 ∈ range (p/2+1) := mem_range.mpr (by omega)
  rw [sum_ite_eq' _ 1 (fun _ => (0.329:ℝ)),ite_eq_left one]
  have he : (∑ x ∈ range (p/2+1), if x ≤ p/2 then 1/(2*(x:ℝ)) else 0) =
      ∑ x ∈ range (p/2+1), 1/(2*(x:ℝ)) :=
    sum_congr rfl fun x hx => ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hx))
  rw [he,sum_range_succ']
  simp only [Nat.cast_zero,mul_zero,div_zero,add_zero]
  unfold harmonic
  push_cast
  rw [div_eq_mul_inv _ 2,Finset.sum_mul]
  congr 1
  exact sum_congr rfl fun x _ => by rw [one_div,mul_inv_rev]

theorem bound_half (hp : 5 ≤ p) :
    (harmonic (p/2) : ℝ) + 0.171 - 2*0.329 ≤ L p := by
  have pos : (0:ℝ) < ↑(p/2:ℕ) := by exact_mod_cast (show 0 < p/2 by omega)
  have hb : (↑(p/2:ℕ) : ℝ) ≤ (p:ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (show p/2*2 ≤ p by omega)
  have he := Real.log_le_log pos hb
  rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega : p ≠ 0)) (by norm_num)] at he
  unfold L
  linarith only [he,harmonic_le_one_add_log (p/2),Real.log_two_gt_d9]

variable [Fact p.Prime]

theorem one_side (a m : ℕ) (z u : ZMod p)
    (hm : (m:ℝ)/p ≤ 0.171) (hu : u ≠ 0) (hl : u.val ≤ p/2)
    (he : u = 4*z ∨ u = -(4*z)) : ‖coeff a m z‖ ≤ halfWeight p u.val := by
  rw [halfWeight,ite_eq_left hl]
  by_cases e : u.val = 1
  · rw [ite_eq_left e,e]
    exact ((coeff_triv a m z).trans hm).trans (by norm_num)
  rw [ite_eq_right e, sub_zero]
  exact coeff_arc a m z u hu hl he

theorem four_ne (hp : 5 ≤ p) : (4 : ZMod p) ≠ 0 := by
  intro he
  have h := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using he)
  have := Nat.le_of_dvd (by decide : 0 < 4) h
  omega

theorem major (a m : ℕ) (z : ZMod p) (hp : 5 ≤ p) (hm : (m:ℝ)/p ≤ 0.171) :
    ‖coeff a m z‖ ≤ halfWeight p (4*z).val + halfWeight p (-(4*z)).val +
      if z = 0 then 0.171 else 0 := by
  by_cases h : z = 0
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_of_le (add_nonneg (half_nonneg hp _) (half_nonneg hp _))
      ((coeff_triv a m z).trans hm)
  rw [ite_eq_right h,add_zero]
  have hz := mul_ne_zero (four_ne hp) h
  by_cases e : (4*z).val ≤ p/2
  · exact le_add_of_le_of_nonneg (one_side a m z _ hm hz e (.inl rfl)) (half_nonneg hp _)
  have hn : (-(4*z)).val ≤ p/2 := by
    let _ : NeZero (4*z) := ⟨hz⟩
    rw [ZMod.val_neg_of_ne_zero]
    omega
  exact le_add_of_nonneg_of_le (half_nonneg hp _)
    (one_side a m z _ hm (neg_ne_zero.mpr hz) hn (.inr rfl))

theorem coeff_sum (a m : ℕ) (hp : 5 ≤ p) (hm : (m:ℝ)/p ≤ 0.171) :
    ∑ z : ZMod p, ‖coeff a m z‖ ≤ L p := by
  have h := sum_le_sum (s := univ) fun z _ => major a m z hp hm
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq' _ 0 (fun _ => (0.171:ℝ)),
    ite_eq_left (mem_univ _)] at h
  let e := Equiv.mulLeft₀ (4:ZMod p) (four_ne hp)
  have e₁ := Equiv.sum_comp e (fun z => halfWeight p z.val)
  have e₂ := Equiv.sum_comp (e.trans (Equiv.neg _)) (fun z => halfWeight p z.val)
  refine h.trans ?_
  change (∑ z : ZMod p, halfWeight p (e z).val) +
    (∑ z : ZMod p, halfWeight p ((e.trans (Equiv.neg _)) z).val) + 0.171 ≤ L p
  rw [e₁,e₂,half_sum hp]
  linarith only [bound_half hp]

end Pollock.PrimeBox
