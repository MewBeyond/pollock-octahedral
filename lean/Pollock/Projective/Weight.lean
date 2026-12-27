module

public import Pollock.Projective.Parseval

/-! Nonvanishing of a translated convolution on the chosen fibre.
    The Fourier mass is exactly computable even if the support imposes
    a joint residue restriction on both coordinates. -/
@[expose] public section
noncomputable section
namespace Pollock.Projective
open Finset PrimeBox ZMod
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime] (l : ℕ) (v : ℕ × ℕ) (A : Finset (ℕ × ℕ))

def weight (z w : ZMod p) :=
  S l z w * conj (term z w v * amplitude A z w ^ 2)

theorem expand (z w : ZMod p) :
    weight l v A z w =
      ∑ r ∈ fibre p l, ∑ a ∈ A, ∑ b ∈ A, term z w r * conj (term z w (v+a+b)) := by
  have e : S l z w = ∑ r ∈ fibre p l, term z w r := rfl
  rw [weight,e,sum_mul]
  refine sum_congr rfl fun r _ => ?_
  have eq : (∑ a ∈ A, ∑ b ∈ A, term z w (v+a+b)) =
      term z w v * amplitude A z w ^ 2 := by
    simp only [term_add,← mul_sum,← sum_mul,amplitude,sq,mul_assoc]
  rw [← eq]
  simp only [map_sum,mul_sum]

theorem move {α : Type*} (B : Finset α) (f : ZMod p → ZMod p → α → ℂ) :
    (∑ z : ZMod p, ∑ w : ZMod p, ∑ b ∈ B, f z w b) =
      ∑ b ∈ B, ∑ z : ZMod p, ∑ w : ZMod p, f z w b := by
  rw [sum_comm (s := B)]
  exact sum_congr rfl fun z _ => sum_comm

theorem vanishes (hs : ∀ a ∈ A, ∀ b ∈ A, small p (v+a+b))
    (hn : ∀ a ∈ A, ∀ b ∈ A, v+a+b ∉ fibre p l) :
    (∑ z : ZMod p, ∑ w : ZMod p, weight l v A z w) = 0 := by
  classical
  simp_rw [expand]
  rw [move]
  refine sum_eq_zero fun r hr => ?_
  have h := mem_product.mp (mem_filter.mp hr).1
  have hr' : small p r := ⟨mem_range.mp h.1,mem_range.mp h.2⟩
  rw [move]
  refine sum_eq_zero fun a ha => ?_
  rw [move]
  refine sum_eq_zero fun b hb => ?_
  rw [delta_pair hr' (hs a ha b hb),ite_eq_right (show r ≠ v+a+b from
    fun he => hn a ha b hb (he ▸ hr))]

theorem zero_freq :
    weight l v A (0:ZMod p) 0 = ((fibre p l).card:ℂ)*A.card^2 := by
  simp [weight,amplitude,term,S,phase,AddChar.map_zero_eq_one]

theorem weighted_error (bw : Bombieri) (hp : 5 ≤ p) (z w : ZMod p) :
    ‖weight l v A z w - (if z=0 then if w=0 then ((fibre p l).card:ℂ)*A.card^2
      else 0 else 0)‖ ≤ 6*Real.sqrt p*‖amplitude A z w‖^2 := by
  by_cases h : z=0 ∧ w=0
  · obtain ⟨rfl,rfl⟩ := h
    rw [zero_freq,ite_eq_left rfl,ite_eq_left rfl,sub_self,norm_zero]
    positivity
  have eq : (if z=0 then if w=0 then ((fibre p l).card:ℂ)*A.card^2 else 0 else 0) = 0 := by
    split_ifs <;> tauto
  rw [eq,sub_zero,weight,norm_mul,Complex.norm_conj,norm_mul,term_norm,one_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (exp_bound bw hp l z w h) (sq_nonneg _)

theorem total_error (bw : Bombieri) (hp : 5 ≤ p) (ha : ∀ a ∈ A, small p a) :
    ‖(∑ z : ZMod p, ∑ w : ZMod p, weight l v A z w) - ((fibre p l).card:ℂ)*A.card^2‖ ≤
      6*Real.sqrt p*(A.card*(p:ℝ)^2) := by
  let R (z w : ZMod p) := weight l v A z w -
    (if z=0 then if w=0 then ((fibre p l).card:ℂ)*A.card^2 else 0 else 0)
  have he : (∑ z : ZMod p, ∑ w : ZMod p, R z w) =
      (∑ z : ZMod p, ∑ w : ZMod p, weight l v A z w) - ((fibre p l).card:ℂ)*A.card^2 := by
    simp only [R,sum_sub_distrib]
    congr 1
    simp
  rw [← he,← parseval A ha]
  simp only [mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun z _ => (norm_sum_le ..).trans ?_)
  exact sum_le_sum fun w _ => weighted_error l v A bw hp z w

theorem collision (bw : Bombieri) (hp : 5 ≤ p) (ha : ∀ a ∈ A, small p a)
    (hs : ∀ a ∈ A, ∀ b ∈ A, small p (v+a+b))
    (main : 6*Real.sqrt p*(p:ℝ)^2 < (fibre p l).card*(A.card:ℝ)) :
    ∃ a ∈ A, ∃ b ∈ A, v+a+b ∈ fibre p l := by
  classical
  by_contra! hn
  have e := total_error l v A bw hp ha
  rw [vanishes l v A hs hn,zero_sub,norm_neg,norm_mul,norm_pow,Complex.norm_natCast,
    Complex.norm_natCast] at e
  have pos : 0 < (A.card:ℝ) := by
    by_contra! h
    have : (A.card:ℝ) = 0 := le_antisymm h (by positivity)
    rw [this,mul_zero] at main
    exact main.not_ge (by positivity)
  linarith only [e,mul_lt_mul_of_pos_right main pos]

end Pollock.Projective
