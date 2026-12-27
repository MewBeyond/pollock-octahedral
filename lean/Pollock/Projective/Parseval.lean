module

public import Pollock.Projective.Bounds

/-! An exact two-dimensional Parseval identity. Neither the variables
    nor their supports are assumed to be independent. -/
@[expose] public section
noncomputable section
namespace Pollock.Projective
open Finset PrimeBox ZMod
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

def small (p : ℕ) (r : ℕ × ℕ) := r.1 < p ∧ r.2 < p

theorem delta {x y : ℕ} (hx : x < p) (hy : y < p) :
    ∑ z : ZMod p, phase z x * conj (phase z y) = if x = y then (p:ℂ) else 0 := by
  have eq : (x:ZMod p) - (y:ZMod p) = 0 ↔ x=y := by
    rw [sub_eq_zero,ZMod.natCast_eq_natCast_iff]
    simp only [Nat.ModEq,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  simp only [phase,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg,← mul_sub]
  rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar p),ZMod.card]
  simp [eq,apply_ite (Nat.cast : ℕ → ℂ)]

theorem delta_pair {r t : ℕ × ℕ} (hr : small p r) (ht : small p t) :
    (∑ z : ZMod p, ∑ w : ZMod p, term z w r * conj (term z w t)) =
      if r = t then (p:ℂ)^2 else 0 := by
  have e (z w : ZMod p) : term z w r * conj (term z w t) =
      phase z r.1 * conj (phase z t.1) * (phase w r.2 * conj (phase w t.2)) := by
    rw [term,term,map_mul]
    ring
  simp_rw [e,← mul_sum]
  rw [← sum_mul,delta hr.1 ht.1,delta hr.2 ht.2]
  simp only [Prod.ext_iff]
  split_ifs <;> first | tauto | ring

def amplitude (A : Finset (ℕ × ℕ)) (z w : ZMod p) := ∑ a ∈ A, term z w a

theorem square_amp (A : Finset (ℕ × ℕ)) (z w : ZMod p) :
    ((‖amplitude A z w‖^2:ℝ):ℂ) = ∑ a ∈ A, ∑ b ∈ A, term z w a * conj (term z w b) := by
  rw [Complex.sq_norm,← Complex.mul_conj]
  simp only [amplitude,map_sum,sum_mul,mul_sum]
  exact sum_comm

theorem parseval (A : Finset (ℕ × ℕ)) (h : ∀ a ∈ A, small p a) :
    ∑ z : ZMod p, ∑ w : ZMod p, ‖amplitude A z w‖^2 = A.card*(p:ℝ)^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,square_amp]
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_natCast]
  have eq (z : ZMod p) : (∑ w : ZMod p, ∑ a ∈ A, ∑ b ∈ A, term z w a * conj (term z w b)) =
      ∑ a ∈ A, ∑ b ∈ A, ∑ w : ZMod p, term z w a * conj (term z w b) := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_comm
  simp_rw [eq]
  rw [sum_comm]
  suffices e : ∀ a ∈ A, (∑ z : ZMod p, ∑ b ∈ A, ∑ w : ZMod p,
      term z w a * conj (term z w b)) = (p:ℂ)^2 by
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
  intro a ha
  rw [sum_comm]
  rw [sum_congr rfl (fun b hb => delta_pair (h a ha) (h b hb))]
  simp [ha]

theorem term_add (z w : ZMod p) (r t : ℕ × ℕ) :
    term z w (r+t) = term z w r * term z w t := by
  simp only [term,phase,Prod.fst_add,Prod.snd_add,Nat.cast_add,mul_add,AddChar.map_add_eq_mul]
  ring

theorem term_norm (z w : ZMod p) (r : ℕ × ℕ) : ‖term z w r‖ = 1 := by
  simp [term,phase]

end Pollock.Projective
