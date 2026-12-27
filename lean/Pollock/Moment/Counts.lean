module

public import Pollock.Moment.Hurwitz

/-! Sum over odd divisors of the edge level, with and without the
    dyadic factor. The type Reps contains both signs. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment.Paths
open Pollock.Even Finset

def PointSet (A p k : ℕ) := Points (k/k.gcd 2)
  (A.gcd 494 * k.gcd 15) (A.gcd 390 * k.gcd 19) (A.gcd 285 * k.gcd 13) (4*k*p*p)

theorem lengths (c t x y m : ℕ) : (last c t x y m).length =
    let z := c*Nat.sqrt (m/(26*c*c))
    if 26*z^2 = m then countSigns t x y z else 0 := by
  simp only [last]
  split <;> simp [sign_length]

theorem norm_length (A p k : ℕ) :
    (rows (k/k.gcd 2) (A.gcd 494 * k.gcd 15) (A.gcd 390 * k.gcd 19)
      (A.gcd 285 * k.gcd 13) (7410*(4*k*p*p))).length = normCount A p k := by
  rw [show 7410*(4*k*p*p) = 4*7410*k*p*p by ring]
  simp only [normCount,rows,second,third,layer,rangeSum,List.length_flatMap,lengths]

theorem positive (A k : ℕ) (hk : 0 < k) :
    0 < k/k.gcd 2 ∧ 0 < A.gcd 494*k.gcd 15 ∧
    0 < A.gcd 390*k.gcd 19 ∧ 0 < A.gcd 285*k.gcd 13 := by
  refine ⟨Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hk),?_,?_,?_⟩ <;>
    exact Nat.mul_pos (Nat.gcd_pos_of_pos_right _ (by decide)) (Nat.gcd_pos_of_pos_left _ hk)

theorem finite (A p k : ℕ) (hk : 0 < k) : Finite (PointSet A p k) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := positive A k hk
  exact (coordEquiv h₁ h₂ h₃ h₄ (4*k*p*p)).finite_iff.mpr inferInstance

theorem card_norm (A p k : ℕ) (hk : 0 < k) :
    Nat.card (PointSet A p k) = normCount A p k := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := positive A k hk
  exact (card_rows h₁ h₂ h₃ h₄ (4*k*p*p)).trans (norm_length A p k)

def divisors (A : ℕ) := factors.toFinset.filter fun i => i ∣ A

theorem divisor_pos {A : ℕ} (k : ↥(divisors A)) : 0 < k.val :=
  Nat.pos_of_dvd_of_pos ((listed _).mp (List.mem_toFinset.mp
    (mem_filter.mp k.property).1)) (by decide)

abbrev Pair (A p : ℕ) (k : ↥(divisors A)) :=
  PointSet A p k.val ⊕ PointSet A p (2*k.val)

abbrev Reps (A p : ℕ) := Σ k : ↥(divisors A), Pair A p k

instance pair_finite (A p : ℕ) (k : ↥(divisors A)) : Finite (Pair A p k) := by
  have h := divisor_pos k
  have := finite A p k.val h
  have := finite A p (2*k.val) (by omega)
  unfold Pair
  infer_instance

theorem pair_card (A p : ℕ) (k : ↥(divisors A)) :
    Nat.card (Pair A p k) = normCount A p k.val + normCount A p (2*k.val) := by
  have h := divisor_pos k
  have := finite A p k.val h
  have := finite A p (2*k.val) (by omega)
  rw [Pair,Nat.card_sum,card_norm _ _ _ h,card_norm _ _ _ (by omega)]

theorem card_projective (A p : ℕ) : Nat.card (Reps A p) / 2 = projective A p := by
  have ht : factors.Nodup := by decide
  rw [Reps,Nat.card_sigma]
  simp_rw [pair_card]
  unfold projective
  apply congrArg (fun n : ℕ => n/2)
  refine (sum_finset_coe (fun k => normCount A p k + normCount A p (2*k)) (divisors A)).trans ?_
  rw [divisors,sum_filter,List.sum_toFinset _ ht]

end Pollock.Moment.Paths
