module

public import Pollock.Even.Sphere

/-! Fixed directions of a primitive element. A prime in the norm
    specifies a unique exchanged edge. Away from the norm the characteristic
    polynomial gives the possible eigenlines for a nonscalar reduction. -/
@[expose] public section
noncomputable section
namespace Pollock.Even.Based

open Finset Stabilizer

def roots (k t p : ℕ) [NeZero p] : Finset (ZMod p) :=
  if p ∣ k then {0} else Finset.univ.filter fun x => x*x-(t:ZMod p)*x+k = 0

theorem exchanged {k t p : ℕ} [NeZero p] (h : p ∣ k) : roots k t p = {0} :=
  ite_eq_left h

theorem characteristic {k t p : ℕ} [NeZero p] (h : ¬ p ∣ k) (x : ZMod p) :
    x ∈ roots k t p ↔ x*x-(t:ZMod p)*x+k = 0 := by simp [roots,h]

abbrev Fixed (A k t : ℕ) :=
  (Fin (flag A 3) → ↥(roots k t 3)) ×
  (Fin (flag A 5) → ↥(roots k t 5)) ×
  (Fin (flag A 13) → ↥(roots k t 13)) ×
  (Fin (flag A 19) → ↥(roots k t 19))

def product (A k t : ℕ) :=
  (roots k t 3).card^flag A 3 * (roots k t 5).card^flag A 5 *
  (roots k t 13).card^flag A 13 * (roots k t 19).card^flag A 19

theorem fixed_card (A k t : ℕ) : Nat.card (Fixed A k t) = product A k t := by
  simp only [Fixed,Nat.card_prod,Nat.card_fun,Nat.card_fin,product]
  simp [Nat.card_eq_fintype_card,mul_assoc]

instance sphere_finite (k : ℕ) : Finite (Sphere.Points k) :=
  @Sphere.extend_finite _ (Sphere.extend Sphere.weigh) k
    (fun j => @Sphere.extend_finite _ Sphere.weigh j Sphere.one_finite)

abbrev Pure (A k : ℕ) := ↥(Sphere.Points k) × Fixed A k 0

instance fixed_finite (A k t : ℕ) : Finite (Fixed A k t) := by
  unfold Fixed
  infer_instance

instance pure_finite (A k : ℕ) : Finite (Pure A k) := by
  unfold Pure
  infer_instance

def pureWeight (A k : ℕ) := r₃ k * product A k 0

theorem pure_card (A k : ℕ) : Nat.card (Pure A k) = pureWeight A k := by
  rw [Pure,Nat.card_prod,Sphere.card,fixed_card]
  rfl

def odd (A : ℕ) := factors.toFinset.filter fun k => k ∣ A

abbrev Signed (A : ℕ) := Σ k : ↥(odd A), Pure A k.val ⊕ Pure A (2*k.val)

def sumPure (A : ℕ) := (factors.map fun k =>
  if k ∣ A then pureWeight A k + pureWeight A (2*k) else 0).sum

theorem signed_card (A : ℕ) : Nat.card (Signed A) = sumPure A := by
  rw [Signed,Nat.card_sigma]
  simp only [Nat.card_sum,pure_card]
  refine (sum_finset_coe (fun k => pureWeight A k + pureWeight A (2*k)) (odd A)).trans ?_
  rw [odd,sum_filter,List.sum_toFinset _ (by decide : factors.Nodup)]
  rfl

/-- Positive traces. Norm and trace (1,2) give the identity.
    For (1,1) and (3,3) use doubled coordinates of squared norm three.
    For (2,2) use integral pure coordinates of squared norm one. -/
abbrev Positive (A : ℕ) := Directions A 1 ⊕
  (↥(Sphere.Points 3) × Fixed A 1 1) ⊕
  (↥(Sphere.Points 1) × Fixed A 2 2) ⊕
  (Fin (flag A 3) × ↥(Sphere.Points 3) × Fixed A 3 3)

instance positive_finite (A : ℕ) : Finite (Positive A) := by
  unfold Positive
  infer_instance

def posWeight (A : ℕ) :=
  2^places A * 2^flag A 19 * H A +
    r₃ 3 * product A 1 1 + r₃ 1 * product A 2 2 +
    flag A 3 * r₃ 3 * product A 3 3

theorem positive_card (A : ℕ) : Nat.card (Positive A) = posWeight A := by
  simp only [Positive,posWeight,Nat.card_sum]
  rw [directions,Nat.card_prod,Sphere.card,fixed_card,Nat.card_prod,Sphere.card,fixed_card,
    Nat.card_prod,Nat.card_fin,Nat.card_prod,Sphere.card,fixed_card]
  ring

/-- Two copies for the two choices of global sign. -/
abbrev Markers (A : ℕ) := (Fin 2 × Positive A) ⊕ Signed A

def number (A : ℕ) := 2*posWeight A + sumPure A

theorem marker_card (A : ℕ) : Nat.card (Markers A) = number A := by
  rw [Markers,Nat.card_sum,Nat.card_prod,Nat.card_fin,positive_card,signed_card]
  rfl

theorem possibilities {k t : ℕ} (pos : 0 < k) (ht : 0 < t) (d : k ∣ t)
    (sq : t^2 ≤ 4*k) (sf : ¬ 4 ∣ k) :
    (k = 1 ∧ (t = 1 ∨ t = 2)) ∨ (k = 2 ∧ t = 2) ∨ (k = 3 ∧ t = 3) := by
  have le := Nat.le_of_dvd ht d
  have bound : t ≤ 4 := by nlinarith
  interval_cases t <;> omega

theorem odd_coords {x y z : ℤ} (q : x^2+y^2+z^2 = 3) :
    x^2 = 1 ∧ y^2 = 1 ∧ z^2 = 1 := by
  have h (a : ℤ) (ha : a^2 ≤ 3) : a^2 ≤ 1 := by
    have lo : -1 ≤ a := by nlinarith
    have hi : a ≤ 1 := by nlinarith
    nlinarith
  have a := h x (by nlinarith [sq_nonneg y,sq_nonneg z])
  have b := h y (by nlinarith [sq_nonneg x,sq_nonneg z])
  have c := h z (by nlinarith [sq_nonneg x,sq_nonneg y])
  omega

end Pollock.Even.Based
