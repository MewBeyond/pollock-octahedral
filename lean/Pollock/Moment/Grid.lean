module

public import Pollock.Even.Packet

/-! The first moment uses only primes in a fixed band. Every floor,
    ceiling and local comparison in this table is kernel-evaluated. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Sharp Pollock.Even

def band : Finset ℕ := (range 500).filter fun p => 121 < p ∧ p.Prime

def b (p : ℕ) := lowA 900 p 1
def c (p : ℕ) := lowD p 1

def bandCheck (p : ℕ) : Prop :=
  0 < c p ∧ 0 ≤ b p ∧ b p < 4*c p

instance (p : ℕ) : Decidable (bandCheck p) := by unfold bandCheck; infer_instance

set_option maxHeartbeats 0 in
theorem numeric :
    (∀ p ∈ band, bandCheck p) ∧
    415000 ≤ (∑ p ∈ band, ⌊1000000 * b p / 2⌋) ∧
    (∑ p ∈ band, ⌈1000000 * c p⌉) ≤ 227000 := by
  decide +kernel

theorem member {p : ℕ} (hp : p ∈ band) :
    121 < p ∧ p < 500 ∧ p.Prime := by
  obtain ⟨a,b,c⟩ := mem_filter.mp hp
  exact ⟨b,mem_range.mp a,c⟩

theorem subset : band ⊆ oddPrimes := by
  intro p hp
  obtain ⟨a,b,c⟩ := member hp
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, c⟩

theorem disjoint (A : ℕ) : Disjoint band (removed A) := by
  apply Finset.disjoint_left.mpr
  intro p hp h
  have t := (member hp).1
  have r := (Chandee.four_primes h).2.2
  omega

theorem sum_b : 0.415 ≤ ∑ p ∈ band, (b p:ℝ)/2 := by
  have h := Int.cast_le (R := ℚ) |>.mpr numeric.2.1
  rw [Int.cast_sum] at h
  have e := h.trans (Finset.sum_le_sum (fun p _ => Int.floor_le (1000000*b p/2)))
  have g := Rat.cast_le (K := ℝ) |>.mpr e
  push_cast at g
  simp_rw [mul_div_assoc, ← Finset.mul_sum] at g
  linarith

theorem sum_c : ∑ p ∈ band, (c p:ℝ) ≤ 0.227 := by
  have h := Int.cast_le (R := ℚ) |>.mpr numeric.2.2
  rw [Int.cast_sum] at h
  have e := (Finset.sum_le_sum (s := band) (fun p _ => Int.le_ceil (1000000*c p))).trans h
  rw [← Finset.mul_sum] at e
  have g := Rat.cast_le (K := ℝ) |>.mpr e
  push_cast at g
  linarith

end Pollock.Moment
