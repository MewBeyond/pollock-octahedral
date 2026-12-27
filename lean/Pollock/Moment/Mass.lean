module

public import Pollock.Moment.Matrix

/-! Dimension and mass product. The exact stabilizer at the chosen
    class also supplies the denominator for the return counts. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Sharp Pollock.Even

def numeratorAt (A : ℕ) := H A * 2^flag A 19 * projective A 1

def factor (A : ℕ) := if 247 ∣ A then (if 5 ∣ A then 55 else 40) else
  if 5 ∣ A then 6 else 2

def dimCap (A : ℕ) := if 247 ∣ A then classes A - 1 else H A - 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem mass_grid : ∀ A ∈ factors, A ≠ 3705 →
    factor A*dimCap A*(numeratorAt A-24) ≤ 24*(H A)^2 := by decide +kernel

variable {A d : ℕ} {f : Fin d → ℝ} (M : Volume A d f)

def AtTarget := M.stab 0 = projective A 1

theorem atom (h : AtTarget M) :
    M.μ 0 * numeratorAt A = 24 := by
  have t := M.atom 0
  unfold AtTarget at h
  unfold numeratorAt
  rw [h] at t
  push_cast at t ⊢
  linarith only [t]

theorem row (h : AtTarget M) : 24 * (1 + ∑ i, f i^2) = numeratorAt A := by
  have a := atom M h
  rw [← a]
  linear_combination (numeratorAt A : ℝ)*M.frame.complete

theorem joint (h : AtTarget M) (ha : A ∣ 3705) (hne : A ≠ 3705) :
    (factor A:ℝ) * d * (∑ i, f i^2) ≤ (H A:ℝ)^2 := by
  have hd : d ≤ dimCap A := by
    unfold dimCap
    split
    next e => have := M.trace ha e; omega
    have := M.coarse ha
    omega
  have g := mass_grid A ((listed A).mpr ha) hne
  have v := (Nat.mul_le_mul_right (numeratorAt A-24) (Nat.mul_le_mul_left (factor A) hd)).trans g
  have a := row M h
  have h₀ : (24:ℝ) ≤ numeratorAt A := by
    linarith only [a,show 0 ≤ ∑ i, f i^2 from sum_nonneg (fun _ _ => sq_nonneg _)]
  have b : 24 ≤ numeratorAt A := by exact_mod_cast h₀
  have u := Nat.cast_le (α := ℝ) |>.mpr v
  push_cast [Nat.cast_sub b] at u
  rw [← a] at u
  linarith only [u]

theorem full_row (h : AtTarget M) (ha : A = 3705) : (∑ i, f i^2) = 69 := by
  have a := row M h
  have e : numeratorAt A = 1680 := by
    rw [ha, numeratorAt, orders.2.2.2]
    decide
  rw [e] at a
  push_cast at a
  linarith

theorem full_dimension (ha : A = 3705) (M : Volume A d f) : d = 23 := by
  subst A
  have t := M.trace (by decide) (by decide)
  rw [trace_values.2.2.2] at t
  omega

end Pollock.Moment
