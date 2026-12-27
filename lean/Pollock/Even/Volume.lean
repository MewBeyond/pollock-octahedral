module

public import Pollock.Edges.Loops
public import Pollock.Spectral

/-! The mass after forgetting the dyadic parity line. -/
@[expose] public section
noncomputable section
namespace Pollock.Even

def OrderThreeReduction : Prop :=
  (∃ v : ℤ, 2*v = 1) ∨
  ∃ a b : ZMod 5, a*b ≠ 0 ∧ (a+b)^2 = a*b

theorem no_third_turn : ¬ OrderThreeReduction := by
  have h : ∀ a b : ZMod 5, a*b ≠ 0 → (a+b)^2 ≠ a*b := by decide +kernel
  rintro (⟨v,hv⟩|⟨a,b,hb,he⟩)
  · omega
  · exact h a b hb he

def gain (A : ℕ) := if 247 ∣ A then (if 5 ∣ A then 26 else 7) else 3^flag A 5

theorem gain_pos (A : ℕ) : 0 < gain A := by unfold gain; split_ifs <;> positivity

/-- Every stabilizer consists of actual projective rational elements.
    The weight bound uses the same local action as the trace. -/
structure Volume (A d : ℕ) (f : Fin d → ℝ) where
  μ : Fin (d+1) → ℝ
  stab : Fin (d+1) → ℕ
  transport : Stabilizer.Transport A 1 d stab μ
  edges : Edges.Scene transport
  frame : Orbit.Frame μ f

namespace Volume
variable {A d : ℕ} {f : Fin d → ℝ} (M : Volume A d f)

theorem positive (x : Fin (d+1)) : 0 < M.μ x := M.transport.positive x

theorem total : ∑ x, M.μ x = 1 := M.transport.total (by decide)

theorem atom (x : Fin (d+1)) :
    H A * M.μ x * (2^flag A 19 * M.stab x : ℕ) = 24 := by
  have h := M.transport.atom x
  rw [Nat.cast_one,mul_one] at h
  exact h

include M in
theorem trace (ha : A ∣ 3705) (hp : 247 ∣ A) : d+1 = classes A :=
  Based.dimension M.transport (M.edges.labeling ha) ha hp

theorem stabilizer (ha : A ∣ 3705) (x : Fin (d+1)) :
    2^flag A 19 * M.stab x * 3^flag A 5 ≤ 24 := Weights.no_line M.edges ha x

theorem lower (ha : A ∣ 3705) (x : Fin (d+1)) :
    (↑(3^flag A 5:ℕ):ℝ) ≤ H A*M.μ x := by
  have es : (↑(2^flag A 19*M.stab x:ℕ):ℝ) * ↑(3^flag A 5:ℕ) ≤ 24 := by
    exact_mod_cast M.stabilizer ha x
  have hv := mul_le_mul_of_nonneg_left es (mul_nonneg (Nat.cast_nonneg (H A)) (M.positive x).le)
  rw [← mul_assoc, M.atom x] at hv
  linarith only [hv]

include M in
theorem coarse (ha : A ∣ 3705) : d+1 ≤ H A := by
  have h (x) : 1 ≤ H A*M.μ x :=
    le_trans (by exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (3:ℕ)) : 1 ≤ 3^flag A 5)) (M.lower ha x)
  have h' := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [← Finset.mul_sum,M.total,mul_one,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at h'
  exact_mod_cast h'

include M in
theorem dimension (ha : A ∣ 3705) : gain A*d ≤ 3^flag A 5 * H A := by
  by_cases hp : 247 ∣ A
  · have he := M.trace ha hp
    have h : A = 247 ∨ A = 741 ∨ A = 1235 ∨ A = 3705 := by
      rw [← listed] at ha
      simp [factors] at ha
      omega
    obtain ⟨a,b,c,e⟩ := trace_values
    rcases h with rfl|rfl|rfl|rfl <;> simp only [a,b,c,e] at he <;>
      norm_num [gain,flag,H] <;> omega
  · rw [gain,ite_eq_right hp]
    exact Nat.mul_le_mul_left _ (Nat.le_of_succ_le (M.coarse ha))

include M in
theorem bessel (ha : A ∣ 3705) : (↑(3^flag A 5:ℕ):ℝ) * (∑ i, f i ^ 2) ≤ H A := by
  have h := mul_le_mul_of_nonneg_right (M.lower ha 0)
    (show 0 ≤ 1+∑ i, f i^2 by positivity)
  rw [mul_assoc _ (M.μ 0),M.frame.complete,mul_one] at h
  linarith only [h, Nat.cast_nonneg (α := ℝ) (3^flag A 5)]

end Volume
end Pollock.Even
