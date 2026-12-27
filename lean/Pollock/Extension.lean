module

public import Pollock.Finite

/-! The certified finite range and its precise external input. -/
@[expose] public section
namespace Pollock

theorem initial_seven : Covers 7 0 65285683 := by
  have h₁ := greedy small_five 164 (by decide)
  have h₂ := greedy h₁ 1224 (by decide)
  intro n _ hb
  by_cases e : n ≤ 11579
  · exact small_seven n (Nat.zero_le n) e
  · exact h₂ n (by omega) (hb.trans (by decide))

theorem seven_up_to {b i j k : ℕ} (h : Covers 4 65285684 b)
    (a₁ : 2*i*(i-1)+65285684 ≤ b)
    (a₂ : 2*j*(j-1)+65285684 ≤ b+oct i)
    (a₃ : 2*k*(k-1)+65285684 ≤ b+oct i + oct j) :
    Covers 7 0 (b + oct i + oct j + oct k) := by
  intro n hl hu
  by_cases e : n ≤ 65285683
  · exact initial_seven n hl e
  · exact greedy (greedy (greedy h i a₁) j a₂) k a₃ n (by omega) hu

theorem glue {k a b c : ℕ} (h₁ : Covers k a b) (h₂ : Covers k (b+1) c) : Covers k a c := by
  intro n ha hc
  by_cases hb : n ≤ b
  · exact h₁ n ha hb
  · exact h₂ n (by omega) hc

end Pollock
