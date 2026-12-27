module

public import Pollock.Sharp.Result
public import Pollock.Range

/-! The first prime-scale improvement overlaps the externally checked
    interval. The later even and moment arguments do not need its sieve. -/
@[expose] public section
namespace Pollock.Sharp

theorem overlap : 10^44 ≤ B₇ := by decide +kernel

variable (bits : Words.PositivePassed 65285684 B₄)
  (F : LFamily) (input : Input F) (gm : GrenieMolteni) (g : GRH F)

include bits input gm g

theorem sieved_positive (n : ℕ) (lo : 251 ≤ n) : Strict.Sum 7 n := by
  rcases le_or_gt n B₇ with h|h
  · exact large_interval bits n lo h
  · exact positive F input gm g n ((show cutoff ≤ B₇ from
      (Nat.sub_le (10^44) 1).trans overlap).trans_lt h)

theorem sieved_seven (n : ℕ) (_lo : 1 ≤ n) :
    ∃ f : Fin 7 → ℕ, n = ∑ i, oct (f i) := by
  have range : Strict.Range 7 251 n := fun m hm _ => sieved_positive bits F input gm g m hm
  exact Strict.at_most range n le_rfl

theorem sieved_exceptions (n : ℕ) (lo : 1 ≤ n) :
    ¬ Strict.Sum 7 n ↔ n ∈ Strict.exceptions := by
  have range : Strict.Range 7 251 n := fun m hm _ => sieved_positive bits F input gm g m hm
  exact Strict.characterize range n lo le_rfl

end Pollock.Sharp
