module

public import Pollock.Batch.Result
public import Pollock.Even.Result

/-! The overlap uses the kernel-computed interval. There is no C++
    coverage hypothesis in these conditional statements. -/
@[expose] public section
namespace Pollock

theorem overlap : Even.cutoff < batchLimit := by decide +kernel

theorem conditional_positive (F : LFamily) (input : Even.Input F) (gm : Even.PrimeIdeal)
    (g : SquarefreeGRH F) (n : ℕ) (hn : 251 ≤ n) :
    ∃ f : Fin 7 → ℕ, (∀ i, 0 < f i) ∧ n = ∑ i, oct (f i) := by
  rcases le_or_gt n batchLimit with h|h
  · exact batch_positive n hn h
  · exact Even.positive F input gm g n (overlap.trans h)

theorem conditional_exact (F : LFamily) (input : Even.Input F) (gm : Even.PrimeIdeal)
    (g : SquarefreeGRH F) (n : ℕ) (hn : 1 ≤ n) : ¬ Strict.Sum 7 n ↔ n ∈ Strict.exceptions := by
  have h : Strict.Range 7 251 n := fun m hm _ => conditional_positive F input gm g m hm
  exact Strict.characterize h n hn le_rfl

theorem conditional_seven (F : LFamily) (input : Even.Input F) (gm : Even.PrimeIdeal)
    (g : SquarefreeGRH F) (n : ℕ) (_hn : 1 ≤ n) : ∃ f : Fin 7 → ℕ, n = ∑ i, oct (f i) := by
  have h : Strict.Range 7 251 n := fun m hm _ => conditional_positive F input gm g m hm
  exact Strict.at_most h n le_rfl

end Pollock
