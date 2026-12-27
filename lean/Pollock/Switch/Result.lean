module

public import Pollock.Companion
public import Pollock.Switch.Optimal

/-! The 95-form route with only the finite coverage hypothesis. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
theorem search_positive (d : Companion.Search) (n : ℕ) (h : 251 ≤ n) :
    Strict.Sum 7 n := Companion.search_positive jonesPall d n h

theorem search_exceptions (d : Companion.Search) (n : ℕ) (h : 1 ≤ n) :
    ¬ Strict.Sum 7 n ↔ n ∈ Strict.exceptions := Companion.search_exceptions jonesPall d n h

theorem search_seven (d : Companion.Search) (n : ℕ) (h : 1 ≤ n) :
    ∃ g : Fin 7 → ℕ, n = ∑ i, oct (g i) := Companion.search_seven jonesPall d n h

theorem board_positive (d : Companion.Board) (n : ℕ) (h : 251 ≤ n) :
    Strict.Sum 7 n := Companion.board_positive jonesPall d n h

theorem board_exceptions (d : Companion.Board) (n : ℕ) (h : 1 ≤ n) :
    ¬ Strict.Sum 7 n ↔ n ∈ Strict.exceptions := Companion.board_exceptions jonesPall d n h

theorem board_seven (d : Companion.Board) (n : ℕ) (h : 1 ≤ n) :
    ∃ g : Fin 7 → ℕ, n = ∑ i, oct (g i) := Companion.board_seven jonesPall d n h

end Pollock.Switch
