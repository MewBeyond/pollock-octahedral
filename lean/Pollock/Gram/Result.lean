module

public import Pollock.Companion
public import Pollock.Gram.Verified

/-! Seven terms from a single finite search, with regularity proved in Lean. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
abbrev Search := Companion.SearchFor selected
abbrev Board := Companion.BoardFor selected

theorem search_positive (d : Search) (n : ℕ) (h : 251 ≤ n) :
    Strict.Sum 7 n := Companion.positive family d.cover n h

theorem search_exceptions (d : Search) (n : ℕ) (h : 1 ≤ n) :
    ¬ Strict.Sum 7 n ↔ n ∈ Strict.exceptions := Companion.exact_exceptions family d.cover n h

theorem search_seven (d : Search) (n : ℕ) (h : 1 ≤ n) :
    ∃ g : Fin 7 → ℕ, n = ∑ i, oct (g i) := Companion.seven family d.cover n h

theorem board_positive (d : Board) (n : ℕ) (h : 251 ≤ n) :
    Strict.Sum 7 n := search_positive d.search n h

theorem board_exceptions (d : Board) (n : ℕ) (h : 1 ≤ n) :
    ¬ Strict.Sum 7 n ↔ n ∈ Strict.exceptions := search_exceptions d.search n h

theorem board_seven (d : Board) (n : ℕ) (h : 1 ≤ n) :
    ∃ g : Fin 7 → ℕ, n = ∑ i, oct (g i) := search_seven d.search n h

end Pollock.Gram
