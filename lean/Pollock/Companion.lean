module

public import Pollock.Companion.Example
public import Pollock.Companion.Result

/-! Interface for the external regular-form computation with adaptive digits. -/
@[expose] public section
namespace Pollock.Companion

abbrev Search := SearchFor forms
abbrev Board := BoardFor forms

theorem search_positive (jp : JonesPall) (d : Search) (n : ℕ) (h : 251 ≤ n) :
    Strict.Sum 7 n := positive jp.family d.cover n h

theorem search_exceptions (jp : JonesPall) (d : Search) (n : ℕ) (h : 1 ≤ n) :
    ¬ Strict.Sum 7 n ↔ n ∈ Strict.exceptions := exact_exceptions jp.family d.cover n h

theorem search_seven (jp : JonesPall) (d : Search) (n : ℕ) (h : 1 ≤ n) :
    ∃ g : Fin 7 → ℕ, n = ∑ i, oct (g i) := seven jp.family d.cover n h

theorem board_positive (jp : JonesPall) (d : Board) (n : ℕ) (h : 251 ≤ n) :
    Strict.Sum 7 n := search_positive jp d.search n h

theorem board_exceptions (jp : JonesPall) (d : Board) (n : ℕ) (h : 1 ≤ n) :
    ¬ Strict.Sum 7 n ↔ n ∈ Strict.exceptions := search_exceptions jp d.search n h

theorem board_seven (jp : JonesPall) (d : Board) (n : ℕ) (h : 1 ≤ n) :
    ∃ g : Fin 7 → ℕ, n = ∑ i, oct (g i) := search_seven jp d.search n h

end Pollock.Companion
