import Pollock.PositiveEight

/-! Lightweight entry point for the unconditional theorem. -/
open Pollock

example : ∀ n : ℕ, 1 ≤ n → ∃ f : Fin 8 → ℕ, n = ∑ i, (2*(f i)^3+f i)/3 := theorem1
example : ∀ n : ℕ, 221 ≤ n →
    ∃ f : Fin 8 → ℕ, (∀ i, 0 < f i) ∧ n = ∑ i, (2*(f i)^3+f i)/3 := theorem1_positive

#check theorem1
#check theorem1_positive
#check theorem1_exact
#check sharp_eight
#print axioms Gram.unit_det
#print axioms Gram.reduce_four
#print axioms Gram.exclusion
#print axioms Gram.three_squares
#print axioms gauss
#print axioms asymmetric
#print axioms pairReduction
#print axioms Strict.eight_small
#print axioms Strict.big
#print axioms Strict.exceptions8_size
#print axioms theorem1
#print axioms theorem1_positive
#print axioms theorem1_exact
#print axioms sharp_eight
