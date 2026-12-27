module

public import Pollock.Moment.Small

/-! The return counts bound sums of squares against the mass of the
    target row. There is no need to compute a Hecke eigenvalue. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Sharp Pollock.Even

variable {A d p : ℕ} {f X : Fin d → ℝ} {M : Volume A d f}

structure Return (M : Volume A d f) (p : ℕ) (X : Fin d → ℝ) where
  matrix : Neighbors M p X
  count : matrix.loops * projective A 1 = projective A p + p * projective A 1

theorem second (h : AtTarget M) (ha : A = 3705) (R : Return M p X) :
    (p:ℝ) * (∑ i, f i^2 * X i^2) + ((p:ℝ)+1)^2 =
      (35/2)*((projective 3705 p:ℝ)+4*p) := by
  have z := M.frame.complete
  rw [full_row M h ha] at z
  have a := R.matrix.second
  have g := R.count
  subst A
  rw [orders.2.2.2] at g
  have b := congrArg (Nat.cast (R := ℝ)) g
  push_cast at b
  have e : M.μ 0 = 1/70 := by linarith
  rw [e] at a
  linarith only [a,b]

theorem minor (h : AtTarget M) (ha : A = 3705) (R : Return M p X) (hp : p = 11 ∨ p = 17) :
    (∑ i, f i^2 * shrink 1 (X i)) ≤ 0.28*69 := by
  have a := second h ha R
  simp only [shrink,show ¬(1:ℕ)=2 by decide,ite_false,← mul_div_assoc,← sum_div]
  rcases hp with rfl|rfl
  · rw [paths.2.1] at a
    push_cast at a
    linarith
  · rw [paths.2.2] at a
    push_cast at a
    linarith

theorem major (h : AtTarget M) (ha : A = 3705) (R : Return M 7 X) (j : ℕ) :
    (∑ i, f i^2 * shrink j (X i)) ≤ 0.47*69 := by
  have a := second h ha R
  rw [paths.1] at a
  push_cast at a
  by_cases hj : j = 2
  · have eq (i : Fin d) :
        f i^2 * shrink j (X i) = ((f i^2 * X i^2)*2 + f i^2)/9 := by
      rw [shrink,ite_eq_left hj]
      ring
    simp_rw [eq]
    rw [← sum_div,sum_add_distrib,← sum_mul,full_row M h ha]
    linarith
  · simp only [shrink,ite_eq_right hj,← mul_div_assoc,← sum_div]
    linarith

end Pollock.Moment
