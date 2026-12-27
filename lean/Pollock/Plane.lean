module

public import Pollock.Curve
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Pollock.Plane
open Polynomial
variable {K : Type*} [Field K]
def cubic (l : K) : K[X][X] :=
  X^3 + (C (C (2:K)⁻¹)*X + C (X^3 + (C (2:K)⁻¹*X - C (3*l/2))))
def conic (K : Type*) [Field K] : K[X][X] :=
  X^2 + (C (-X)*X + C (X^2 + C (2:K)⁻¹))

private theorem low (u v : K[X]) :
    (C u*X+C v).natDegree ≤ 1 := by
  refine (natDegree_add_le ..).trans (max_le ?_ ?_)
  · exact natDegree_mul_le.trans (by simp)
  · simp

private theorem root_linear (y u v : K[X]) (n : ℕ) (hn : 2 ≤ n)
    (hu : u.natDegree ≤ 1) (hv : v.natDegree ≤ n)
    (e : y^n + (u*y+v) = 0) : y.natDegree ≤ 1 := by
  by_contra! big
  have h : (u*y+v).natDegree < (y^n).natDegree := by
    rw [natDegree_pow]
    refine lt_of_le_of_lt (natDegree_add_le ..) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt natDegree_mul_le ?_
      nlinarith
    · nlinarith
  have d := natDegree_add_eq_left_of_natDegree_lt h
  rw [e,natDegree_zero] at d
  omega

private theorem test (u v : K[X]) (n : ℕ) (hn : n = 2 ∨ n = 3)
    (hu : u.natDegree ≤ 1) (hv : v.natDegree ≤ n)
    (no : ∀ a b : K, ¬ ∀ x : K, (a*x+b)^n + ((u.eval x)*(a*x+b)+v.eval x) = 0) :
    Irreducible (X^n + (C u*X+C v)) := by
  have t : (C u*X+C v).natDegree < (X^n : K[X][X]).natDegree := by
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt (low ..) (by omega)
  have h := (monic_X_pow n).add_of_left (degree_lt_degree t)
  have d := natDegree_add_eq_left_of_natDegree_lt t
  rw [natDegree_X_pow] at d
  rw [h.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_not_isRoot h.ne_zero]
  intro y hy
  simp only [IsRoot,eval_add,eval_pow,eval_X,eval_mul,eval_C] at hy
  obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one
    (root_linear y u v n (by omega) hu hv hy)
  apply no a b
  intro x
  simpa only [eval_zero,eval_add,eval_mul,eval_pow,eval_C,eval_X] using
    congrArg (eval x) hy

private theorem two (h : (6:K) ≠ 0) : (2:K) ≠ 0 := fun e => h (by linear_combination 3*e)

/-- The monic model, divided by the leading coefficient 2. K may itself
    be an algebraic closure in characteristic greater than three. -/
theorem cubic_irreducible {l : K} (h : (6:K) ≠ 0) (hl : l ≠ 0) :
    Irreducible (cubic l) := by
  unfold cubic
  apply test _ _ _ (Or.inr rfl) (by simp)
  · refine (natDegree_add_le ..).trans (max_le (by simp) ?_)
    refine (natDegree_sub_le ..).trans (max_le ?_ (by simp))
    exact natDegree_mul_le.trans (by simp)
  intro a b he
  apply hl
  refine (Curve.graph_line (l := l) (a := a) (b := b) h ?_).1
  intro x
  have q := he x
  simp only [eval_C,eval_add,eval_pow,eval_X,eval_sub,eval_mul] at q
  have h₂ := two h
  field_simp at q
  unfold Curve.C
  linear_combination q

theorem no_conic_line {a b : K} (h : (6:K) ≠ 0)
    (ok : ∀ x, Curve.D x (a*x+b) 1 = 0) : False := by
  have z := ok 0
  have p := ok 1
  have m := ok (-1)
  unfold Curve.D at *
  have e : 2*b^2+1 = 0 := by linear_combination z
  have f : b*(2*a-1)*4 = 0 := by linear_combination p-m
  have g : 4*a^2-4*a+4 = 0 := by linear_combination p+m-2*z
  have bn : b ≠ 0 := by intro hb; simp [hb] at e
  have fn : (4:K) ≠ 0 := by rw [show (4:K) = 2*2 by ring]; exact mul_ne_zero (two h) (two h)
  have aq := (mul_eq_zero.mp ((mul_eq_zero.mp f).resolve_right fn)).resolve_left bn
  apply h
  linear_combination 2*g - 2*(2*a-1)*aq

theorem conic_irreducible (h : (6:K) ≠ 0) : Irreducible (conic K) := by
  unfold conic
  apply test _ _ _ (Or.inl rfl) (by simp)
  · exact (natDegree_add_le ..).trans (by simp)
  intro a b he
  apply no_conic_line (a := a) (b := b) h
  intro x
  have q := he x
  simp only [eval_C,eval_add,eval_pow,eval_X,eval_neg] at q
  have h₂ := two h
  field_simp at q
  unfold Curve.D
  linear_combination q

theorem zero_factor : cubic (0 : K) = (X+C X)*conic K := by
  simp only [cubic,conic,mul_zero,zero_div,map_zero,sub_zero,map_add,map_neg,map_pow,map_mul]
  ring

end Pollock.Plane
