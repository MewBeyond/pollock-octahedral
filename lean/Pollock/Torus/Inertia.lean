module

public import Pollock.Torus.Local
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Two-dimensional Weil-Deligne computations at two. The representation
    types themselves come from local transfer. All vectors and commutants
    in the Euler terms are taken over the complex numbers. -/
@[expose] public section
noncomputable section
namespace Pollock

inductive DyadicType where
  | steinberg
  | tame
  deriving DecidableEq

namespace Torus.Inertia
open Matrix

abbrev V := Fin 2 → ℂ
abbrev M := Matrix (Fin 2) (Fin 2) ℂ

def N : M := !![0,1;0,0]
def axis : M := !![1,0;0,-1]
def inertia (z : ℂ) : M := !![z,0;0,z^2]
def exchange (a b : ℂ) : M := !![0,a;b,0]
def frob (r : ℂ) : M := !![r,0;0,2*r]

theorem std_kernel (v : V) : N *ᵥ v = 0 ↔ v 1 = 0 := by
  constructor
  · intro h
    simpa [N,mulVec,dotProduct,Fin.sum_univ_two] using congrFun h 0
  · intro h
    funext i
    fin_cases i <;> simp [N,mulVec,dotProduct,Fin.sum_univ_two,h]

theorem std_frob {v : V} (hv : N *ᵥ v = 0) (r : ℂ) : frob r *ᵥ v = r • v := by
  have e := (std_kernel v).mp hv
  funext i
  fin_cases i <;> simp [frob,mulVec,dotProduct,Fin.sum_univ_two,e]

theorem monodromy (r : ℂ) : frob r * N = (1/2:ℂ) • (N*frob r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frob,N]

theorem special_line (T : M) :
    T.trace = 0 ∧ T*N = N*T ↔ ∃ c : ℂ, T = c • N := by
  constructor
  · rintro ⟨h,e⟩
    have a := congrArg (fun x : M => x 0 0) e
    have b := congrArg (fun x : M => x 0 1) e
    simp only [Matrix.mul_apply,Fin.sum_univ_two] at a b
    simp [N] at a b
    simp [trace,Fin.sum_univ_two] at h
    refine ⟨T 0 1,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N]
    · linear_combination (h+b)/2
    · exact a.symm
    · linear_combination (h-b)/2
  · rintro ⟨c,rfl⟩
    simp [trace,N,Fin.sum_univ_two]

theorem special_action {T : M} (h : T.trace = 0 ∧ T*N = N*T) (r : ℂ) :
    frob r * T = (1/2:ℂ) • (T*frob r) := by
  obtain ⟨c,rfl⟩ := (special_line T).mp h
  rw [Matrix.mul_smul,Matrix.smul_mul,monodromy,smul_comm]

variable {z : ℂ}

theorem distinct (hz : z^3 = 1) (h : z ≠ 1) :
    z ≠ 0 ∧ z^2 ≠ 1 ∧ z ≠ z^2 := by
  have a : z ≠ 0 := fun e => by rw [e] at hz;norm_num at hz
  refine ⟨a,?_,?_⟩
  · intro e
    rw [pow_succ,e,one_mul] at hz
    exact h hz
  · intro e
    have v : z*1 = z*z := by rw [mul_one,← sq];exact e
    exact h (mul_left_cancel₀ a v).symm

theorem no_std (hz : z^3 = 1) (h : z ≠ 1) {v : V} (hv : inertia z *ᵥ v = v) :
    v = 0 := by
  have x := congrFun hv 0
  have y := congrFun hv 1
  simp [inertia,mulVec,dotProduct,Fin.sum_univ_two] at x y
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp (show (z-1)*v 0 = 0 by linear_combination x)).resolve_left
      (sub_ne_zero.mpr h)
  · exact (mul_eq_zero.mp (show (z^2-1)*v 1 = 0 by linear_combination y)).resolve_left
      (sub_ne_zero.mpr (distinct hz h).2.1)

theorem tame_line (hz : z^3 = 1) (h : z ≠ 1) (T : M) :
    T.trace = 0 ∧ T*inertia z = inertia z*T ↔ ∃ c : ℂ, T = c • axis := by
  constructor
  · rintro ⟨g,e⟩
    have a := congrArg (fun x : M => x 0 1) e
    have b := congrArg (fun x : M => x 1 0) e
    simp only [Matrix.mul_apply,Fin.sum_univ_two] at a b
    simp [inertia] at a b
    have ne := sub_ne_zero.mpr (distinct hz h).2.2
    have va := (mul_eq_zero.mp (show (z-z^2)*T 0 1 = 0 by linear_combination -a)).resolve_left ne
    have vb := (mul_eq_zero.mp (show (z-z^2)*T 1 0 = 0 by linear_combination b)).resolve_left ne
    simp [trace,Fin.sum_univ_two] at g
    refine ⟨T 0 0,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axis,va,vb]
    linear_combination g
  · rintro ⟨c,rfl⟩
    constructor
    · simp [axis,trace,Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [inertia,axis] <;> ring

theorem tame_action (hz : z^3 = 1) (h : z ≠ 1) {T : M}
    (e : T.trace = 0 ∧ T*inertia z = inertia z*T) (a b : ℂ) :
    exchange a b*T = (-1:ℂ) • (T*exchange a b) := by
  obtain ⟨c,rfl⟩ := (tame_line hz h T).mp e
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axis,exchange] <;> ring

theorem wild_twist {v : V} (h : (-1:ℂ) • v = v) : v = 0 := by
  funext i
  have g := congrFun h i
  simp only [Pi.smul_apply,smul_eq_mul] at g
  change v i = 0
  linear_combination -g/2

end Torus.Inertia
end Pollock
