module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Order.Round
public import Pollock.Orbit.Split

/-! The integral basis 1,i,j,(1+i+j+k)/2. The multiplication law is
    checked simultaneously in characteristic zero and in every ring
    with a specified half. -/
@[expose] public section
noncomputable section
namespace Pollock.Hurwitz
open Quaternion
open scoped Quaternion

@[ext] structure H where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

variable {R : Type*} [CommRing R]

def eval (t : R) (x : H) : ℍ[R] :=
  ⟨x.a+t*x.d, x.b+t*x.d, x.c+t*x.d, t*x.d⟩

def rat := eval (1/2:ℚ)

def sub (x y : H) : H := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩

def prod (x y : H) : H :=
  let ⟨a,b,c,d⟩ := x
  let ⟨e,f,g,h⟩ := y
  ⟨a*e-b*f-b*g-b*h+c*f-c*g-d*g-d*h,
   a*f+b*e-b*g+c*f+c*h+d*f-d*g,
   a*g-b*g-b*h+c*e+c*f+c*h+d*f,
   a*h+2*b*g+b*h-2*c*f-c*h+d*e-d*f+d*g+d*h⟩

def scalar (a : ℤ) : H := ⟨a,0,0,0⟩

def grid (a b c d : ℤ) : H := ⟨a-d,b-d,c-d,2*d⟩

def weight (x : H) : ℤ :=
  x.a^2+x.a*x.d+x.b^2+x.b*x.d+x.c^2+x.c*x.d+x.d^2

theorem eval_grid {t : R} (ht : 2*t = 1) (a b c d : ℤ) :
    eval t (grid a b c d) = ⟨a,b,c,d⟩ := by
  apply Quaternion.ext <;> simp only [grid,eval] <;> push_cast <;>
    linear_combination (d:R)*ht

theorem eval_scalar (t : R) (a : ℤ) : eval t (scalar a) = (a:ℍ[R]) := by
  apply Quaternion.ext <;> simp [eval,scalar]

theorem eval_sub (t : R) (x y : H) :
    eval t (sub x y) = eval t x - eval t y := by
  apply Quaternion.ext <;> simp [eval,sub] <;> ring

set_option maxHeartbeats 650000 in
theorem eval_prod {t : R} (ht : 2*t = 1) (x y : H) :
    eval t (prod x y) = eval t x * eval t y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  apply Quaternion.ext <;>
    simp only [eval,prod,re_mul,imI_mul,imJ_mul,imK_mul] <;> push_cast
  · linear_combination ((b:R)*g+b*h-c*f+d*g+d*h*t+d*h)*ht
  · linear_combination ((b:R)*g-c*f-c*h-d*f+d*g-d*h*t)*ht
  · linear_combination ((b:R)*g+b*h-c*f-c*h-d*f-d*h*t)*ht
  · linear_combination ((b:R)*g-c*f-d*h*t)*ht

theorem eval_norm {t : R} (ht : 2*t = 1) (x : H) :
    (weight x:R) = normSq (eval t x) := by
  simp only [weight,normSq_def',eval]
  push_cast
  linear_combination (-(x.a:R)*x.d-x.b*x.d-x.c*x.d-2*x.d^2*t-x.d^2)*ht

theorem rat_injective : Function.Injective rat := by
  intro x y h
  have a := congrArg QuaternionAlgebra.re h
  have b := congrArg QuaternionAlgebra.imI h
  have c := congrArg QuaternionAlgebra.imJ h
  have d := congrArg QuaternionAlgebra.imK h
  simp only [rat,eval] at a b c d
  apply H.ext <;> apply Int.cast_injective (α := ℚ) <;> linarith

theorem rat_sub (x y : H) : rat (sub x y) = rat x - rat y := eval_sub _ _ _

theorem rat_prod (x y : H) : rat (prod x y) = rat x * rat y :=
  eval_prod (by norm_num) _ _

theorem rat_scalar (a : ℤ) : rat (scalar a) = (a:ℍ[ℚ]) := eval_scalar _ _

theorem rat_grid (a b c d : ℤ) : rat (grid a b c d) = ⟨a,b,c,d⟩ :=
  eval_grid (by norm_num) _ _ _ _

def size (x : H) := (weight x).toNat

theorem weight_nonneg (x : H) : 0 ≤ weight x := by
  have h : (0:ℚ) ≤ weight x := (eval_norm (t := (1/2:ℚ)) (by norm_num) x).symm ▸
    normSq_nonneg
  exact_mod_cast h

theorem cast_size (x : H) : (size x:ℤ) = weight x :=
  Int.toNat_of_nonneg (weight_nonneg _)

theorem eval_size {t : R} (ht : 2*t = 1) (x : H) :
    (size x:R) = normSq (eval t x) := by
  rw [← eval_norm ht,← cast_size,Int.cast_natCast]

theorem rat_size (x : H) : (size x:ℚ) = normSq (rat x) :=
  eval_size (by norm_num) _

theorem size_prod (x y : H) : size (prod x y) = size x * size y := by
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_mul,rat_size,rat_size,rat_size,rat_prod,map_mul]

theorem size_scalar (a : ℕ) : size (scalar a) = a^2 := by
  apply Nat.cast_injective (R := ℚ)
  rw [rat_size,rat_scalar,normSq_intCast,Int.cast_natCast,Nat.cast_pow]

theorem size_zero (x : H) : size x = 0 ↔ rat x = 0 := by
  rw [← normSq_eq_zero,← rat_size,Nat.cast_eq_zero]

end Pollock.Hurwitz
