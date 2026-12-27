module

public import Pollock.Orbit.Index
public import Mathlib.Analysis.Complex.Basic

/-! Counting all products of a triangular representative with the
    degree-p correspondence. The central terms occur with multiplicity p. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit.Powers
open Finset

def poly (p : ℕ) (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => z
  | e+2 => z * poly p z (e+1) - p * poly p z e

def layer (p : ℕ) (f : ℕ → ℕ → ℕ → ℂ) (a d : ℕ) :=
  ∑ b ∈ range (p^a), f a d b

def full (p : ℕ) (f : ℕ → ℕ → ℕ → ℂ) (e : ℕ) :=
  ∑ a ∈ range (e+1), layer p f a (e-a)

theorem rectangles (u v : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ range v, ∑ j ∈ range u, f (j+u*i) = ∑ x ∈ range (u*v), f x := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add]
    simp only [Nat.add_comm]

structure Rules (p : ℕ) (z : ℂ) (f : ℕ → ℕ → ℕ → ℂ) : Prop where
  central : ∀ a d b, f (a+1) (d+1) (p*b) = f a d b
  period : ∀ a d b c, f a d (b+p^a*c) = f a d b
  neighbors : ∀ a d b, z*f a d b =
    f a (d+1) (p*b) + ∑ c ∈ range p, f (a+1) d (b+p^a*c)

namespace Rules
variable {p : ℕ} {z : ℂ} {f : ℕ → ℕ → ℕ → ℂ} (r : Rules p z f)
include r

theorem repeats (a d : ℕ) :
    ∑ b ∈ range (p^(a+1)), f (a+1) (d+1) (p*b) = p * layer p f a d := by
  rw [pow_succ,← rectangles]
  simp only [r.central,r.period,sum_const,card_range,nsmul_eq_mul,layer]

theorem right_layer (a d : ℕ) :
    z * layer p f a d =
    layer p f (a+1) d + ∑ b ∈ range (p^a), f a (d+1) (p*b) := by
  unfold layer
  rw [mul_sum]
  simp_rw [r.neighbors]
  rw [sum_add_distrib,add_comm,sum_comm (s := range (p^a)) (t := range p),rectangles,pow_succ]

theorem recursion (e : ℕ) :
    z * full p f (e+1) = full p f (e+2) + p*full p f e := by
  unfold full
  rw [mul_sum]
  simp_rw [r.right_layer]
  rw [sum_add_distrib,sum_range_succ' (n := e+2),sum_range_succ' (n := e+1)
    (f := fun a => ∑ b ∈ range (p^a), f a (e+1-a+1) (p*b))]
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,r.repeats,← mul_sum]
  have zero : ∑ b ∈ range (p^0), f 0 (e+1+1) (p*b) = layer p f 0 (e+2) := by
    simp [layer]
  rw [zero]
  ring

theorem first : full p f 1 = z*f 0 0 0 := by
  rw [r.neighbors]
  simp [full,layer,sum_range_succ',add_comm]

theorem evaluate (e : ℕ) : full p f e = poly p z e * f 0 0 0 := by
  induction e using Nat.twoStepInduction with
  | zero => simp [poly,full,layer]
  | one => exact r.first
  | more e ih jh =>
    have h := r.recursion e
    rw [ih,jh] at h
    rw [poly]
    linear_combination -h

end Rules
end Pollock.Orbit.Powers
