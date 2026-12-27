module

public import Pollock.Orbit.Tensor
public import Pollock.Orbit.Products

/-! Evaluate the whole Hecke average from the degree-p equations,
    also for the empty product at index 1. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Finset

variable {s : ℕ}

local instance isPrime (p : ↥s.primeFactors) : Fact p.val.Prime :=
  ⟨(Nat.mem_primeFactors.mp p.property).1⟩

abbrev LocalMatrix (p : ↥s.primeFactors) := Split.M ℤ_[p.val]

abbrev Matrices (s : ℕ) := (p : ↥s.primeFactors) → LocalMatrix p

def insertMatrix (p : ↥s.primeFactors) (k : Index (p.val^s.factorization p.val)) :
    LocalMatrix p := k.matrix ℤ_[p.val]

def asMatrices (i : Translations s) : Matrices s := fun p => insertMatrix p (i p)

/-- Values of one unramified eigenfunction on integral matrix tuples.
    A singular coordinate may be assigned value zero. -/
structure Eigen (s : ℕ) (z : ℕ → ℂ) (x : ℂ) (y : Translations s → ℂ) where
  val : Matrices s → ℂ
  initial : val 1 = x
  given : ∀ i, val (asMatrices i) = y i
  equations : ∀ (p : ↥s.primeFactors) (v : Matrices s),
    Powers.LocalEigen p.val (z p.val) (fun A => val (Function.update v p A))

theorem Eigen.evaluate {x : ℂ} {y : Translations s → ℂ} {z : ℕ → ℂ} (H : Eigen s z x y) :
    ∑ i, y i = (∏ p ∈ s.primeFactors, Powers.poly p (z p) (s.factorization p)) * x := by
  have h (p : ↥s.primeFactors) :
      0 < Fintype.card (Index (p.val^s.factorization p.val)) :=
    Index.card_pos (pow_pos (Fact.out : p.val.Prime).pos _)
  have u := Tensor.combine (fun p : ↥s.primeFactors => (1:LocalMatrix p))
    insertMatrix H.val (fun p => Powers.poly p.val (z p.val) (s.factorization p.val))
    h (fun p v => (H.equations p v).all _)
  simp_rw [← H.given]
  simp only [← H.initial]
  rw [← prod_coe_sort s.primeFactors
    (fun p => Powers.poly p (z p) (s.factorization p))]
  exact u

end Pollock.Orbit
