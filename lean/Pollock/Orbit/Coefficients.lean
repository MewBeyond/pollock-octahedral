module

public import Pollock.Orbit.Average
public import Pollock.Euler.Data

/-! Read every prime eigenvalue directly from the local Euler model.
    The normalized composite eigenvalue is computed over the reals. -/
@[expose] public section
noncomputable section
namespace Pollock.Chandee.Tower
open Finset Orbit
open scoped ComplexConjugate

def realPolynomial (p : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | e+2 => x * realPolynomial p x (e+1) - p * realPolynomial p x e

theorem realPolynomial_coe (p : ℕ) (x : ℝ) (e : ℕ) :
    (realPolynomial p x e:ℂ) = Powers.poly p (x:ℂ) e := by
  induction e using Nat.twoStepInduction with
  | zero => simp [realPolynomial,Powers.poly]
  | one => rfl
  | more j a b => rw [realPolynomial,Powers.poly];push_cast;rw [a,b]

variable {r D l : ℕ} (q : Shape r) (B : LocalData q.A D l)

theorem parameter (p : ℕ) (h : p ∈ q.s.primeFactors) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z+z⁻¹ = ((2*B.c p 1:ℝ):ℂ) := by
  have ht := (Nat.mem_primeFactors.mp h).1
  have ho : 2 < p := by
    have := Bundle.odd (unmarked q) ⟨p,h⟩
    change p%2=1 at this
    have := ht.two_le
    omega
  have hn : p ∉ removed q.A := fun e => Bundle.away (unmarked q) ⟨p,h⟩ (mem_filter.mp e).2
  obtain ⟨z,u,g,_⟩ := B.spherical ho ht hn
  have i : z⁻¹ = conj z := inv_eq_of_mul_eq_one_right (by
    rw [Complex.mul_conj,← Complex.sq_norm,u,one_pow,Complex.ofReal_one])
  refine ⟨z,u,?_⟩
  rw [i,Complex.add_conj,(g 1 (by decide)).1,pow_one]

def satake (p : ℕ) : ℂ :=
  if h : p ∈ q.s.primeFactors then (parameter q B p h).choose else 1

theorem satake_spec {p : ℕ} (h : p ∈ q.s.primeFactors) :
    ‖satake q B p‖ = 1 ∧ satake q B p + (satake q B p)⁻¹ = ((2*B.c p 1:ℝ):ℂ) := by
  rw [satake,dite_eq_left h]
  exact (parameter q B p h).choose_spec

def eigenvalue : ℝ :=
  ∏ p ∈ q.s.primeFactors,
    realPolynomial p (Real.sqrt p * (2*B.c p 1)) (q.s.factorization p) /
      geom p (q.s.factorization p)

def action : HeckeAction q.s (eigenvalue q B) where
  alpha := satake q B
  deligne _ h := (satake_spec q B h).1
  normalized := by
    rw [eigenvalue,Complex.ofReal_prod]
    apply prod_congr rfl
    intro p h
    rw [Complex.ofReal_div,realPolynomial_coe,Complex.ofReal_natCast,
      Complex.ofReal_mul,firstEigen,(satake_spec q B h).2]

theorem same_root {p : ℕ} (h : p ∈ q.s.primeFactors) :
    (action q B).alpha p + ((action q B).alpha p)⁻¹ = ((2*B.c p 1:ℝ):ℂ) :=
  (satake_spec q B h).2

end Pollock.Chandee.Tower
