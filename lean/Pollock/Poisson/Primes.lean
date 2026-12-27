module

public import Pollock.Poisson.Geometric
public import Pollock.Sharp.Products

/-! The finite Dirichlet polynomial. At a standard factor the power
    sum is twice the stored coefficient. -/
@[expose] public section
noncomputable section
namespace Pollock
namespace Sharp

def sumAll (f : ℕ → ℕ → ℝ) := powers f 2 + ∑ p ∈ oddPrimes, powers f p

def stdTerm (K : Kernels) (X : ℕ) (t : Chandee.Coeff) (p k : ℕ) :=
  K.A X (p^k) k * (2*t p k)

def negTerm (K : Kernels) (t : ℕ → ℝ) (p k : ℕ) :=
  -(K.D (p^k) k*t (p^k))

end Sharp

namespace Poisson
open Finset Sharp Side

theorem eval_powers (b : ℝ) (f : ℕ → ℝ → ℝ) (v : ℕ → ℝ) {p : ℕ} (hp : 1 < p)
    (h : ∀ k, 0 < k → 1 < p^k → p^k < 1600 → Eval b (f k) (v k)) :
    Eval b (fun a => powers (fun _ k => f k a) p) (powers (fun _ k => v k) p) := by
  apply Eval.finite (range 10)
    (fun j a => if p^(j+1) < 1600 then f (j+1) a else 0)
    (fun j => if p^(j+1) < 1600 then v (j+1) else 0)
  intro j _
  by_cases he : p^(j+1)<1600
  · simp only [ite_eq_left he]
    exact h _ (by omega) (one_lt_pow₀ hp (by omega)) he
  · simp only [ite_eq_right he]
    exact Eval.zero _

theorem eval_all (b : ℝ) (f : ℕ → ℕ → ℝ → ℝ) (v : ℕ → ℕ → ℝ)
    (h : ∀ p k, 0 < k → 1 < p^k → p^k < 1600 → Eval b (f p k) (v p k)) :
    Eval b (fun a => sumAll (fun p k => f p k a)) (sumAll v) := by
  refine (eval_powers b (f 2) (v 2) (by decide : 1 < 2) (h 2)).add ?_
  refine Eval.finite oddPrimes (fun p a => powers (fun q k => f q k a) p)
    (fun p => powers v p) ?_
  intro p hp
  have e := (mem_filter.mp hp).2.1
  exact eval_powers b (f p) (v p) (by omega : 1 < p) (h p)

def primes (s : Side) (X : ℕ) (c : ℕ → ℕ → ℝ) (a : ℝ) :=
  sumAll fun p k => (s.sign*c p k)*coefficient s X (p^k) k a

theorem central_primes (X : ℕ) (c : Chandee.Coeff) :
    Eval 0 (primes central X (fun p k => 2*c p k)) (sumAll (stdTerm Series.concrete X c)) := by
  apply eval_all 0 (fun p k a => (central.sign*(2*c p k))*coefficient central X (p^k) k a)
  intro p k hk hn _
  exact ((central_term (X := X) hn hk).scale (central.sign*(2*c p k))).change
    (fun _ _ => rfl) (by simp only [sign,stdTerm]; ring)

theorem edge_primes (c : ℕ → ℝ) :
    Eval (1/2) (primes edge 1600 (fun p k => c (p^k))) (sumAll (negTerm Series.concrete c)) := by
  apply eval_all (1/2) (fun p k a => (edge.sign*c (p^k))*coefficient edge 1600 (p^k) k a)
  intro p k hk hn hu
  exact ((edge_term hn hu hk).scale (edge.sign*c (p^k))).change
    (fun _ _ => rfl) (by simp only [sign,negTerm]; ring)

end Poisson
end Pollock
