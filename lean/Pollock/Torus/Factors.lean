module

public import Pollock.Torus.Measure

/-! Reconstruct the standard and adjoint factors for use in the local
    integral. The ramified character and twist have no power sums. -/
@[expose] public section
noncomputable section
namespace Pollock.Torus.Factors
open Chandee Finset

variable {A D q p : ℕ} (B : LocalData A D q)

def std (p : ℕ) : ℝ :=
  if p=2 then (1-B.twoData.r/Real.sqrt 2)⁻¹
  else if p ∣ q then (1-2*B.c p 1/Real.sqrt p)⁻¹
  else sphericalBase p (B.c p 1)

def adjoint (p : ℕ) : ℝ :=
  if p=2 then (1-B.twoData.s/2)⁻¹
  else if p ∣ q then (1-(1/(p:ℝ))^2)⁻¹
  else sphericalAdj p (B.c p 1)

def fromTraces (t : ℕ → ℝ) (r : ℝ) :=
  Real.exp (∑' j : ℕ, t (j+1) * r^(j+1)/(j+1:ℝ))

theorem empty (t : ℕ → ℝ) (r : ℝ) (h : ∀ k, 0 < k → t k = 0) :
    fromTraces t r = 1 := by
  simp [fromTraces,h]

def raw (p : ℕ) (integral : ℝ) : ℝ :=
  fromTraces (fun k => B.value (p^k)) (1/p) * adjoint B p * (1-(1/(p:ℝ))^2) /
  (std B p * fromTraces (fun k => 2*B.ct p k) (1/Real.sqrt p)) * integral

theorem two :
    quotient 2 (adjoint B 2) (std B 2) = localTwo B.twoData.τ := by
  obtain ⟨a,b⟩ := Inertia.evaluate B.twoData.transfer
  simp only [adjoint,std,ite_true,a,b,quotient,localTwo,localAdjoint,localBaseChange,Nat.cast_ofNat]

theorem odd (hp : p ∈ removed A) : quotient p (adjoint B p) (std B p) = B.b p := by
  have h := four_primes hp
  have p2 : p ≠ 2 := h.1.ne'
  have g := B.odd p h.1 h.2.1
  rw [adjoint,std,ite_eq_right p2,ite_eq_right p2]
  by_cases d : p ∣ q
  · obtain ⟨ε,_,e,r⟩ := (g.bad d).first.1
    rw [ite_eq_left d,ite_eq_left d,e,div_div,← sq,Real.sq_sqrt (by positivity),r]
  obtain ⟨z,_,h,r⟩ := g.good d
  rw [ite_eq_right d,ite_eq_right d,(h 1 (by decide)).1,pow_one,r]

theorem multiplier (hp : p=2 ∨ p ∈ removed A) :
    raw B p (2*part D p) = beta B B.twoData.τ p := by
  have ht : ∀ k, 0 < k → B.ct p k = 0 := by
    rcases hp with rfl|h
    · exact B.wild.vanish
    exact B.oddAbsent p h
  rw [raw,empty _ _ (B.absence p hp),empty _ _ (fun k a => by rw [ht k a,mul_zero]),
    one_mul,mul_one]
  calc
    _ = part D p * quotient p (adjoint B p) (std B p) := by unfold quotient;ring
    _ = _ := by
      rcases hp with rfl|h
      · have n : 2 ∉ removed A := fun g => lt_irrefl _ (four_primes g).1
        rw [two,beta,ite_eq_left rfl,ite_eq_right n,mul_one]
      rw [odd B h,beta,ite_eq_right (four_primes h).1.ne',ite_eq_left h,mul_one]

end Pollock.Torus.Factors
