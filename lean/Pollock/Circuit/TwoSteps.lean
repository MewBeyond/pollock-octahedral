module

public import Pollock.Orbit.Operator

/-! Products of two lists of degree-p representatives. Central
    matrices contribute p additional copies, irrespective of the
    sizes of the stabilizers in the quotient. -/
@[expose] public section
noncomputable section
namespace Pollock.Circuit
open Orbit Orbit.Split Orbit.Powers Finset

variable {p : ℕ} [Fact p.Prime]

theorem first (F : M ℤ_[p] → ℂ) :
    ∑ i : Index p, F (i.matrix ℤ_[p]) =
    F (upper p 0 1 0) + ∑ b ∈ range p, F (upper p 1 0 b) := by
  have h := expand 1 F
  rw [pow_one] at h
  rw [h]
  simp [full,layer,sum_range_succ',add_comm]

theorem second (F : M ℤ_[p] → ℂ) :
    ∑ i : Index (p^2), F (i.matrix ℤ_[p]) =
    F (upper p 0 2 0) + (∑ b ∈ range p, F (upper p 1 1 b)) +
      ∑ b ∈ range (p*p), F (upper p 2 0 b) := by
  rw [expand,full,sum_range_succ' (n := 2),sum_range_succ' (n := 1)]
  simp [layer,sq,add_assoc,add_left_comm,add_comm]

theorem twoSteps (F : M ℤ_[p] → ℂ)
    (center : ∀ b : ℕ, F (upper p 1 1 (p*b)) = F 1) :
    (∑ i : Index p, ∑ j : Index p, F (i.matrix ℤ_[p] * j.matrix ℤ_[p])) =
      ∑ i : Index (p^2), F (i.matrix ℤ_[p]) + p * F 1 := by
  rw [first (fun X => ∑ j : Index p, F (X * j.matrix ℤ_[p])),second]
  have a (r d b : ℕ) :
      (∑ j : Index p, F (upper p r d b * j.matrix ℤ_[p])) =
        F (upper p r (d+1) (p*b)) +
        ∑ c ∈ range p, F (upper p (r+1) d (b+p^r*c)) := by
    rw [first (fun X => F (upper p r d b * X)),descend]
    simp_rw [extend]
  simp_rw [a]
  simp only [mul_zero,pow_zero,one_mul,zero_add,pow_one,center,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul]
  have t : (∑ b ∈ range p, ∑ c ∈ range p, F (upper p 2 0 (b+p*c))) =
      ∑ b ∈ range (p*p), F (upper p 2 0 b) := by
    rw [sum_comm]
    exact rectangles p p (fun b => F (upper p 2 0 b))
  rw [t]
  ring

theorem central_basis (b : ℕ) : upper p 1 1 (p*b) = (p:ℤ_[p]) • upper p 0 0 b := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upper]

end Pollock.Circuit
