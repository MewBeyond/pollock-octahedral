module

public import Pollock.Orbit.Powers

/-! The eigenvalue calculation uses only the nearest neighbors on the
    tree, scalar invariance and invariance by integral changes of basis. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit.Powers
open Finset Matrix Split

variable {p : ℕ} [Fact p.Prime]

def upper (p : ℕ) [Fact p.Prime] (a d b : ℕ) : M ℤ_[p] :=
  !![(p:ℤ_[p])^a,b;0,(p:ℤ_[p])^d]

theorem expand (e : ℕ) (F : M ℤ_[p] → ℂ) :
    ∑ i : Index (p^e), F (i.matrix ℤ_[p]) =
      full p (fun a d b => F (upper p a d b)) e := by
  rw [Fintype.sum_sigma]
  let f (d : ℕ) := ∑ b ∈ range d, F !![(d:ℤ_[p]),b;0,↑(p^e/d:ℕ)]
  have conv (d : ↥(p^e).divisors) :
      ∑ b : Fin d.val, F (Index.matrix ℤ_[p] (s := p^e) ⟨d,b⟩) = f d.val :=
    Fin.sum_univ_eq_sum_range (fun b => F !![(d.val:ℤ_[p]),b;0,↑(p^e/d.val:ℕ)]) _
  simp_rw [conv]
  rw [sum_coe_sort,Nat.divisors_prime_pow (Fact.out : p.Prime),sum_map]
  apply sum_congr rfl
  intro a ha
  have h : a ≤ e := Nat.le_of_lt_succ (mem_range.mp ha)
  have pp : 0 < p := (Fact.out : p.Prime).pos
  have q : p^e/p^a = p^(e-a) := by
    apply Nat.div_eq_of_eq_mul_left (by positivity : 0 < p^a)
    rw [← pow_add]
    congr 1
    omega
  simp only [f,Function.Embedding.coeFn_mk,q,Nat.cast_pow,layer,upper]

structure LocalEigen (p : ℕ) [Fact p.Prime] (z : ℂ) (F : M ℤ_[p] → ℂ) : Prop where
  central : ∀ A, F ((p:ℤ_[p]) • A) = F A
  right : ∀ A B, IsUnit (Matrix.det B) → F (A*B) = F A
  first : ∀ A, ∑ i : Index p, F (A*i.matrix ℤ_[p]) = z * F A

theorem extend (a d b c : ℕ) :
    upper p a d b * upper p 1 0 c = upper p (a+1) d (b+p^a*c) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [upper,Matrix.mul_apply,Fin.sum_univ_two,pow_succ,add_comm]

theorem descend (a d b : ℕ) :
    upper p a d b * upper p 0 1 0 = upper p a (d+1) (p*b) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [upper,Matrix.mul_apply,Fin.sum_univ_two,pow_succ,mul_comm]

namespace LocalEigen
variable {z : ℂ} {F : M ℤ_[p] → ℂ} (H : LocalEigen p z F)
include H

theorem toRules : Rules p z (fun a d b => F (upper p a d b)) := by
  constructor
  · intro a d b
    rw [← H.central (upper p a d b)]
    apply congrArg F
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [upper,pow_succ',Matrix.smul_apply]
  · intro a d b c
    let B : M ℤ_[p] := !![1,c;0,1]
    rw [← H.right (upper p a d b) B (by simp [B,Matrix.det_fin_two])]
    apply congrArg F
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [upper,B,Matrix.mul_apply,Fin.sum_univ_two,add_comm]
  · intro a d b
    have t := expand 1 (fun X => F (upper p a d b * X))
    rw [pow_one] at t
    rw [← H.first,t]
    simp [full,layer,sum_range_succ',extend,descend,add_comm]

theorem all (e : ℕ) :
    ∑ i : Index (p^e), F (i.matrix ℤ_[p]) = poly p z e * F 1 := by
  have one : upper p 0 0 0 = 1 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [upper]
  rw [expand,H.toRules.evaluate,one]

end LocalEigen
end Pollock.Orbit.Powers
