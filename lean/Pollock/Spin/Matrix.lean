module

public import Pollock.Rotation
public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Hamilton conjugation on pure vectors. The numerator identities
    hold before any inversion, even over a split algebra. -/
@[expose] public section
noncomputable section
namespace Pollock.Spin
open Pollock.Lattice Matrix Quaternion
open scoped Quaternion

abbrev A (K : Type*) := Matrix (Fin 3) (Fin 3) K
abbrev E (K : Type*) := Fin 3 → K

def point {R : Type*} (v : E R) : V R := ⟨v 0,v 1,v 2⟩
def arr {R : Type*} (w : V R) : E R := ![w.x,w.y,w.z]

theorem arr_point {R : Type*} (v : E R) : arr (point v) = v := by
  funext i
  fin_cases i <;> rfl

theorem point_arr {R : Type*} (w : V R) : point (arr w) = w := rfl

variable {R : Type*} [CommRing R]

def pack (a : R) (w : V R) : ℍ[R] := ⟨a,w.x,w.y,w.z⟩

def pureVec (x : E R) := pack 0 (point x)

def quad (v : E R) : R := v ⬝ᵥ v

theorem length (v : V R) : quad (arr v) = sqn v := by
  simp [quad,dotProduct,Fin.sum_univ_three,arr,sqn,sq]

theorem pack_norm (a : R) (w : V R) : normSq (pack a w) = nrd a w := by
  simp only [normSq_def',pack,nrd,sqn]
  ring

theorem pure_norm (v : E R) : normSq (pureVec v) = quad v := by
  rw [pureVec,pack_norm,nrd,zero_pow (by decide : 2 ≠ 0),zero_add,← length,arr_point]

def numerator (q : ℍ[R]) : A R :=
  let a := q.re
  let b := q.imI
  let c := q.imJ
  let d := q.imK
  !![a^2+b^2-c^2-d^2, 2*(b*c-a*d), 2*(b*d+a*c);
     2*(b*c+a*d), a^2-b^2+c^2-d^2, 2*(c*d-a*b);
     2*(b*d-a*c), 2*(c*d+a*b), a^2-b^2-c^2+d^2]

theorem on_pure (q : ℍ[R]) (v : E R) :
    pureVec (numerator q *ᵥ v) = q * pureVec v * star q := by
  apply Quaternion.ext <;>
    simp [pureVec,pack,point,numerator,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

theorem with_axis (a : R) (w v : V R) :
    numerator (pack a w) *ᵥ arr v = arr (turn a w v) := by
  funext i
  fin_cases i <;> simp [pack,arr,numerator,mulVec,dotProduct,Fin.sum_univ_three,
    turn,sqn,dot] <;> ring

theorem adjugate_action (q : ℍ[R]) : numerator (star q) = (numerator q)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [numerator] <;> ring

theorem num_scalar (a : R) : numerator (a : ℍ[R]) = a^2 • (1 : A R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [numerator]

theorem pure_inj : Function.Injective (pureVec (R := R)) := by
  intro x y e
  funext i
  fin_cases i
  · exact congrArg QuaternionAlgebra.imI e
  · exact congrArg QuaternionAlgebra.imJ e
  · exact congrArg QuaternionAlgebra.imK e

theorem num_mul (q r : ℍ[R]) : numerator (q*r) = numerator q * numerator r := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply pure_inj
  rw [on_pure,← mulVec_mulVec,on_pure,on_pure,star_mul]
  simp only [mul_assoc]

set_option maxHeartbeats 700000 in
theorem determinant (q : ℍ[R]) : (numerator q).det = normSq q ^ 3 := by
  simp [Matrix.det_fin_three,numerator,normSq_def']
  ring

end Pollock.Spin
