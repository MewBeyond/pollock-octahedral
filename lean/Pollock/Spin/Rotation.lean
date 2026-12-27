module

public import Pollock.Spin.Matrix

/-! The rotation of a quaternion of nonzero norm. Its kernel
    consists of scalar quaternions. -/
@[expose] public section
noncomputable section
namespace Pollock.Spin
open Pollock.Lattice Matrix Quaternion
open scoped Quaternion

variable {K : Type*} [Field K]

def Proper (B : A K) : Prop := Bᵀ*B = 1 ∧ B.det = 1

def rot (q : ℍ[K]) : A K := (normSq q)⁻¹ • numerator q

theorem rot_mul (q r : ℍ[K]) : rot (q*r) = rot q * rot r := by
  simp only [rot,map_mul,num_mul,mul_inv,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [mul_comm (normSq q)⁻¹]

theorem rot_star (q : ℍ[K]) : rot (star q) = (rot q)ᵀ := by
  rw [rot,normSq_star,adjugate_action,rot,transpose_smul]

theorem rot_smul {c : K} (h : c ≠ 0) (q : ℍ[K]) : rot (c • q) = rot q := by
  have e : c • q = (c:ℍ[K])*q := by
    apply Quaternion.ext <;> simp
  rw [rot,normSq_smul,e,num_mul,num_scalar,Matrix.smul_mul,one_mul,smul_smul,mul_inv,
    mul_right_comm,inv_mul_cancel₀ (pow_ne_zero _ h),one_mul]
  rfl

theorem rot_scalar {a : K} (h : a ≠ 0) : rot (a:ℍ[K]) = 1 := by
  rw [rot,num_scalar,normSq_coe,inv_smul_smul₀ (pow_ne_zero _ h)]

theorem rot_one : rot (1 : ℍ[K]) = 1 := by simpa using rot_scalar (K := K) one_ne_zero

theorem proper {q : ℍ[K]} (h : normSq q ≠ 0) : Proper (rot q) := by
  constructor
  · rw [← rot_star,← rot_mul,star_mul_self,rot_scalar h]
  rw [rot,Matrix.det_smul,determinant,Fintype.card_fin,← mul_pow,inv_mul_cancel₀ h,one_pow]

variable [CharZero K]

theorem scalar {q : ℍ[K]} (h : normSq q ≠ 0) (e : rot q = 1) : q = (q.re:ℍ[K]) := by
  have w : numerator q = normSq q • (1 : A K) := by
    rw [← e,rot,smul_inv_smul₀ h]
  have a := congrArg (fun X : A K => X 0 0) w
  have b := congrArg (fun X : A K => X 1 1) w
  have c := congrArg (fun X : A K => X 2 2) w
  simp [numerator,normSq_def'] at a b c
  have i : q.imI = 0 := sq_eq_zero_iff.mp (by linear_combination (a-b-c)/4)
  have j : q.imJ = 0 := sq_eq_zero_iff.mp (by linear_combination (b-a-c)/4)
  have k : q.imK = 0 := sq_eq_zero_iff.mp (by linear_combination (c-a-b)/4)
  apply Quaternion.ext <;> simp [i,j,k]

theorem same_rotation {x y : ℍ[K]} (hx : normSq x ≠ 0) (hy : normSq y ≠ 0)
    (e : rot x = rot y) : ∃ c : K, c ≠ 0 ∧ x = c • y := by
  have h : normSq (star y*x) ≠ 0 := by rw [map_mul,normSq_star];exact mul_ne_zero hy hx
  have t := scalar h (by rw [rot_mul,rot_star,e,(proper hy).1])
  have u : normSq y • x = (star y*x).re • y := by
    have w := congrArg (fun a => y*a) t
    rw [← mul_assoc,self_mul_star] at w
    simpa only [Quaternion.coe_mul_eq_smul,Quaternion.mul_coe_eq_smul] using w
  refine ⟨(normSq y)⁻¹ * (star y*x).re,?_,by rw [mul_smul,← u,inv_smul_smul₀ hy]⟩
  apply mul_ne_zero (inv_ne_zero hy)
  intro z
  rw [t,z] at h
  simp at h

end Pollock.Spin
