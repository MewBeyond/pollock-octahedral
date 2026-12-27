module

public import Pollock.Spin.Rotation

/-! Plane reflections in coordinates and the norm attached to an
    arbitrary product of pairs of such reflections. -/
@[expose] public section
noncomputable section
namespace Pollock.Spin
open Pollock.Lattice Matrix Quaternion
open scoped Quaternion

variable {K : Type*} [Field K]

def reflect (u : E K) : A K := -rot (pureVec u)

theorem formula {u : E K} (h : quad u ≠ 0) (v : E K) :
    reflect u *ᵥ v = v - (2*(u ⬝ᵥ v)/quad u) • u := by
  rw [reflect,Matrix.neg_mulVec,rot,pure_norm,Matrix.smul_mulVec]
  funext i
  simp only [Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  fin_cases i <;> simp [quad,dotProduct,mulVec,Fin.sum_univ_three,numerator,pureVec,pack,point] <;> ring

theorem fix {u v : E K} (h : quad u ≠ 0) (e : u ⬝ᵥ v = 0) : reflect u *ᵥ v = v := by
  rw [formula h,e,mul_zero,zero_div,zero_smul,sub_zero]

theorem rev (u : E K) : (reflect u)ᵀ = reflect u := by
  have t : star (pureVec u) = -pureVec u := by
    apply Quaternion.ext <;> simp [pureVec,pack]
  rw [reflect,transpose_neg,← rot_star,t]
  exact congrArg Neg.neg (by simpa using rot_smul (by norm_num : (-1:K) ≠ 0) (pureVec u))

theorem cancel {u : E K} (h : quad u ≠ 0) : reflect u * reflect u = 1 := by
  conv => lhs; lhs; rw [← rev u]
  rw [reflect,transpose_neg,neg_mul_neg]
  exact (proper (by rwa [pure_norm])).1

theorem det_reflect {u : E K} (h : quad u ≠ 0) : (reflect u).det = -1 := by
  rw [reflect,det_neg,(proper (by rwa [pure_norm])).2,Fintype.card_fin]
  norm_num

theorem paired {u v : E K} (hu : quad u ≠ 0) (hv : quad v ≠ 0) :
    Proper (reflect u * reflect v) := by
  rw [reflect,reflect,neg_mul_neg,← rot_mul]
  exact proper (by rw [map_mul,pure_norm,pure_norm];exact mul_ne_zero hu hv)

theorem Proper.mul {B C : A K} (h : Proper B) (g : Proper C) : Proper (B*C) := by
  constructor
  · rw [transpose_mul,mul_assoc,← mul_assoc Bᵀ,h.1,one_mul,g.1]
  rw [det_mul,h.2,g.2,one_mul]

/-- An even reflection word, with the product of values of its normals. -/
inductive Word : A K → K → Prop
  | empty : Word 1 1
  | pair {u v : E K} : quad u ≠ 0 → quad v ≠ 0 →
      Word (reflect u * reflect v) (quad u * quad v)
  | join {B C : A K} {x y : K} : Word B x → Word C y → Word (B*C) (x*y)

theorem Word.lift {B : A K} {c : K} (h : Word B c) :
    c ≠ 0 ∧ ∃ q : ℍ[K], normSq q = c ∧ rot q = B := by
  induction h with
  | empty => exact ⟨one_ne_zero,1,map_one _,rot_one⟩
  | @pair u v hu hv =>
    exact ⟨mul_ne_zero hu hv,pureVec u * pureVec v,by rw [map_mul,pure_norm,pure_norm],
      by rw [rot_mul,reflect,reflect,neg_mul_neg]⟩
  | join _ _ g f =>
    obtain ⟨hx,q,a,b⟩ := g
    obtain ⟨hy,r,c,d⟩ := f
    exact ⟨mul_ne_zero hx hy,q*r,by rw [map_mul,a,c],by rw [rot_mul,b,d]⟩

end Pollock.Spin
