module

public import Pollock.Spin.Maps

/-! The Hamilton embedding of the specified ternary quadratic form.
    Keep the scalar of the similarity, including at primes dividing it. -/
@[expose] public section
noncomputable section
namespace Pollock.Spin
open Pollock.Lattice Matrix Quaternion
open scoped Quaternion

variable {R : Type*} [CommRing R]

def value (x : E R) := 15*x 0^2+19*x 1^2+26*x 2^2

def embed (x : E R) : E R := arr (incl (x 0) (x 1) (x 2))

def pairing (x y : E R) := 15*x 0*y 0+19*x 1*y 1+26*x 2*y 2

theorem scaled (x : E R) : quad (embed x) = 7410*value x := by
  rw [embed,length,incl_norm]
  rfl

theorem polar (x y : E R) : embed x ⬝ᵥ embed y = 7410*pairing x y := by
  simp [embed,arr,incl,axes,dotProduct,Fin.sum_univ_three,pairing]
  ring

theorem scale_embed (a : R) (v : E R) : embed (a • v) = a • embed v := by
  funext i
  fin_cases i <;> simp [embed,arr,incl,axes] <;> ring

theorem sub_embed (v w : E R) : embed (v-w) = embed v - embed w := by
  funext i
  fin_cases i <;> simp [embed,arr,incl,axes] <;> ring

variable {K : Type*} [Field K] [CharZero K]

def extract (w : E K) : E K :=
  (7410:K)⁻¹ • ![di (point w),dj (point w),dk (point w)]

theorem recover (x : E K) : extract (embed x) = x := by
  obtain ⟨a,b,c⟩ := Lattice.inverse (x 0) (x 1) (x 2)
  rw [extract,embed,point_arr,a,b,c]
  funext i
  fin_cases i <;> simp

theorem inject : Function.Injective (embed (R := K)) :=
  Function.LeftInverse.injective recover

theorem rebuild (w : E K) : embed (extract w) = w := by
  rw [extract,scale_embed]
  have h : embed ![di (point w),dj (point w),dk (point w)] = (7410:K) • w := by
    change arr (incl (di (point w)) (dj (point w)) (dk (point w))) = _
    rw [dual]
    funext i
    fin_cases i <;> rfl
  rw [h,inv_smul_smul₀ (by norm_num : (7410:K) ≠ 0)]

def mirror (u v : E K) := v - (2*pairing u v/value u) • u

theorem conjugates {u : E K} (h : value u ≠ 0) (v : E K) :
    reflect (embed u) *ᵥ embed v = embed (mirror u v) := by
  rw [formula (by rw [scaled];exact mul_ne_zero (by norm_num) h),polar,scaled,
    mirror,sub_embed,scale_embed]
  congr 2
  field_simp

end Pollock.Spin
