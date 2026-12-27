module

public import Pollock.Spin.Reflection

/-! Align a unit vector with a specified axis in at most two
    reflections, preserving any previously matched perpendiculars. -/
@[expose] public section
noncomputable section
namespace Pollock.Spin
open Pollock.Lattice Matrix Quaternion
open scoped Quaternion

variable {K : Type*} [Field K]

theorem separation {x y : E K} (hx : quad x = 1) (hy : quad y = 1) :
    quad (x-y) = 2 * ((x-y) ⬝ᵥ x) := by
  unfold quad at *
  rw [dotProduct_sub,sub_dotProduct,sub_dotProduct,dotProduct_comm x y,hx,hy]
  ring

theorem send {x y : E K} (hx : quad x = 1) (hy : quad y = 1)
    (h : quad (x-y) ≠ 0) : reflect (x-y) *ᵥ x = y := by
  rw [formula h,← separation hx hy,div_self h,one_smul,sub_sub_cancel]

theorem flip {x : E K} (h : quad x ≠ 0) : reflect x *ᵥ (-x) = x := by
  rw [formula h,dotProduct_neg,← quad,mul_neg,neg_div,mul_div_cancel_right₀ _ h]
  funext i
  simp only [Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable [CharZero K]

theorem align {x y u : E K} (hx : quad x = 1) (hy : quad y = 1) (hu : quad u = 1)
    (p : u ⬝ᵥ y = 0) :
    ∃ a b : E K, quad a ≠ 0 ∧ quad b ≠ 0 ∧ (reflect a * reflect b) *ᵥ x = y ∧
      ∀ z, x ⬝ᵥ z = 0 → y ⬝ᵥ z = 0 → u ⬝ᵥ z = 0 → (reflect a * reflect b) *ᵥ z = z := by
  have hu' : quad u ≠ 0 := hu.trans_ne one_ne_zero
  have hy' : quad y ≠ 0 := hy.trans_ne one_ne_zero
  by_cases h : quad (x-y) ≠ 0
  · refine ⟨u,x-y,hu',h,?_,?_⟩
    · rw [← mulVec_mulVec,send hx hy h,fix hu' p]
    intro z a b c
    rw [← mulVec_mulVec,fix h (by rw [sub_dotProduct,a,b,sub_zero]),fix hu' c]
  have neg : quad (-y) = 1 := by simpa [quad] using hy
  have hn : quad (x- -y) ≠ 0 := by
    push Not at h
    rw [separation hx hy,sub_dotProduct] at h
    rw [separation hx neg,sub_dotProduct,neg_dotProduct]
    change x ⬝ᵥ x = 1 at hx
    intro e
    have b : (4:K) = 0 := by linear_combination h+e-4*hx
    exact (by norm_num : (4:K) ≠ 0) b
  refine ⟨y,x- -y,hy',hn,?_,?_⟩
  · rw [← mulVec_mulVec,send hx neg hn,flip hy']
  intro z a b _
  rw [← mulVec_mulVec,fix hn (by rw [sub_dotProduct,neg_dotProduct,a,b,neg_zero,sub_zero]),
    fix hy' b]

end Pollock.Spin
