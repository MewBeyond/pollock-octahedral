module

public import Pollock.Spin.Frame

/-! Use the actual norms of reflection vectors for the diagonal
    form. The constant of the similarity occurs twice per pair. -/
@[expose] public section
noncomputable section
namespace Pollock.Spin
open Pollock.Lattice Matrix Quaternion
open scoped Quaternion

variable {K : Type*} [Field K] {B C : A K} {a b : K}

/-- Matrices are recorded in the Hamilton coordinates. The normals and
    the reflections in this definition are for the original ternary form. -/
inductive DiagWord : A K → K → Prop
  | empty : DiagWord 1 1
  | pair {u v : E K} {M : A K} : value u ≠ 0 → value v ≠ 0 →
      (∀ w, M *ᵥ embed w = embed (mirror u (mirror v w))) →
      DiagWord M (value u * value v)
  | join {B C : A K} {x y : K} : DiagWord B x → DiagWord C y → DiagWord (B*C) (x*y)

def DiagNorm (M : A K) (x : K) :=
  ∃ w : K, DiagWord M w ∧ ∃ c : K, c ≠ 0 ∧ x = c^2*w

theorem DiagNorm.change (h : DiagNorm B a) {c : K} (hc : c ≠ 0) :
    DiagNorm B (c^2*a) := by
  obtain ⟨w,e,d,hd,rfl⟩ := h
  exact ⟨w,e,c*d,mul_ne_zero hc hd,by ring⟩

theorem DiagNorm.mul (h : DiagNorm B a) (g : DiagNorm C b) : DiagNorm (B*C) (a*b) := by
  obtain ⟨x,e,c,hc,rfl⟩ := h
  obtain ⟨y,f,d,hd,rfl⟩ := g
  exact ⟨x*y,e.join f,c*d,mul_ne_zero hc hd,by ring⟩

variable [CharZero K]

theorem Word.diagonal (h : Word B a) : DiagNorm B a := by
  induction h with
  | empty => exact ⟨1,.empty,1,one_ne_zero,by simp⟩
  | join _ _ f g => exact f.mul g
  | @pair u v hu hv =>
    obtain ⟨x,rfl⟩ : ∃ x, embed x = u := ⟨_,rebuild u⟩
    obtain ⟨y,rfl⟩ : ∃ y, embed y = v := ⟨_,rebuild v⟩
    rw [scaled] at hu hv
    have hx := right_ne_zero_of_mul hu
    have hy := right_ne_zero_of_mul hv
    refine ⟨_,.pair hx hy ?_,7410,by norm_num,?_⟩
    · intro z
      rw [← mulVec_mulVec,conjugates hy,conjugates hx]
    rw [scaled,scaled]
    ring

theorem DiagWord.norm (h : DiagWord B a) : SpinNorm B a := by
  induction h with
  | empty => exact norm_one
  | join _ _ f g => exact f.mul g
  | @pair u v M hu hv e =>
    have eq : M = reflect (embed u) * reflect (embed v) := by
      apply Matrix.ext_of_mulVec_single
      intro i
      change M *ᵥ Spin.e i = (reflect (embed u) * reflect (embed v)) *ᵥ Spin.e i
      generalize (Spin.e i : E K) = z
      obtain ⟨x,rfl⟩ : ∃ x, embed x = z := ⟨_,rebuild z⟩
      rw [e,← mulVec_mulVec,conjugates hv,conjugates hu]
    have ne : (7410:K) ≠ 0 := by norm_num
    rw [eq]
    exact ⟨_,.pair (by rw [scaled];exact mul_ne_zero ne hu) (by rw [scaled];exact mul_ne_zero ne hv),
      (7410:K)⁻¹,inv_ne_zero ne,by rw [scaled,scaled];field_simp⟩

theorem diagonal_iff : DiagNorm B a ↔ SpinNorm B a := by
  constructor <;> rintro ⟨w,h,c,hc,rfl⟩
  · exact h.norm.change hc
  exact h.diagonal.change hc

end Pollock.Spin
