module

public import Pollock.Spin.Align

/-! A constructive decomposition of every proper ternary
    isometry, valid also at all finite places. -/
@[expose] public section
noncomputable section
namespace Pollock.Spin
open Pollock.Lattice Matrix Quaternion
open scoped Quaternion

variable {K : Type*} [Field K] {B : A K}

def e (i : Fin 3) : E K := Pi.single i 1

theorem unit (i : Fin 3) : quad (e i : E K) = 1 := by simp [quad,e]

theorem diff {i j : Fin 3} (h : i ≠ j) : (e i : E K) ⬝ᵥ e j = 0 := by
  rw [e,e,single_one_dotProduct,Pi.single_eq_of_ne h]

theorem Proper.preserves (h : Proper B) (x y : E K) :
    (B *ᵥ x) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ y := by
  rw [← vecMul_transpose,← dotProduct_mulVec,mulVec_mulVec,h.1,one_mulVec]

theorem Proper.basis (h : Proper B) (i : Fin 3) : quad (B *ᵥ e i) = 1 :=
  (h.preserves _ _).trans (unit i)

theorem first_two (h : Proper B) (u : B *ᵥ e 0 = e 0) (v : B *ᵥ e 1 = e 1) : B = 1 := by
  have x := h.preserves (e 0) (e 2)
  have y := h.preserves (e 1) (e 2)
  rw [u,diff (by decide : (0:Fin 3) ≠ 2),e,e,single_one_dotProduct,mulVec_single_one,
    col_apply] at x
  rw [v,diff (by decide : (1:Fin 3) ≠ 2),e,e,single_one_dotProduct,mulVec_single_one,
    col_apply] at y
  rw [e,mulVec_single_one] at u v
  have a (i : Fin 3) : B i 0 = (e 0:E K) i := congrFun u i
  have b (i : Fin 3) : B i 1 = (e 1:E K) i := congrFun v i
  have c := h.2
  simp [det_fin_three,a,b,x,y,e] at c
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a,b,c,x,y,e]

theorem undo {a b : E K} (ha : quad a ≠ 0) (hb : quad b ≠ 0) :
    reflect b * reflect a * (reflect a * reflect b * B) = B := by
  rw [mul_assoc, mul_assoc (reflect a),← mul_assoc (reflect a),cancel ha,one_mul,
    ← mul_assoc,cancel hb,one_mul]

variable [CharZero K]

theorem decomposition (h : Proper B) : ∃ w, Word B w := by
  obtain ⟨a,b,ha,hb,hab,_⟩ := align (h.basis 0) (unit 0) (unit 1) (diff (by decide))
  let C := reflect a * reflect b * B
  have hc : Proper C := (paired ha hb).mul h
  have h₀ : C *ᵥ e 0 = e 0 := by unfold C;rw [← mulVec_mulVec];exact hab
  have h₁ : (C *ᵥ e 1) ⬝ᵥ e 0 = 0 := by
    rw [← h₀,hc.preserves,diff (by decide : (1:Fin 3) ≠ 0)]
  obtain ⟨u,v,hu,hv,huv,s⟩ := align (hc.basis 1) (unit 1) (unit 2) (diff (by decide))
  have hz : reflect u * reflect v * C = 1 := by
    apply first_two ((paired hu hv).mul hc)
    · rw [← mulVec_mulVec,h₀]
      exact s _ h₁ (diff (by decide)) (diff (by decide))
    rwa [← mulVec_mulVec]
  have back : reflect v * reflect u = C := by
    simpa only [hz,mul_one] using undo (B := C) hu hv
  have t : reflect b * reflect a * (reflect v * reflect u) = B := by
    rw [back]
    exact undo ha hb
  exact ⟨_,t ▸ Word.join (.pair hb ha) (.pair hv hu)⟩

end Pollock.Spin
