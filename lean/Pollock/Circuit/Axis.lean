module

public import Pollock.Circuit.Nilpotent
public import Pollock.Edges.Tuple

/-! Coordinates of a doubled vector at a marked edge, independent
    of the chosen splitting. -/
@[expose] public section
noncomputable section
namespace Pollock.Circuit
open Hurwitz Edges Orbit.Split Pollock.Lattice

def vector (q : Element) : V ℤ := ⟨(vec q).1,(vec q).2.1,(vec q).2.2⟩

def modV {R : Type*} [CommRing R] (w : V ℤ) : V R := ⟨w.x,w.y,w.z⟩

section Doubled
variable {F : Type*} [Field F] (D : Data F)

theorem block_trace (a : F) (w : V F) : diag (D.block a w) = 2*a := by
  simp [diag,Data.block]
  ring

theorem smul_block (c a : F) (w : V F) :
    c • D.block a w = D.block (c*a) (scale c w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Data.block,scale] <;> ring

theorem twice_image (q : Element) :
    (2:F) • image D q = D.block (tr q) (modV (vector q)) := by
  rw [image,block,smul_block]
  congr 1
  · simp [eval,tr]
    linear_combination (q.d:F)*D.half
  apply extV <;> simp [scale,modV,vector,vec,eval] <;> linear_combination (q.d:F)*D.half

theorem diag_mul (X : M F) (c : F) : diag (c • X) = c*diag X := by
  simp [diag,mul_add]

theorem pairing (q : Element) (w : V F) :
    diag (image D q * D.block 0 w) = -dot (modV (vector q)) w := by
  apply mul_left_cancel₀ (left_ne_zero_of_mul (D.half.trans_ne one_ne_zero))
  rw [← diag_mul,← Matrix.smul_mul,twice_image,D.prod,block_trace,mul_zero,zero_sub]

theorem radical_iff (q : Element) (w : V F) :
    (∃ c : F, image D q = c • D.block 0 w) ↔
      (tr q:F) = 0 ∧ ∃ a, modV (vector q) = scale a w := by
  constructor
  · rintro ⟨c,h⟩
    have e := twice_image D q
    rw [h,smul_smul,smul_block,mul_zero] at e
    have a := congrArg D.scalar e
    have b := congrArg D.vector e
    rw [D.scale_scalar,D.scale_scalar] at a
    rw [D.scale_vector,D.scale_vector] at b
    exact ⟨a.symm,2*c,b.symm⟩
  rintro ⟨h,c,e⟩
  refine ⟨D.t*c,?_⟩
  rw [← one_smul F (image D q),← D.half,mul_comm (2:F) D.t,
    ← smul_smul,twice_image,h,e,← smul_smul,smul_block D c,mul_zero]

end Doubled

variable (D : Base) (q : Element) (v : Place)
def baseAxis (D : Base) (v : Place) :=
  (reduce PadicInt.toZMod (D v)).block 0 (lineVector v.p)

def aligned (D : Base) (v : Place) (l : Edges.L v) := Axis (baseAxis D v) l

theorem stable_iff {l : Edges.L v} (h : aligned D v l) :
    stable (bar D q v) l ↔ dot (modV (vector q)) (lineVector v.p) = 0 := by
  rw [Axis.orthogonal h,bar,baseAxis,pairing,neg_eq_zero]

theorem swap_iff {l : Edges.L v} (h : aligned D v l) :
    kills (bar D q v) l ∧ lands (bar D q v) l ↔
    (v.p:ℤ) ∣ tr q ∧ inLine v.p (modV (vector q)) := by
  rw [Axis.proportional h,bar,baseAxis,radical_iff,ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl

end Pollock.Circuit
