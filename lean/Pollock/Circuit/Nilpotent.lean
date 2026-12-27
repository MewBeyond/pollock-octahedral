module

public import Pollock.Edges.Columns

/-! A nilpotent pure quaternion specifies a line in the split algebra.
    Orthogonality tests the Borel. Proportionality tests its radical. -/
@[expose] public section
noncomputable section
namespace Pollock.Circuit
open Orbit.Split Edges

variable {F : Type*} [Field F]

def arrow (l : Line F) : M F := !![-x l*y l,(x l)^2;-(y l)^2,x l*y l]

theorem radical (X : M F) (l : Line F) :
    kills X l ∧ lands X l ↔ ∃ c : F, X = c • arrow l := by
  cases l with
  | none =>
    simp [kills,lands,x,y]
    constructor
    · rintro ⟨⟨h,g⟩,w,_⟩
      refine ⟨-X 1 0,?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [arrow,x,y,h,g,← w]
    rintro ⟨c,rfl⟩
    simp [arrow,x,y]
  | some r =>
    simp [kills,lands,x,y]
    constructor
    · rintro ⟨⟨h,g⟩,w,t⟩
      refine ⟨X 0 1,?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [arrow,x,y]
      · linear_combination h
      · linear_combination w+r*h
      · linear_combination t
    rintro ⟨c,rfl⟩
    simp [arrow,x,y]
    repeat' constructor
    all_goals ring

theorem borel (X : M F) (l : Line F) : stable X l ↔ diag (X*arrow l) = 0 := by
  rw [← Columns.keep]
  simp only [lands,diag,Matrix.mul_apply,Fin.sum_univ_two]
  cases l with
  | none => simp [Columns.col,arrow,x,y,eq_comm]
  | some r =>
    simp [Columns.col,arrow,x,y]
    constructor <;> intro h <;> linear_combination h

structure Axis (U : M F) (l : Line F) : Prop where
  nonzero : U ≠ 0
  ker : kills U l
  im : lands U l

namespace Axis
variable {U : M F} {l : Line F} (h : Axis U l)

include h in
theorem coefficient : ∃ a : F, a ≠ 0 ∧ U = a • arrow l := by
  obtain ⟨a,e⟩ := (radical _ _).mp ⟨h.ker,h.im⟩
  exact ⟨a,fun w => h.nonzero (by rw [e,w,zero_smul]),e⟩

include h in
theorem proportional (X : M F) : kills X l ∧ lands X l ↔ ∃ c : F, X = c • U := by
  obtain ⟨a,ha,rfl⟩ := h.coefficient
  rw [radical]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c/a,by rw [smul_smul,div_mul_cancel₀ _ ha]⟩
  rintro ⟨c,rfl⟩
  exact ⟨c*a,(smul_smul c a _ )⟩

include h in
theorem orthogonal (X : M F) : stable X l ↔ diag (X*U) = 0 := by
  obtain ⟨a,ha,rfl⟩ := h.coefficient
  rw [borel,Matrix.mul_smul]
  simp [diag,← mul_add,ha]

end Axis
end Pollock.Circuit
