module

public import Pollock.Circuit.Axis
public import Pollock.Canonical.Homothety

/-! A nonzero null vector determines the common image and kernel line
    of a traceless singular matrix. Conjugation fixes the line exactly
    when the transformed vector is proportional to the given one. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit.Split Hurwitz Edges Circuit Pollock.Lattice
variable {F : Type*} [Field F] {S : M F} {l : Line F}

theorem arrow_product (X : M F) (l : Line F) :
    arrow l * X * arrow l = Edges.diag (X*arrow l) • arrow l := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [arrow,Edges.diag,Matrix.mul_apply,Matrix.vecMul,dotProduct,
    Fin.sum_univ_two] <;> ring

theorem sandwiched (h : Axis S l) (X : M F) :
    S*X*S = Edges.diag (X*S) • S := by
  obtain ⟨a,_,rfl⟩ := h.coefficient
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,arrow_product,
    Matrix.mul_smul,diag_mul,smul_smul,smul_smul,smul_smul]
  congr 1
  ring

theorem killed (X : M F) (l : Line F) : arrow l * X = 0 ↔ lands X l := by
  rw [← Matrix.ext_iff]
  cases l
  · simp [Fin.forall_fin_two,arrow,Matrix.mul_apply,Fin.sum_univ_two,x,y,lands,eq_comm]
  simp [Fin.forall_fin_two,arrow,Matrix.mul_apply,Fin.sum_univ_two,x,y,lands]
  constructor
  · rintro ⟨⟨a,b⟩,_⟩
    exact ⟨by linear_combination a,by linear_combination b⟩
  rintro ⟨a,b⟩
  rename_i r
  exact ⟨⟨by linear_combination a,by linear_combination b⟩,
    ⟨by linear_combination r*a,by linear_combination r*b⟩⟩

theorem killed_self (X : M F) (l : Line F) (g : Edges.diag X = 0) (t : lands X l) :
    kills X l := by
  cases l <;> simp [lands,kills,Edges.diag,x,y] at t g ⊢
  · exact ⟨t.2.symm,by linear_combination g+t.1⟩
  rename_i r
  exact ⟨by linear_combination g-t.2,by linear_combination t.1+r*g⟩

theorem radical_zero (h : Axis S l) (X : M F) (g : Edges.diag X = 0) :
    S*X = 0 ↔ ∃ c : F, X = c • S := by
  rw [← h.proportional]
  obtain ⟨a,ha,rfl⟩ := h.coefficient
  rw [Matrix.smul_mul,smul_eq_zero,or_iff_right ha,killed]
  exact ⟨fun t => ⟨killed_self X l g t,t⟩,And.right⟩

theorem preserves_iff (h : Axis S l) (X Y : M F) (k : F) (hk : k ≠ 0)
    (w : Y*X = k • 1) (t : Edges.diag (X*S*Y) = 0) :
    stable X l ↔ ∃ c : F, X*S*Y = c • S := by
  rw [← radical_zero h _ t,h.orthogonal,← Matrix.mul_assoc,← Matrix.mul_assoc,
    sandwiched h]
  constructor
  · intro e;rw [e,zero_smul,Matrix.zero_mul]
  intro e
  have f := congrArg (fun Z => Z*X) e
  rw [Matrix.mul_assoc,w,Matrix.mul_smul,Matrix.mul_one,Matrix.zero_mul,
    smul_eq_zero,or_iff_right hk,smul_eq_zero,or_iff_left h.nonzero] at f
  exact f

end Pollock.Canonical
