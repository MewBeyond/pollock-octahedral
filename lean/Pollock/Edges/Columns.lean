module

public import Pollock.Edges.Local

/-! A representative for a neighbor and two column lattice tests.
    Its first column is the line, its second vanishes on reduction. -/
@[expose] public section
noncomputable section
namespace Pollock.Edges.Columns
open Hurwitz Orbit.Split Matrix

variable {v : Place}

def J (l : L v) : M ℤ_[v.p] :=
  match l with
  | .none => !![0,-(v.p:ℤ_[v.p]);1,0]
  | .some r => !![1,0;↑(r.cast:ℤ),(v.p:ℤ_[v.p])]

def col {F : Type*} [Field F] (l : Line F) : M F := !![x l,0;y l,0]

abbrev red (v : Place) := (PadicInt.toZMod : ℤ_[v.p] →+* ZMod v.p).mapMatrix
  (m := Fin 2)

theorem det (l : L v) : (J l).det = (v.p:ℤ_[v.p]) := by
  cases l <;> simp [J,det_fin_two]

theorem reduction (l : L v) : red v (J l) = col l := by
  ext i j
  cases l <;> fin_cases i <;> fin_cases j <;> simp [red,J,col,x,y]

theorem zero (X : M ℤ_[v.p]) : red v X = 0 ↔ ∃ B : M ℤ_[v.p], X = (v.p:ℤ_[v.p]) • B := by
  constructor
  · intro h
    have d (i j : Fin 2) : (v.p:ℤ_[v.p]) ∣ (X-0) i j := by
      rw [sub_zero,← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod,RingHom.mem_ker]
      exact congrArg (fun B => B i j) h
    simpa using divide_matrix 0 X d
  rintro ⟨B,rfl⟩
  ext i j
  simp [red]

theorem divisible (l : L v) (X : M ℤ_[v.p]) :
    (∃ B, X = J l * B) ↔ red v ((J l).adjugate * X) = 0 := by
  rw [zero]
  constructor
  · rintro ⟨B,rfl⟩
    exact ⟨B,by rw [← mul_assoc,Matrix.adjugate_mul,det,Matrix.smul_mul,one_mul]⟩
  rintro ⟨B,hB⟩
  refine ⟨B,?_⟩
  have e := congrArg (fun Y => J l * Y) hB
  simp only [← mul_assoc,Matrix.mul_adjugate,det,Matrix.smul_mul,one_mul,Matrix.mul_smul] at e
  apply Matrix.ext
  intro i j
  exact mul_left_cancel₀ (show (v.p:ℤ_[v.p]) ≠ 0 from Nat.cast_ne_zero.mpr v.prime.ne_zero)
    (congrArg (fun Z => Z i j) e)

section Residue
variable {F : Type*} [Field F] (l : Line F) (X : M F)

theorem ker : X * col l = 0 ↔ kills X l := by
  rw [← Matrix.ext_iff]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  simp [Fin.forall_fin_two,col,kills]

theorem into : (col l).adjugate * X = 0 ↔ lands X l := by
  rw [← Matrix.ext_iff]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  simp [Fin.forall_fin_two,col,lands,
    Matrix.adjugate_fin_two]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨by linear_combination a,by linear_combination b⟩
  · rintro ⟨a,b⟩
    exact ⟨by linear_combination a,by linear_combination b⟩

theorem keep : lands (X * col l) l ↔ stable X l := by
  cases l with
  | none =>
    simp only [lands,Matrix.mul_apply,Fin.sum_univ_two]
    simp [col,x,y,stable,eigen,kills,shift]
    simp [eq_comm]
    exact fun _ => ⟨X 1 1,(sub_self _).symm⟩
  | some r =>
    simp only [lands,Matrix.mul_apply,Fin.sum_univ_two]
    simp [col,x,y,stable,eigen,kills,shift]
    constructor
    · intro h
      refine ⟨X 0 0+X 0 1*r,by ring,?_⟩
      linear_combination h
    rintro ⟨z,a,b⟩
    linear_combination b-r*a

end Residue

theorem columns (l : L v) (X : M ℤ_[v.p]) :
    (∃ B, X = J l * B) ↔ lands (red v X) l := by
  rw [divisible,map_mul]
  have e : red v (J l).adjugate = (red v (J l)).adjugate := RingHom.map_adjugate _ _
  rw [e,reduction,into]

theorem invariant (l : L v) (X : M ℤ_[v.p]) :
    (∃ B, X * J l = J l * B) ↔ stable (red v X) l := by
  rw [columns,map_mul,reduction,keep]

theorem killed (l : L v) (X : M ℤ_[v.p]) :
    (∃ B : M ℤ_[v.p], X * J l = (v.p:ℤ_[v.p]) • B) ↔ kills (red v X) l := by
  rw [← zero,map_mul,reduction,ker]

end Pollock.Edges.Columns
