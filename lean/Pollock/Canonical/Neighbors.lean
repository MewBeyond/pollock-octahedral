module

public import Pollock.Canonical.Catalogue

/-! The residue projective line enumerates the neighbors of the ordinary
    vertex without repetitions. Its action by the vertex stabilizer is transitive. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Orbit.Split Hurwitz Edges

theorem landing {F : Type*} [Field F] (B : M F) (h : B.det = 0) : ∃ l, lands B l := by
  obtain ⟨l,t⟩ := (singular B.adjugate).mpr (by
    rw [Matrix.det_adjugate,Fintype.card_fin,h];simp)
  simp [kills,Matrix.adjugate_fin_two] at t
  exact ⟨l,by unfold lands; constructor <;> [linear_combination -t.2;linear_combination t.1]⟩

variable {v : Place} (D : Data ℤ_[v.p])

theorem there_injective : Function.Injective (there D) := by
  intro l t h
  change D.send _ (j_det l) • here v = _ at h
  rw [at_target,Columns.factor _ (j_red l),Columns.reduction] at h
  have b := h.2
  cases l <;> cases t <;> simp [lands,Columns.col,x,y] at b ⊢
  exact b

theorem distinct (l : Edges.L v) : there D l ≠ here v := by
  intro h
  rw [there,fixes_here,at_one,Columns.at_base (j_red l),Columns.det] at h
  exact (h.map PadicInt.toZMod).ne_zero (by simp)

theorem neighbors (l : Edges.L v) (u) (hu : u ∈ integralGroup v.p) :
    ∃! t, u • there D l = there D t := by
  obtain ⟨B,b,rfl⟩ := integral_as_matrix D u hu
  have e : (B*Columns.J l).det ≠ 0 := by
    rw [Matrix.det_mul];exact mul_ne_zero b.ne_zero (j_det l)
  have hd : ∃ a : ℤ_[v.p], IsUnit a ∧ (B*Columns.J l).det = v.p*a :=
    ⟨_,b,by rw [Matrix.det_mul,Columns.det,mul_comm]⟩
  obtain ⟨t,ht⟩ := landing (Columns.red v (B*Columns.J l)) (by
    rw [Columns.red,← RingHom.map_det,Matrix.det_mul,Columns.det,map_mul,map_natCast,
      ZMod.natCast_self,mul_zero])
  have h : D.send _ b.ne_zero • there D l = there D t := by
    rw [there,← mul_smul,← Data.times _ b.ne_zero (j_det l) e,at_target,
      Columns.factor _ (simple_red hd)]
    exact ⟨hd,ht⟩
  exact ⟨t,h,fun s hs => there_injective D (hs.symm.trans h)⟩

def rotate : Edges.L v → M ℤ_[v.p]
  | none => 1
  | some r => !![0,1;-1,↑(r.cast:ℤ)]

theorem rotate_unit (l : Edges.L v) : IsUnit (rotate l).det := by
  cases l <;> simp [rotate,Matrix.det_fin_two]

def toLine (l : Edges.L v) := D.send _ (rotate_unit l).ne_zero

theorem toLine_mem (l : Edges.L v) : toLine D l ∈ integralGroup v.p :=
  sent_unit D (rotate_unit l)

theorem toLine_spec (l : Edges.L v) : toLine D l • there D none = there D l := by
  have e : rotate l * Columns.J (v := v) none = Columns.J l := by
    ext i j
    cases l <;> fin_cases i <;> fin_cases j <;>
      simp [rotate,Columns.J,Matrix.mul_apply,Fin.sum_univ_two]
  have k : (rotate l * Columns.J (v := v) none).det ≠ 0 := by rw [e];exact j_det l
  rw [toLine,there,← mul_smul,← Data.times D _ _ k]
  simp only [e,there]

end Pollock.Canonical
