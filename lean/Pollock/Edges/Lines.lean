module

public import Pollock.Hurwitz.Action

/-! Lines in a two-dimensional space. A nonscalar endomorphism has
    exactly one eigenline per distinct root, even for a double root. -/
@[expose] public section
noncomputable section
namespace Pollock.Edges

open Orbit.Split
abbrev Line (F : Type*) := Option F
variable {F : Type*} [Field F]

def x : Line F → F
  | .some _ => 1
  | .none => 0

def y : Line F → F
  | .some a => a
  | .none => 1

def kills (B : M F) (l : Line F) : Prop :=
  B 0 0*x l+B 0 1*y l = 0 ∧ B 1 0*x l+B 1 1*y l = 0

def lands (B : M F) (l : Line F) : Prop :=
  x l*B 1 0 = y l*B 0 0 ∧ x l*B 1 1 = y l*B 0 1

def diag (B : M F) := B 0 0+B 1 1

def central (B : M F) := B 0 1 = 0 ∧ B 1 0 = 0 ∧ B 0 0 = B 1 1

theorem nilpotent (B : M F) (l : Line F) (h : kills B l) : lands B l ↔ diag B = 0 := by
  cases l <;> simp [kills,x,y,lands,diag] at h ⊢
  · simp [h,eq_comm]
  rename_i a
  constructor
  · intro t
    linear_combination h.1 + t.2
  · intro t
    exact ⟨by linear_combination h.2 - a*t,by linear_combination t - h.1⟩

theorem zero_map (B : M F) (a b : Line F) (hne : a ≠ b) (h : kills B a) (g : kills B b) :
    B = 0 := by
  have independent (r s : F) (h : r*x a+s*y a = 0) (e : r*x b+s*y b = 0) :
      r = 0 ∧ s = 0 := by
    cases a <;> cases b <;> simp [x,y] at hne h e
    · simp [h] at e
      exact ⟨e,h⟩
    · simp [e] at h
      exact ⟨h,e⟩
    · have w : s = 0 := by
        by_contra hs
        apply hne
        apply mul_left_cancel₀ hs
        linear_combination h-e
      simp [w] at h
      exact ⟨h,w⟩
  obtain ⟨h₀,h₁⟩ := independent (B 0 0) (B 0 1) h.1 g.1
  obtain ⟨h₂,h₃⟩ := independent (B 1 0) (B 1 1) h.2 g.2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₀,h₁,h₂,h₃]

theorem singular (B : M F) : (∃ l, kills B l) ↔ B.det = 0 := by
  rw [Matrix.det_fin_two]
  constructor
  · rintro ⟨l,h⟩
    cases l <;> simp [kills,x,y] at h
    · simp [h]
    · linear_combination B 1 1*h.1 - B 0 1*h.2
  intro h
  by_cases t : B 0 1 = 0
  · by_cases d : B 1 1 = 0
    · exact ⟨none,by simp [kills,x,y,t,d]⟩
    have ha : B 0 0 = 0 := (mul_eq_zero.mp (by simpa [t] using h : B 0 0 * B 1 1 = 0)).resolve_right d
    exact ⟨some (-B 1 0/B 1 1),by simp [kills,x,y,ha,t];field_simp;ring⟩
  refine ⟨some (-B 0 0/B 0 1),?_⟩
  simp [kills,x,y]
  constructor
  · field_simp; ring
  · field_simp; linear_combination -h

def shift (B : M F) (z : F) : M F := B - z • (1 : M F)
def eigen (B : M F) (l : Line F) (z : F) := kills (shift B z) l
def stable (B : M F) (l : Line F) := ∃ z, eigen B l z
def poly (B : M F) (z : F) := z*z-diag B*z+B.det

theorem eval_eigen (B : M F) (z : F) : (∃ l, eigen B l z) ↔ poly B z = 0 := by
  unfold eigen
  rw [singular]
  simp [shift,poly,diag,Matrix.det_fin_two]
  ring_nf

theorem unique_root (B : M F) (l : Line F) {z w : F}
    (h : eigen B l z) (e : eigen B l w) : z = w := by
  cases l <;> simp [eigen,kills,shift,x,y] at h e
  · linear_combination e.2 - h.2
  · linear_combination e.1 - h.1

theorem unique_line {B : M F} (hn : ¬central B) (z : F) {l m : Line F}
    (hl : eigen B l z) (hm : eigen B m z) : l = m := by
  by_contra h
  have e := sub_eq_zero.mp (zero_map (shift B z) _ _ h hl hm)
  simp [central,e] at hn

abbrev Stable (B : M F) := {l // stable B l}
abbrev Roots (B : M F) := {z // poly B z = 0}

def eigenlines (B : M F) (hn : ¬central B) : Stable B ≃ Roots B where
  toFun l := ⟨l.property.choose,(eval_eigen B _).mp ⟨l.val,l.property.choose_spec⟩⟩
  invFun z := ⟨((eval_eigen B _).mpr z.property).choose,
    z.val,((eval_eigen B _).mpr z.property).choose_spec⟩
  left_inv l := Subtype.ext (unique_line hn l.property.choose
    ((eval_eigen B _).mpr ((eval_eigen B _).mp ⟨l.val,l.property.choose_spec⟩)).choose_spec
    l.property.choose_spec)
  right_inv z := Subtype.ext (unique_root B _ (Classical.choose_spec _)
    ((eval_eigen B _).mpr z.property).choose_spec)

theorem eigen_zero (B : M F) (l : Line F) : eigen B l 0 ↔ kills B l := by
  simp [eigen,shift]

theorem scalar (B : M F) (h : central B) (l : Line F) : stable B l := by
  exact ⟨B 1 1,by simp [eigen,kills,shift,h.1,h.2.1,h.2.2]⟩

end Pollock.Edges
