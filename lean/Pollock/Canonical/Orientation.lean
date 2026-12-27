module

public import Pollock.Canonical.Neighbors

/-! Every unoriented local edge has exactly two orientations.
    Both are attained by quaternion rotations. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Orbit.Split Hurwitz Edges
variable {v : Place} (D : Data ℤ_[v.p]) (l t : Edges.L v)
    {u g : Rot v.p}

theorem conjugates (h : u ∈ integralGroup v.p) (e : u • there D l = there D t) :
    u⁻¹ * (g * u) ∈ localEdge D l ↔ g ∈ localEdge D t := by
  change pairAt _ _ _ ↔ pairAt _ _ _
  have a := (fixes_here _).mpr h
  simp only [pairAt,mul_smul,inv_smul_eq_iff,a,e]

theorem stays (h : g ∈ integralGroup v.p) :
    g ∈ localEdge D l ↔ g • there D l = there D l := by
  have a := (fixes_here _).mpr h
  change pairAt _ _ _ ↔ _
  simp only [pairAt,a,(distinct D l).symm,true_and,false_and,or_false]

def shiftLine := toLine D t * (toLine D l)⁻¹

theorem shift_mem : shiftLine D l t ∈ integralGroup v.p :=
  (integralGroup _).mul_mem (toLine_mem D t) ((integralGroup _).inv_mem (toLine_mem D l))

theorem shift_spec : shiftLine D l t • there D l = there D t := by
  rw [shiftLine,mul_smul,inv_smul_eq_iff.mpr (toLine_spec D l).symm,toLine_spec]

def flipOrigin := D.send _ (j_det (v := v) none)

theorem first_flip : flipOrigin D ∈ localEdge D none := by
  rw [flipOrigin,at_edge]
  have b : ∃ a : ℤ_[v.p], IsUnit a ∧ (Columns.J (v := v) none).det = v.p*a :=
    ⟨1,isUnit_one,by rw [Columns.det,mul_one]⟩
  right
  rw [Columns.return_base _ _ b,Columns.reduction]
  exact ⟨⟨1,1,one_ne_zero,by simp,by simp⟩,by simp [kills,Columns.col,x,y]⟩

def flipEdge := toLine D l * (flipOrigin D * (toLine D l)⁻¹)

theorem flip_mem : flipEdge D l ∈ localEdge D l := by
  rw [← conjugates D none l (toLine_mem D _) (toLine_spec D _),flipEdge,
    mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]
  exact first_flip D

theorem flip_spec : flipEdge D l • here v = there D l := by
  rw [flipEdge,mul_smul,mul_smul,(fixes_here _).mpr ((integralGroup _).inv_mem (toLine_mem D l))]
  exact toLine_spec D l

def side (b : Fin 2) : Vertex v := if b = 0 then here v else there D l

def orient (b : Fin 2) : Rot v.p := if b = 0 then 1 else flipEdge D l

theorem orient_mem (b : Fin 2) : orient D l b ∈ localEdge D l := by
  unfold orient
  split
  · exact (localEdge _ _).one_mem
  exact flip_mem D l

theorem orient_spec (b : Fin 2) : orient D l b • here v = side D l b := by
  fin_cases b <;> simp [orient,side,flip_spec]

theorem sides (h : u ∈ localEdge D l) : ∃! b, u • here v = side D l b := by
  have inj : Function.Injective (side D l) := by
    intro a b w
    fin_cases a <;> fin_cases b <;> simp [side,distinct D l,(distinct D l).symm] at w ⊢
  have e : ∃ b, u • here v = side D l b := by
    rcases (show pairAt _ _ u from h) with h|h
    · exact ⟨0,h.1⟩
    exact ⟨1,h.1⟩
  obtain ⟨b,w⟩ := e
  exact ⟨b,w,fun c t => inj (t.symm.trans w)⟩

end Pollock.Canonical
