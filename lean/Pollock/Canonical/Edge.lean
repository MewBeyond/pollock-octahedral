module

public import Pollock.Canonical.Primitive
public import Pollock.Canonical.Axis

/-! The two endpoints of an odd edge as cosets. The full setwise
    stabilizer includes interchanges of the endpoints. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Orbit.Split Hurwitz Edges Circuit Pollock.Lattice

abbrev Rot (p : ℕ) [Fact p.Prime] := Equiv.Perm (V ℚ_[p])
abbrev Vertex (v : Place) := Rot v.p ⧸ integralGroup v.p
def here (v : Place) : Vertex v := QuotientGroup.mk (1:Rot v.p)

variable {v : Place} (D : Data ℤ_[v.p]) (l : Edges.L v)

theorem fixes_here (u : Rot v.p) : u • here v = here v ↔ u ∈ integralGroup v.p := by
  change QuotientGroup.mk (s := integralGroup v.p) (u*1) = QuotientGroup.mk 1 ↔ _
  rw [eq_comm,QuotientGroup.eq,inv_one,one_mul,mul_one]

theorem j_det : (Columns.J l).det ≠ 0 := by rw [Columns.det];exact Nat.cast_ne_zero.mpr v.prime.ne_zero

theorem j_red : Columns.red v (Columns.J l) ≠ 0 := by
  rw [Columns.reduction]
  cases l <;> simp [Columns.col,x,y,← Matrix.ext_iff,Fin.forall_fin_two]

def there : Vertex v := D.send _ (j_det l) • here v

def pairAt (a b : Vertex v) (u : Rot v.p) : Prop :=
  (u • a = a ∧ u • b = b) ∨ (u • a = b ∧ u • b = a)

def pairGroup (a b : Vertex v) : Subgroup (Rot v.p) where
  carrier := {u | pairAt a b u}
  one_mem' := Or.inl ⟨one_smul ..,one_smul ..⟩
  mul_mem' := by
    rintro u w (h|h) (k|k) <;> simp [pairAt,mul_smul,h.1,h.2,k.1,k.2]
  inv_mem' := by
    rintro u (h|h)
    · exact Or.inl ⟨inv_smul_eq_iff.mpr h.1.symm,inv_smul_eq_iff.mpr h.2.symm⟩
    exact Or.inr ⟨inv_smul_eq_iff.mpr h.2.symm,inv_smul_eq_iff.mpr h.1.symm⟩

def localEdge : Subgroup (Rot v.p) := pairGroup (here v) (there D l)

theorem coset_iff {X Y : M ℤ_[v.p]} (h : X.det ≠ 0) (k : Y.det ≠ 0) :
    D.send X h • here v = D.send Y k • here v ↔ hom (v := v) X Y := by
  rw [← inv_smul_eq_iff,← mul_smul,fixes_here,hom_iff]

theorem at_target {X : M ℤ_[v.p]} (h : X.det ≠ 0) :
    D.send X h • here v = there D l ↔ Columns.related X (Columns.J l) := by
  rw [there,← inv_smul_eq_iff,← mul_smul,fixes_here,with_primitive _ _ _ (j_red l)]

theorem at_edge {X : M ℤ_[v.p]} (h : X.det ≠ 0) :
    D.send X h ∈ localEdge D l ↔ Columns.pair X l := by
  have k : (X*Columns.J l).det ≠ 0 := by rw [Matrix.det_mul];exact mul_ne_zero h (j_det l)
  have e : D.send X h • there D l = D.send _ k • here v := by
    rw [there,← mul_smul,Data.times D h (j_det l)]
  change pairAt _ _ _ ↔ _
  rw [pairAt,e,at_target D l,at_target D l,fixes_here,at_one,fixes_here,at_one]
  rfl

end Pollock.Canonical
