module

public import Pollock.Canonical.Scalars
public import Pollock.Circuit.Homothety

/-! The ordinary vertex test, invariant under either direction of
    homothety of integral matrices. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Orbit.Alignment Orbit.Split Edges Circuit Matrix
variable {v : Hurwitz.Place} (D : Data ℤ_[v.p])
    {X Y : M ℤ_[v.p]} (h : X.det ≠ 0) (k : Y.det ≠ 0)

theorem send_scalar (a : ℤ_[v.p]) (ha : a ≠ 0) (e : X = a • Y) :
    D.send X h = D.send Y k := by
  have t : (a • (1:M ℤ_[v.p])).det ≠ 0 := by
    rw [det_smul,det_one,mul_one];exact pow_ne_zero _ ha
  have n : ((a • (1:M ℤ_[v.p])) * Y).det ≠ 0 := by
    rw [det_mul];exact mul_ne_zero t k
  have g := D.times t k n
  rw [Data.central,one_mul] at g
  have u : X = (a • (1:M ℤ_[v.p])) * Y := by rw [Matrix.smul_mul,one_mul,e]
  simpa only [u] using g

theorem sent_unit {B : M ℤ_[v.p]} (b : IsUnit B.det) :
    D.send _ b.ne_zero ∈ integralGroup v.p :=
  ⟨D.asTurn _ b.ne_zero,rfl,by unfold Data.asTurn;rwa [D.norm]⟩

theorem integral_as_matrix (u) (hu : u ∈ integralGroup v.p) :
    ∃ B : M ℤ_[v.p], ∃ b : IsUnit B.det, D.send _ b.ne_zero = u := by
  obtain ⟨r,rfl,f⟩ := hu
  have e : IsUnit (D.block r.a r.w).det := by rwa [D.determinant]
  exact ⟨_,e,congrArg Turn.act (D.write_block r e.ne_zero)⟩

theorem related_at (e : Columns.related (v := v) X Y) :
    (D.send Y k)⁻¹ * D.send X h ∈ integralGroup v.p := by
  obtain ⟨a,B,ha,b,t⟩ := e
  have p : (Y*B).det ≠ 0 := by rw [det_mul];exact mul_ne_zero k b.ne_zero
  rw [send_scalar D h p a ha t,Data.times _ k b.ne_zero,inv_mul_cancel_left]
  exact sent_unit D b

theorem hom_iff :
    (D.send Y k)⁻¹ * D.send X h ∈ integralGroup v.p ↔ hom (v := v) X Y := by
  constructor
  · intro t
    obtain ⟨B,b,e⟩ := integral_as_matrix D _ t
    have l : (Y*B).det ≠ 0 := by rw [det_mul];exact mul_ne_zero k b.ne_zero
    have m : D.send X h = D.send (Y*B) l := by
      rw [Data.times _ k b.ne_zero,e,mul_inv_cancel_left]
    rcases factors_of_same D h l m with ⟨a,ha,g⟩|⟨a,ha,g⟩
    · exact Or.inr ⟨a,B,ha,b,g⟩
    refine Or.inl ⟨a,B⁻¹,ha,B.isUnit_nonsing_inv_det b,?_⟩
    rw [← Matrix.smul_mul,← g,mul_assoc,B.mul_nonsing_inv b,mul_one]
  rintro (t|t)
  · simpa using (integralGroup v.p).inv_mem (related_at D k h t)
  exact related_at D h k t

theorem with_primitive (hy : Columns.red v Y ≠ 0) :
    (D.send Y k)⁻¹ * D.send X h ∈ integralGroup v.p ↔ Columns.related X Y := by
  rw [hom_iff]
  exact ⟨fun t => primitive_basis hy (Or.symm t),Or.inr⟩

theorem at_one : D.send X h ∈ integralGroup v.p ↔ Columns.related (v := v) X 1 := by
  have e := with_primitive (v := v) D h (Y := 1) (by simp) (by simp [Columns.red])
  rwa [Data.neutral,inv_one,one_mul] at e

end Pollock.Canonical
