module

public import Pollock.Canonical.Adeles

/-! Two integral local matrix representatives give the same rotation
    precisely up to scalar. Either the scalar or its inverse is integral. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Orbit.Alignment Orbit.Split Spin Quaternion Matrix Pollock.Lattice
open scoped Quaternion

variable {p : ℕ} [Fact p.Prime]

theorem proportional {r t : Turn p} (e : r.act = t.act) :
    ∃ c : ℚ_[p], c ≠ 0 ∧ r.lifted = c • t.lifted := by
  apply same_rotation
  · rw [Turn.lifted,local_norm,PadicInt.coe_ne_zero];exact r.nz
  · rw [Turn.lifted,local_norm,PadicInt.coe_ne_zero];exact t.nz
  apply Matrix.mulVec_injective
  funext x
  have h := congrArg (fun a : Equiv.Perm (V ℚ_[p]) => arr (a (Spin.point x))) e
  simpa only [Turn.formula,arr_point] using h

theorem coefficients {r t : Turn p} (a : ℤ_[p]) (e : r.lifted = (a:ℚ_[p]) • t.lifted) :
    r.a = a*t.a ∧ r.w = scale a t.w := by
  have v := QuaternionAlgebra.ext_iff.mp e
  exact ⟨Subtype.ext (by rw [PadicInt.coe_mul];exact v.1),extV
    (Subtype.ext (by simp only [scale,PadicInt.coe_mul];exact v.2.1))
    (Subtype.ext (by simp only [scale,PadicInt.coe_mul];exact v.2.2.1))
    (Subtype.ext (by simp only [scale,PadicInt.coe_mul];exact v.2.2.2))⟩

theorem scalar_block (D : Data ℤ_[p]) {A B : M ℤ_[p]} (h : A.det ≠ 0) (k : B.det ≠ 0)
    (a : ℤ_[p]) (e : (D.asTurn A h).lifted = (a:ℚ_[p]) • (D.asTurn B k).lifted) :
    A = a • B := by
  obtain ⟨e₁,e₂⟩ := coefficients a e
  have t := D.read_block A h
  rw [e₁,e₂] at t
  refine t.symm.trans ?_
  conv => rhs;arg 2;rw [← D.read_block B k]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Data.block,scale] <;> ring

theorem factors_of_same (D : Data ℤ_[p]) {A B : M ℤ_[p]} (h : A.det ≠ 0) (k : B.det ≠ 0)
    (e : D.send A h = D.send B k) :
    (∃ a : ℤ_[p], a ≠ 0 ∧ A = a • B) ∨ ∃ a : ℤ_[p], a ≠ 0 ∧ B = a • A := by
  obtain ⟨c,hc,g⟩ := proportional (r := D.asTurn A h) (t := D.asTurn B k) e
  rcases le_total ‖c‖ 1 with u|u
  · exact .inl ⟨⟨c,u⟩,PadicInt.coe_ne_zero.mp hc,scalar_block D h k _ g⟩
  have hu : ‖c⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ u
  exact .inr ⟨⟨c⁻¹,hu⟩,PadicInt.coe_ne_zero.mp (inv_ne_zero hc),
    scalar_block D k h _ (by rw [g]; exact (inv_smul_smul₀ hc _).symm)⟩

end Pollock.Canonical
