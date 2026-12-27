module

public import Pollock.Orbit.Compositions

/-! Identify integral nonsingular two by two matrices with local motions.
    Scalar matrices act trivially. At a good prime unit determinants give stabilizers. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Pollock.Lattice Alignment Matrix
open scoped Quaternion

namespace Split.Data
variable {p m : ℕ} [Fact p.Prime] (D : Data ℤ_[p]) {A B : M ℤ_[p]}

def asTurn (A : M ℤ_[p]) (h : A.det ≠ 0) : Turn p :=
  ⟨D.scalar A,D.vector A,by rwa [D.norm]⟩

def send (A : M ℤ_[p]) (h : A.det ≠ 0) := (D.asTurn A h).act

theorem write_block (r : Turn p) (h : (D.block r.a r.w).det ≠ 0) :
    D.asTurn (D.block r.a r.w) h = r := by
  unfold asTurn
  simp only [D.scale_scalar,D.scale_vector]

theorem from_block {r : Turn p} (h : A.det ≠ 0) (f : D.block r.a r.w = A) :
    D.asTurn A h = r := by
  subst A
  exact D.write_block _ _

theorem read_block (A : M ℤ_[p]) (h : A.det ≠ 0) :
    D.block (D.asTurn A h).a (D.asTurn A h).w = A := D.recover A

theorem times (ha : A.det ≠ 0) (hb : B.det ≠ 0) (e : (A*B).det ≠ 0) :
    D.send (A*B) e = D.send A ha * D.send B hb := by
  let r := (D.asTurn A ha).compose (D.asTurn B hb)
  have f : D.block r.a r.w = A * B := by
    have g := D.prod (D.asTurn A ha).a (D.asTurn B hb).a
      (D.asTurn A ha).w (D.asTurn B hb).w
    rw [D.read_block,D.read_block] at g
    exact g.symm
  have g : D.asTurn (A*B) e = r := D.from_block _ f
  rw [send,g]
  exact Turn.act_compose _ _

theorem central {a : ℤ_[p]} (h : (a • (1:M ℤ_[p])).det ≠ 0) :
    D.send (a • (1:M ℤ_[p])) h = 1 := by
  have b : a ≠ 0 := by intro e;apply h;simp [e]
  let r : Turn p := ⟨a,⟨0,0,0⟩,by simp [nrd,sqn,b]⟩
  have f : D.block r.a r.w = a • (1:M ℤ_[p]) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [r,block]
  have g : D.asTurn (a • (1:M ℤ_[p])) h = r := D.from_block _ f
  rw [send,g]
  apply Equiv.ext
  intro x
  apply (Function.LeftInverse.injective (Spin.point_arr (R := ℚ_[p])))
  have e : r.lifted = ((a:ℚ_[p]):ℍ[ℚ_[p]]) := by
    apply Quaternion.ext <;> simp [r,Turn.lifted,Spin.fromLocal,Spin.pack,raiseV]
  rw [Turn.formula,e,Spin.rot_scalar (PadicInt.coe_ne_zero.mpr b),one_mulVec]
  rfl

theorem neutral (h : (1:M ℤ_[p]).det ≠ 0) : D.send 1 h = 1 := by
  simpa only [one_smul] using D.central (a := 1) (by rwa [one_smul])

theorem inside (C : Catalogue m) (ho : p%2 = 1) (hm : ¬p ∣ m)
    (h : IsUnit A.det) : D.send A h.ne_zero ∈ C.U p :=
  C.odd_in _ ho (D.asTurn A h.ne_zero) (Or.inl
    ⟨by rwa [asTurn,D.norm],fun e => (hm e).elim⟩)

theorem all_units (C : Catalogue m) (ho : p%2 = 1) (hm : ¬p ∣ m)
    (u) (hu : u ∈ C.U p) : ∃ A : M ℤ_[p], ∃ h : IsUnit A.det, D.send A h.ne_zero = u := by
  obtain ⟨r,rfl,g|g⟩ := C.odd p ho u hu
  · have h : IsUnit (D.block r.a r.w).det := by rw [D.determinant];exact g.1
    exact ⟨_,h,congrArg Turn.act (D.write_block r h.ne_zero)⟩
  exact (hm g.1).elim

end Split.Data

end Pollock.Orbit
