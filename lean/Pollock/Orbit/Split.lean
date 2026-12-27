module

public import Pollock.Torus.Residues
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Integral splitting of the Hamilton order at each odd prime.
    A solution of a²+b² = -1 and an inverse of 2 suffice. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit.Split
open Pollock.Lattice Matrix

abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R

structure Data (R : Type*) [CommRing R] where
  a : R
  b : R
  t : R
  relation : a^2 + b^2 = -1
  half : 2*t = 1

theorem exists_at {p : ℕ} [Fact p.Prime] (hp : p%2 = 1) : Nonempty (Data ℤ_[p]) := by
  obtain ⟨a,b,h⟩ := binary_unit hp 1 (-1) (by simp) isUnit_neg_one
  have e : IsUnit (2:ℤ_[p]) := unit_of_residue (by rw [map_ofNat];exact odd_unit hp)
  obtain ⟨t,ht⟩ := (e.dvd : (2:ℤ_[p]) ∣ 1)
  exact ⟨a,b,t,by simpa using h,ht.symm⟩

variable {R : Type*} [CommRing R]

namespace Data
variable (D : Data R)

def block (s : R) (v : V R) : M R :=
  !![s+D.a*v.y+D.b*v.z, v.x+D.b*v.y-D.a*v.z;
    -v.x+D.b*v.y-D.a*v.z, s-D.a*v.y-D.b*v.z]

theorem determinant (s : R) (v : V R) : (D.block s v).det = nrd s v := by
  simp [block,det_fin_two,nrd,sqn]
  linear_combination -(v.y^2+v.z^2)*D.relation

theorem prod (s t : R) (v w : V R) :
    D.block s v * D.block t w =
    D.block (s*t-dot v w) ⟨s*w.x+t*v.x+v.y*w.z-v.z*w.y,
      s*w.y+t*v.y+v.z*w.x-v.x*w.z, s*w.z+t*v.z+v.x*w.y-v.y*w.x⟩ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block,Matrix.mul_apply,Fin.sum_univ_two,dot]
  · linear_combination (v.y*w.y+v.z*w.z)*D.relation
  · linear_combination (v.z*w.y-v.y*w.z)*D.relation
  · linear_combination (v.y*w.z-v.z*w.y)*D.relation
  · linear_combination (v.y*w.y+v.z*w.z)*D.relation

def scalar (M : M R) := D.t*(M 0 0 + M 1 1)

def vector (M : M R) : V R :=
  let e := D.t*(M 0 0 - M 1 1)
  let f := D.t*(M 0 1 + M 1 0)
  ⟨D.t*(M 0 1 - M 1 0),-D.a*e-D.b*f,-D.b*e+D.a*f⟩

theorem entry_left (M : M R) :
    D.a*(D.vector M).y + D.b*(D.vector M).z = D.t*(M 0 0 - M 1 1) := by
  simp only [vector]
  linear_combination -(D.t*(M 0 0 - M 1 1))*D.relation

theorem entry_right (M : M R) :
    D.b*(D.vector M).y - D.a*(D.vector M).z = D.t*(M 0 1 + M 1 0) := by
  simp only [vector]
  linear_combination -(D.t*(M 0 1 + M 1 0))*D.relation

theorem recover (M : M R) : D.block (D.scalar M) (D.vector M) = M := by
  have a := D.entry_left M
  have b := D.entry_right M
  have x : (D.vector M).x = D.t*(M 0 1 - M 1 0) := rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block,scalar,x]
  · linear_combination a + (M 0 0)*D.half
  · linear_combination b + (M 0 1)*D.half
  · linear_combination b + (M 1 0)*D.half
  · linear_combination -a + (M 1 1)*D.half

theorem norm (M : M R) : nrd (D.scalar M) (D.vector M) = M.det := by
  rw [← D.determinant,D.recover]

theorem scale_scalar (s : R) (v : V R) : D.scalar (D.block s v) = s := by
  simp [scalar,block]
  linear_combination s*D.half

theorem scale_vector (s : R) (v : V R) : D.vector (D.block s v) = v := by
  apply extV <;> simp [vector,block]
  · linear_combination v.x*D.half
  · linear_combination (-2*D.t*v.y)*D.relation + v.y*D.half
  · linear_combination (-2*D.t*v.z)*D.relation + v.z*D.half

theorem conjugate (a : R) (w v : V R) :
    D.block a w * D.block 0 v * D.block a (scale (-1) w) = D.block 0 (turn a w v) := by
  rw [prod,prod]
  congr 1
  · simp only [dot,scale];ring
  apply extV <;> simp only [dot,scale,turn,sqn] <;> ring

end Data
end Pollock.Orbit.Split
