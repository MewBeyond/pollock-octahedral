module

public import Pollock.LocalNorm
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Detecting torsion prime to p by triangular reduction. In dimension
    three the geometric sum has unit determinant if the reduction
    is upper unitriangular and the exponent is prime to p. -/
@[expose] public section
noncomputable section
namespace Pollock.Stabilizer

open Matrix

abbrev M (R : Type) := Matrix (Fin 3) (Fin 3) R

structure Upper {R : Type} [CommRing R] (A : M R) (x y z : R) : Prop where
  t₀ : A 1 0 = 0
  t₁ : A 2 0 = 0
  t₂ : A 2 1 = 0
  d₀ : A 0 0 = x
  d₁ : A 1 1 = y
  d₂ : A 2 2 = z

variable {R : Type} [CommRing R]

namespace Upper

theorem one : Upper (1 : M R) 1 1 1 := by
  constructor <;> simp

theorem mul {x y z r s t : R} {A B : M R} (h : Upper A x y z) (g : Upper B r s t) :
    Upper (A*B) (x*r) (y*s) (z*t) := by
  constructor <;> simp only [Matrix.mul_apply,Fin.sum_univ_three,h.t₀,h.t₁,h.t₂,
    g.t₀,g.t₁,g.t₂,h.d₀,h.d₁,h.d₂,g.d₀,g.d₁,g.d₂,
    zero_mul,mul_zero,add_zero,zero_add]

theorem pow {A : M R} {x y z : R} (h : Upper A x y z) (k : ℕ) :
    Upper (A^k) (x^k) (y^k) (z^k) := by
  induction k with
  | zero => simpa using (one (R := R))
  | succ k ih => simpa only [pow_succ] using mul ih h

theorem sum {A : M R} (h : Upper A 1 1 1) (k : ℕ) :
    Upper (∑ i ∈ Finset.range k, A ^ i) (k:R) k k := by
  have unit (i : ℕ) : Upper (A^i) 1 1 1 := by simpa using h.pow i
  constructor
  · simp only [Matrix.sum_apply,fun i => (unit i).t₀,Finset.sum_const_zero]
  · simp only [Matrix.sum_apply,fun i => (unit i).t₁,Finset.sum_const_zero]
  · simp only [Matrix.sum_apply,fun i => (unit i).t₂,Finset.sum_const_zero]
  · simp [Matrix.sum_apply,fun i => (unit i).d₀]
  · simp [Matrix.sum_apply,fun i => (unit i).d₁]
  · simp [Matrix.sum_apply,fun i => (unit i).d₂]

theorem det {A : M R} {x y z : R} (h : Upper A x y z) : A.det = x*y*z := by
  simp [Matrix.det_fin_three,h.t₀,h.t₁,h.t₂,h.d₀,h.d₁,h.d₂]

end Upper

variable {p : ℕ} [Fact p.Prime]

def red (p : ℕ) [Fact p.Prime] : M ℤ_[p] →+* M (ZMod p) :=
  PadicInt.toZMod.mapMatrix

theorem torsion {A : M ℤ_[p]} {k : ℕ} (hk : ¬p ∣ k)
    (order : A^k = 1) (u : Upper (red p A) 1 1 1) : A = 1 := by
  let B := ∑ i ∈ Finset.range k, A ^ i
  have e : red p B = ∑ i ∈ Finset.range k, red p A ^ i := by simp [B]
  have inv : IsUnit B := by
    apply (Matrix.isUnit_iff_isUnit_det B).mpr
    apply Lattice.unit_of_residue
    rw [RingHom.map_det]
    change (red p B).det ≠ 0
    rw [e,(u.sum k).det]
    have ne := mt (ZMod.natCast_eq_zero_iff k p).mp hk
    exact mul_ne_zero (mul_ne_zero ne ne) ne
  have h : B*(A-1) = B*0 := by rw [geom_sum_mul,order,sub_self,mul_zero]
  exact sub_eq_zero.mp (inv.mul_left_cancel h)

structure Faithful (G : Type) [Group G] (p : ℕ) [Fact p.Prime] where
  ρ : G →* M ℤ_[p]
  injective : Function.Injective ρ

namespace Faithful
variable {G : Type} [Group G]

def image (a : Faithful G p) : G →* M (ZMod p) := (red p).toMonoidHom.comp a.ρ

theorem detect (a : Faithful G p) {g : G} {k : ℕ} (hk : ¬p ∣ k)
    (order : g^k = 1) (u : Upper (a.image g) 1 1 1) : g = 1 := by
  apply a.injective
  rw [map_one]
  exact torsion hk (by rw [← map_pow,order,map_one]) u

end Faithful
end Pollock.Stabilizer
