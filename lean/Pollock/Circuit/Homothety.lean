module

public import Pollock.Edges.Endpoints
public import Pollock.Orbit.Unique

/-! At an exceptional vertex the integral representative may have
    content p. This is the extra central term of norm kp². -/
@[expose] public section
noncomputable section
namespace Pollock.Circuit
open Hurwitz Edges Orbit.Split Matrix

variable {v : Place} {X Y : M ℤ_[v.p]}

def sameBasis (X Y : M ℤ_[v.p]) := ∃ B : M ℤ_[v.p], IsUnit B.det ∧ X*B = Y
def hom (X Y : M ℤ_[v.p]) := Columns.related (v := v) Y X ∨ Columns.related X Y

theorem basis_symm (h : sameBasis (v := v) X Y) : sameBasis (v := v) Y X := by
  obtain ⟨B,d,rfl⟩ := h
  exact ⟨B⁻¹,B.isUnit_nonsing_inv_det d,by rw [mul_assoc,B.mul_nonsing_inv d,mul_one]⟩

theorem basis_related (h : sameBasis (v := v) X Y) : Columns.related (v := v) Y X := by
  obtain ⟨B,d,rfl⟩ := h
  exact ⟨1,B,one_ne_zero,d,by rw [one_smul]⟩

theorem scaled {z : ℤ_[v.p]} {B : M ℤ_[v.p]} (hu : IsUnit z) (hd : IsUnit B.det)
    (e : Y = z • (X*B)) : sameBasis (v := v) X Y :=
  ⟨z • B,by rw [det_smul];exact (hu.pow _).mul hd,by rw [Matrix.mul_smul,e]⟩

theorem unscale {a u w : ℤ_[v.p]} (ha : a ≠ 0) (hw : IsUnit w)
    (hx : X.det = a*u) (hy : Y.det = a*w) (h : Columns.related (v := v) Y X) :
    sameBasis (v := v) X Y := by
  obtain ⟨z,B,_,d,e⟩ := h
  have f := congrArg Matrix.det e
  rw [hy,det_smul,det_mul,hx,Fintype.card_fin] at f
  have g : w = z*z*(u*B.det) := by
    apply mul_left_cancel₀ ha
    linear_combination f
  rw [g] at hw
  exact scaled (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hw)) d e

theorem hom_basis {a u w : ℤ_[v.p]} (ha : a ≠ 0) (hu : IsUnit u) (hw : IsUnit w)
    (hx : X.det = a*u) (hy : Y.det = a*w) :
    hom (v := v) X Y ↔ sameBasis (v := v) X Y := by
  refine ⟨?_,fun h => .inl (basis_related h)⟩
  rintro (e|e)
  · exact unscale ha hw hx hy e
  exact basis_symm (unscale ha hu hy hx e)

theorem primitive_basis (hX : Columns.red v X ≠ 0) (h : hom (v := v) X Y) :
    Columns.related (v := v) Y X := by
  rcases h with e|e
  · exact e
  obtain ⟨B,hd,hb⟩ := (Columns.regular hX).mp e
  exact basis_related (basis_symm ⟨B,hd,hb.symm⟩)

theorem primitive_options (hX : Columns.red v X ≠ 0) (hY : Y.det = (v.p:ℤ_[v.p])^2)
    (h : hom (v := v) X Y) :
    sameBasis (v := v) X Y ∨ sameBasis (v := v) ((v.p:ℤ_[v.p]) • X) Y := by
  obtain ⟨z,B,_,hd,he⟩ := primitive_basis hX h
  by_cases hz : IsUnit z
  · exact Or.inl (scaled hz hd he)
  have d : (v.p:ℤ_[v.p]) ∣ z := by
    rw [← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod,RingHom.mem_ker]
    by_contra e
    exact hz (Lattice.unit_of_residue e)
  obtain ⟨a,rfl⟩ := d
  have f := congrArg Matrix.det he
  rw [hY,det_smul,det_mul,Fintype.card_fin,mul_pow,mul_assoc] at f
  have hp : (v.p:ℤ_[v.p]) ≠ 0 := Nat.cast_ne_zero.mpr v.prime.ne_zero
  have t : a*a*(X.det*B.det) = 1 := by
    rw [← sq]
    exact mul_left_cancel₀ (pow_ne_zero 2 hp) (by rw [mul_one];exact f.symm)
  have u := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (show IsUnit (a*a*(X.det*B.det)) by rw [t];exact isUnit_one))
  refine Or.inr (scaled u hd ?_)
  rw [Matrix.smul_mul,smul_smul,mul_comm a,he]

end Pollock.Circuit
