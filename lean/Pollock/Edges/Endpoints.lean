module

public import Pollock.Edges.Columns
public import Pollock.Edges.Primitive

/-! Compare column lattices up to homothety. When the target basis
    has a unit entry, the homothety factor of an integral source
    belongs to the integer ring. -/
@[expose] public section
noncomputable section
namespace Pollock.Edges.Columns
open Hurwitz Orbit.Split

variable {v : Place}

def related (X Y : M ℤ_[v.p]) :=
  ∃ (u : ℤ_[v.p]) (B : M ℤ_[v.p]), u ≠ 0 ∧ IsUnit B.det ∧ X = u • (Y*B)

def pair (X : M ℤ_[v.p]) (l : L v) :=
  (related X 1 ∧ related (X*J l) (J l)) ∨ (related X (J l) ∧ related (X*J l) 1)

theorem regular {X Y : M ℤ_[v.p]} (hx : red v X ≠ 0) :
    related X Y ↔ ∃ B, IsUnit B.det ∧ X = Y*B := by
  constructor
  · rintro ⟨u,B,_,hu,rfl⟩
    have h : IsUnit u := Lattice.unit_of_residue (by
      intro e
      apply hx
      ext i j
      simp [red,e])
    refine ⟨u • B,?_,(Matrix.mul_smul _ _ _).symm⟩
    rw [Matrix.det_smul]
    exact (h.pow _).mul hu
  rintro ⟨B,h,rfl⟩
  exact ⟨1,B,one_ne_zero,h,(one_smul _ _).symm⟩

theorem at_base {X : M ℤ_[v.p]} (hx : red v X ≠ 0) : related X 1 ↔ IsUnit X.det := by
  rw [regular hx]
  simp

theorem at_source (X : M ℤ_[v.p]) (hx : red v X ≠ 0) (l : L v) :
    related X 1 ∧ related (X*J l) (J l) ↔ IsUnit X.det ∧ stable (red v X) l := by
  rw [at_base hx,← invariant]
  constructor
  · rintro ⟨h,u,B,_,_,he⟩
    exact ⟨h,u • B,he.trans (Matrix.mul_smul _ _ _).symm⟩
  rintro ⟨h,B,hB⟩
  have e := congrArg Matrix.det hB
  rw [Matrix.det_mul,Matrix.det_mul,det,mul_comm] at e
  have he := mul_left_cancel₀ (Nat.cast_ne_zero.mpr v.prime.ne_zero) e
  exact ⟨h,1,B,one_ne_zero,he ▸ h,by rw [one_smul,hB]⟩

theorem factor (X : M ℤ_[v.p]) (hx : red v X ≠ 0) (l : L v) :
    related X (J l) ↔
      (∃ z : ℤ_[v.p], IsUnit z ∧ X.det = v.p*z) ∧ lands (red v X) l := by
  rw [regular hx,← columns]
  constructor
  · rintro ⟨B,h,hB⟩
    exact ⟨⟨B.det,h,by rw [hB,Matrix.det_mul,det]⟩,B,hB⟩
  rintro ⟨⟨z,h,e⟩,B,hB⟩
  rw [hB,Matrix.det_mul,det] at e
  exact ⟨B,(mul_left_cancel₀ (Nat.cast_ne_zero.mpr v.prime.ne_zero) e).symm ▸ h,hB⟩

theorem return_base (X : M ℤ_[v.p]) (l : L v)
    (hd : ∃ z : ℤ_[v.p], IsUnit z ∧ X.det = v.p*z) :
    related (X*J l) 1 ↔ kills (red v X) l := by
  obtain ⟨z,hz,he⟩ := hd
  rw [← killed]
  constructor
  · rintro ⟨u,B,_,hu,e⟩
    rw [one_mul] at e
    have d := congrArg Matrix.det e
    rw [Matrix.det_mul,Matrix.det_smul,det,Fintype.card_fin] at d
    let f := (PadicInt.toZMod : ℤ_[v.p] →+* ZMod v.p)
    have w := congrArg f d
    rw [map_mul,map_natCast,ZMod.natCast_self,mul_zero,map_mul,map_pow] at w
    have h : f u = 0 := eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp w.symm).resolve_right (hu.map f).ne_zero)
    rw [← zero,e]
    ext i j
    simp [red,f] at h ⊢
    exact Or.inl h
  rintro ⟨B,hB⟩
  have e := congrArg Matrix.det hB
  rw [Matrix.det_mul,det,he,Matrix.det_smul,Fintype.card_fin] at e
  have e' : (v.p:ℤ_[v.p])^2*z = (v.p:ℤ_[v.p])^2*B.det := by linear_combination e
  have hp : (v.p:ℤ_[v.p]) ≠ 0 := Nat.cast_ne_zero.mpr v.prime.ne_zero
  have h := mul_left_cancel₀ (pow_ne_zero _ hp) e'
  exact ⟨v.p,B,hp,h ▸ hz,by rw [one_mul,hB]⟩

variable (D : Base) {q : Element}

theorem mod_mat (v : Place) : red v (mat D q v) = bar D q v := change_ring _ _ _

theorem nonzero (h : primitive q) (v : Place) : red v (mat D q v) ≠ 0 := by
  rw [mod_mat]
  intro hq
  have e := image_injective _ _ hq
  exact h.2 _ v.prime (by simpa [Common,ZMod.intCast_zmod_eq_zero_iff_dvd] using e)

theorem iff_fixes (h : primitive q) (v : Place) (l : L v) :
    pair (mat D q v) l ↔ fixes D q v l := by
  have n := nonzero D h v
  rw [pair,at_source _ n,factor _ n,mod_mat]
  unfold fixes swaps
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨a,by rw [← mod_mat];exact (return_base _ l a).mp c,b⟩
  rintro ⟨a,b,c⟩
  exact ⟨⟨a,c⟩,(return_base _ l a).mpr (by rwa [mod_mat])⟩

end Pollock.Edges.Columns
