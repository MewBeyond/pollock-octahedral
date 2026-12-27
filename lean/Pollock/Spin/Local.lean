module

public import Pollock.Spin.Diagonal
public import Pollock.Orbit.Motion
public import Pollock.GlobalNorm

/-! The local diagonal lattice in Hamilton coordinates at every
    prime, with equality of lattices for the integral spinor lifts. -/
@[expose] public section
noncomputable section
namespace Pollock.Spin
open Pollock.Lattice Matrix Quaternion
open scoped Quaternion

variable {p : ℕ} [Fact p.Prime]

def vector (x : E ℤ_[p]) : E ℚ_[p] := fun i => x i

def lat (p : ℕ) [Fact p.Prime] : Set (E ℚ_[p]) :=
  {v | ∃ x : E ℤ_[p], v = embed (vector x)}

theorem neg_mem {v : E ℚ_[p]} (h : v ∈ lat p) : -v ∈ lat p := by
  obtain ⟨x,rfl⟩ := h
  refine ⟨-x,?_⟩
  have e : vector (-x) = (-1:ℚ_[p]) • vector x := by
    funext i
    simp [vector]
  rw [e,scale_embed,neg_one_smul]

theorem raise_incl (x y z : ℤ_[p]) :
    Orbit.raiseV (incl x y z) = incl (x:ℚ_[p]) y z := by
  apply extV <;> simp [Orbit.raiseV,incl,axes] <;> norm_cast

theorem lat_good {v : E ℚ_[p]} : v ∈ lat p ↔
    ∃ w : V ℤ_[p], good w ∧ arr (Orbit.raiseV w) = v := by
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨incl (x 0) (x 1) (x 2),
      (good_iff (by norm_num : (7410:ℤ_[p]) ≠ 0) _).mpr ⟨_,_,_,rfl⟩,?_⟩
    rw [raise_incl]
    rfl
  rintro ⟨w,h,rfl⟩
  obtain ⟨x,y,z,rfl⟩ := (good_iff (by norm_num : (7410:ℤ_[p]) ≠ 0) _).mp h
  exact ⟨![x,y,z],congrArg arr (raise_incl x y z)⟩

def fromLocal (a : ℤ_[p]) (w : V ℤ_[p]) : ℍ[ℚ_[p]] := pack (a:ℚ_[p]) (Orbit.raiseV w)

theorem local_norm (a : ℤ_[p]) (w : V ℤ_[p]) :
    normSq (fromLocal a w) = (↑(nrd a w):ℚ_[p]) := by
  rw [fromLocal,pack_norm,Orbit.raise_norm]

theorem arr_scale {R : Type*} [CommRing R] (a : R) (v : V R) :
    arr (scale a v) = a • arr v := by
  funext i
  fin_cases i <;> rfl

theorem local_preserves {a : ℤ_[p]} {w : V ℤ_[p]} (hu : IsUnit (nrd a w)) (h : Stable w)
    (x : E ℚ_[p]) (hx : x ∈ lat p) : rot (fromLocal a w) *ᵥ x ∈ lat p := by
  obtain ⟨v,hv,rfl⟩ := lat_good.mp hx
  obtain ⟨r,hr⟩ := (hu.dvd : nrd a w ∣ 1)
  have eq : (r:ℚ_[p]) = (↑(nrd a w):ℚ_[p])⁻¹ := by
    apply Eq.symm
    exact inv_eq_of_mul_eq_one_right (by rw [← PadicInt.coe_mul,← hr];simp)
  refine lat_good.mpr ⟨scale r (turn a w v),scale_good _ (h a v hv),?_⟩
  rw [rot,Matrix.smul_mulVec,local_norm,Orbit.raise_scale,arr_scale,eq,Orbit.raise_turn,
    fromLocal,with_axis]

theorem local_stable {a : ℤ_[p]} {w : V ℤ_[p]} (hu : IsUnit (nrd a w)) (h : Stable w) :
    moved (rot (fromLocal a w)) (lat p) = lat p := by
  have ne : normSq (fromLocal a w) ≠ 0 := by rw [local_norm,PadicInt.coe_ne_zero];exact hu.ne_zero
  apply (proper ne).stable (local_preserves hu h)
  have t : star (fromLocal a w) = (-1:ℚ_[p]) • fromLocal (-a) w := by
    apply Quaternion.ext <;> simp [fromLocal,pack]
  rw [← rot_star,t,rot_smul (by norm_num)]
  exact local_preserves (by simpa [nrd] using hu) h

theorem gets_unit {u : ℚ_[p]} (h : inLocalNorm p u) :
    ∃ B : A ℚ_[p], SpinNorm B u ∧ moved B (lat p) = lat p := by
  obtain ⟨n,hn,rfl,a,w,e,hw⟩ := h
  exact ⟨_,lift_iff.mpr ⟨PadicInt.coe_ne_zero.mpr hn.ne_zero,fromLocal a w,
    by rw [local_norm,e],rfl⟩,local_stable (e.symm ▸ hn) hw⟩

end Pollock.Spin
