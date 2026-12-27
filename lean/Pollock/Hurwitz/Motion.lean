module

public import Pollock.Hurwitz.Glue

/-! A simultaneous rotation carrying the base tuple to any prescribed
    tuple. At the bad odd primes the adjugate absorbs the error. -/
@[expose] public section
noncomputable section
namespace Pollock.Hurwitz
open Orbit.Split

theorem divide_matrix {R : Type*} [CommRing R] (U : M R) (X : M R) {a : R}
    (h : ∀ i j, a ∣ (X-U) i j) : ∃ W : M R, X = U + a • W := by
  choose w hw using h
  refine ⟨Matrix.of w,?_⟩
  ext i j
  simp [← hw, Matrix.sub_apply]

theorem adjusted {R : Type*} [CommRing R] (A B W : M R) :
    A*B + A.det • W = A*(B + A.adjugate*W) := by
  rw [mul_add,← mul_assoc A A.adjugate,Matrix.mul_adjugate,smul_mul_assoc,one_mul]

namespace Chart

variable (c : Chart) (D : Base)

theorem bad {x : H} (hx : (c.system D).ideal x) (i : c.P) :
    ∃ B, image (D (c.place i)) x = c.A (c.place i) * B := by
  obtain ⟨Y,hY⟩ := c.residue D hx i
  let v := c.place i
  let B : M ℤ_[v.p] := Matrix.of fun r s => ((Y r s).cast:ℤ)
  have hb : (c.res i).mapMatrix B = Y := by
    ext r s
    change c.res i (((Y r s).cast:ℤ):ℤ_[v.p]) = _
    rw [map_intCast,ZMod.intCast_zmod_cast]
  have h : ∀ r s, (c.A v).det ∣ (image (D v) x - c.A v * B) r s := by
    intro r s
    rw [c.determinant]
    apply dvd_trans (c.covers i)
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker]
    change (c.res i).mapMatrix (image (D v) x - c.A v*B) r s = _
    rw [map_sub,map_mul,hb]
    change ((c.res i).mapMatrix (image (D (c.place i)) x) - _) r s = _
    rw [hY]
    let T := (c.res i).mapMatrix (c.A v)*Y
    change (T - T) r s = 0
    rw [sub_self,Matrix.zero_apply]
  obtain ⟨W,hW⟩ := divide_matrix _ _ h
  exact ⟨_,hW.trans (adjusted _ _ _)⟩

theorem good (v : Place) (h : ¬v.p ∣ c.k) (X : M ℤ_[v.p]) :
    ∃ B, X = c.A v * B := by
  have hu : IsUnit (c.A v).det := by
    rw [c.determinant]
    apply Lattice.unit_of_residue
    rw [map_natCast]
    exact mt (ZMod.natCast_eq_zero_iff ..).mp h
  have h₁ (i j : Fin 2) : (c.A v).det ∣ (X-c.A v*0) i j := hu.dvd
  obtain ⟨W,hW⟩ := divide_matrix _ _ h₁
  exact ⟨_,hW.trans (adjusted _ _ _)⟩

theorem all_places {x : H} (hx : (c.system D).ideal x) (v : Place) :
    ∃ B, image (D v) x = c.A v * B := by
  by_cases h : v.p ∣ c.k
  · let i : c.P := ⟨v.p,Nat.mem_primeFactors.mpr
      ⟨v.prime,dvd_pow h (by decide : 2 ≠ 0),pow_ne_zero _ c.pos.ne'⟩⟩
    exact c.bad D hx i
  exact c.good v h _

theorem class_one : ∃ x : H, At D x c ∧ size x = c.k := by
  obtain ⟨x,hx,he,_⟩ := (c.system D).generator
  change size x = c.k at he
  refine ⟨x,?_,he⟩
  intro v
  obtain ⟨B,hB⟩ := c.all_places D hx v
  have h : B.det = 1 := by
    apply mul_left_cancel₀ (show (c.k:ℤ_[v.p]) ≠ 0 from Nat.cast_ne_zero.mpr c.pos.ne')
    rw [mul_one,← c.determinant v,← Matrix.det_mul,← hB,image_det,he,c.determinant]
  exact ⟨1,B,h.symm ▸ isUnit_one,by rw [one_smul,hB]⟩

end Chart
end Pollock.Hurwitz
