module

public import Pollock.Curve
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic

/-! A nonsquare discriminant forces a solution of the cubic modulo a prime.
    With no rational root, Frobenius cycles the three roots and fixes their
    alternant, which gives a square root in the prime field. -/
@[expose] public section
namespace Pollock.Sharp

variable {K : Type*} [Field K]

def poly (n x : K) : K := 2*x^3+x-3*n

def discriminant (n : K) := -(2+243*n^2)

def alt (x y z : K) := 2*(x-y)*(y-z)*(z-x)

theorem divided {x y n : K} (hx : poly n x = 0) (hy : poly n y = 0) (ne : x ≠ y) :
    2*(x^2+x*y+y^2)+1 = 0 := by
  apply (mul_eq_zero.mp (show (x-y)*(2*(x^2+x*y+y^2)+1) = 0 by
    unfold poly at *
    linear_combination hx-hy)).resolve_left (sub_ne_zero.mpr ne)

theorem third {x y n : K} (hx : poly n x = 0) (h : 2*(x^2+x*y+y^2)+1 = 0) :
    poly n (-x-y) = 0 := by
  unfold poly at *
  linear_combination hx+(-2*x-y)*h

theorem alternant {x y n : K} (hx : poly n x = 0) (h : 2*(x^2+x*y+y^2)+1 = 0) :
    alt x y (-x-y)^2 = discriminant n := by
  unfold poly at hx
  unfold alt discriminant
  linear_combination
    (62*x^4-38*x^3*y-30*x^2*y^2+23*x^2+16*x*y^3-4*x*y+8*y^4-4*y^2+2)*h -
    27*(2*x^3+x+3*n)*hx

theorem cycle (f : K →+* K) (n : ℕ) (x : K) (hx : poly (n:K) x = 0)
    (two : (2:K) ≠ 0) (move : ∀ a, poly (n:K) a = 0 → f a ≠ a) :
    ∃ v, f v = v ∧ v^2 = discriminant (n:K) := by
  let y := f x
  let z := -x-y
  have preserves : ∀ a, poly (n:K) a = 0 → poly (n:K) (f a) = 0 := by
    intro a ha
    simpa only [poly,map_sub,map_add,map_mul,map_pow,map_ofNat,map_natCast,map_zero] using congrArg f ha
  have hy : poly (n:K) y = 0 := preserves _ hx
  have hxy : x ≠ y := (move x hx).symm
  have h := divided hx hy hxy
  have hz : poly (n:K) z = 0 := third hx h
  have ne : f y ≠ x := by
    intro he
    apply move z hz
    change f (-x-y) = -x-y
    rw [map_sub,map_neg,he,show f x = y from rfl]
    ring
  have e : f y = z := by
    have t := divided hy (preserves _ hy) (move y hy).symm
    have eq : 2*(f y-x)*(f y-z) = 0 := by
      unfold z
      linear_combination t-h
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left
      (mul_ne_zero two (sub_ne_zero.mpr ne)))
  have e' : f z = x := by
    change f (-x-y) = x
    rw [map_sub,map_neg,e,show f x = y from rfl]
    unfold z
    ring
  refine ⟨alt x y z,?_,alternant hx h⟩
  simp only [alt,map_mul,map_sub,map_ofNat,e,e',show f x = y from rfl]
  ring

open Polynomial in
theorem exists_zero [IsAlgClosed K] (n : K) (h : (3:K) ≠ 0) :
    ∃ x, poly n x = 0 := by
  let P : K[X] := C 2*X^3+X-C (3*n)
  have ev : ∀ x, P.eval x = poly n x := by intro x; simp [P,poly]
  have ne : P.degree ≠ 0 := by
    intro he
    have eq : poly n 1 = poly n 0 := by
      rw [← ev,← ev,degree_le_zero_iff.mp he.le]
      simp
    apply h
    unfold poly at eq
    linear_combination eq
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P ne
  exact ⟨x,(ev x).symm.trans hx⟩

theorem inert_root (p n : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hn : ¬ IsSquare (discriminant (n:ZMod p))) :
    ∃ u, raw u ≡ 3*n [MOD p] := by
  let E := AlgebraicClosure (ZMod p)
  let f := frobenius E p
  let j := algebraMap (ZMod p) E
  have lift : ∀ a : E, f a = a → ∃ b, j b = a := by
    intro a ha
    apply RingHom.mem_fieldRange.mp
    apply (bot_le : (⊥ : Subfield E) ≤ j.fieldRange)
    exact (Subfield.mem_bot_iff_pow_eq_self E p).mpr ha
  have ch : ∀ m : ℕ, 0 < m → m < p → (m:E) ≠ 0 := by
    intro m hm hmp h
    exact (not_le.mpr hmp) (Nat.le_of_dvd hm ((CharP.cast_eq_zero_iff E p m).mp h))
  have h2 : (2:E) ≠ 0 := by simpa using ch 2 (by decide) (by omega)
  have h3 : (3:E) ≠ 0 := by simpa using ch 3 (by decide) (by omega)
  obtain ⟨x,hx⟩ := exists_zero (n:E) h3
  by_contra! ho
  have move : ∀ a, poly (n:E) a = 0 → f a ≠ a := by
    intro a ha he
    obtain ⟨u,rfl⟩ := lift a he
    apply ho u.val
    rw [← ZMod.natCast_eq_natCast_iff]
    apply j.injective
    unfold raw
    push_cast
    rw [ZMod.natCast_zmod_val]
    simp only [map_add,map_mul,map_pow,map_ofNat,map_natCast]
    exact sub_eq_zero.mp ha
  obtain ⟨v,hv,e⟩ := cycle f n x hx h2 move
  obtain ⟨u,rfl⟩ := lift v hv
  apply hn
  refine ⟨u,j.injective ?_⟩
  simp only [discriminant,map_neg,map_add,map_mul,map_pow,map_ofNat,map_natCast]
  exact e.symm.trans (sq _)

end Pollock.Sharp
