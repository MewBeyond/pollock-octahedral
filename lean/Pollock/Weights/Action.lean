module

public import Pollock.Edges.Doubled
public import Pollock.Torus.Parity

/-! Projective rational Hamilton quaternions act on the three
    dyadic lines. Work with doubled integral representatives, so
    that their actions are defined even for even reduced norm. -/
@[expose] public section
noncomputable section
namespace Pollock.Weights
open Hurwitz Edges Pollock.Dyadic Pollock.Lattice
open scoped Quaternion

def axis (q : Element) : W := ⟨(vec q).1,(vec q).2.1,(vec q).2.2⟩

def Plays (a : Z) (w : W) (f : rotations) : Prop :=
  ∀ x : W, scale (nrd a w) (f.val x) = Lattice.turn a w x

theorem Plays.smul {a : Z} {w : W} {f : rotations} (e : Plays a w f) (c : Z) :
    Plays (c*a) (scale c w) f := by
  intro x
  have v : nrd (c*a) (scale c w) = c^2*nrd a w := by
    simp only [nrd,scale_norm,mul_pow,mul_add]
  rw [v,← scale_mul,e x]
  apply extV <;> simp only [Lattice.turn,dot,sqn,scale] <;> ring

theorem Plays.unique {a : Z} {w : W} {f g : rotations} (e : Plays a w f)
    (h : Plays a w g) (ha : nrd a w ≠ 0) : f = g := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact scale_inj ha ((e x).trans (h x).symm)

theorem norm_axis (q : Element) : nrd (tr q:Z) (axis q) = 4*(size q:Z) := by
  have h := congrArg (fun z : ℤ => (z:Z)) (Edges.norm q)
  simpa only [nrd,axis,sqn,sq3,Int.cast_add,Int.cast_ofNat,Int.cast_mul,Int.cast_natCast,
    Int.cast_pow] using h.symm

theorem nz {q : Element} (h : rat q ≠ 0) : nrd (tr q:Z) (axis q) ≠ 0 := by
  rw [norm_axis]
  exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (mt (size_zero _).mp h))

def spin (q : Element) (h : rat q ≠ 0) : rotations := (rotation_exists _ _ (nz h)).choose

theorem spin_spec (q : Element) (h : rat q ≠ 0) : Plays (tr q:Z) (axis q) (spin q h) :=
  (rotation_exists _ _ (nz h)).choose_spec

theorem clear {q r : Element} {c : ℚ} (e : rat q = c • rat r) :
    (c.den:Z)*tr q = (c.num:Z)*tr r ∧
      scale (c.den:Z) (axis q) = scale (c.num:Z) (axis r) := by
  have b : (c.den:ℚ) • rat q = (c.num:ℚ) • rat r := by
    rw [e,smul_smul,Rat.den_mul_eq_num]
  have cast (u v : ℤ) (h : (c.den:ℚ)*(u:ℚ) = (c.num:ℚ)*(v:ℚ)) :
      (c.den:Z)*(u:Z) = (c.num:Z)*(v:Z) := by
    have : (c.den:ℤ)*u = c.num*v := by exact_mod_cast h
    exact_mod_cast this
  have a := congrArg QuaternionAlgebra.re b
  have i := congrArg QuaternionAlgebra.imI b
  have j := congrArg QuaternionAlgebra.imJ b
  have k := congrArg QuaternionAlgebra.imK b
  simp [rat,eval] at a i j k
  simp only [axis,scale]
  exact ⟨cast _ _ (by unfold tr;push_cast;linarith),extV
    (cast _ _ (by simp only [vec];push_cast;linarith))
    (cast _ _ (by simp only [vec];push_cast;linarith))
    (cast _ _ (by simp only [vec];linarith))⟩

theorem spin_eq {x y : Element} (hx : rat x ≠ 0) (hy : rat y ≠ 0)
    (h : proj x = proj y) : spin x hx = spin y hy := by
  obtain ⟨c,_,e⟩ := (proj_eq hx hy).mp h
  obtain ⟨a,b⟩ := clear e
  have t := (spin_spec y hy).smul c.num
  rw [← a,← b] at t
  apply ((spin_spec x hx).smul c.den).unique t
  rw [nrd,scale_norm,mul_pow,← mul_add]
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr c.den_nz)) (nz hx)

end Pollock.Weights
