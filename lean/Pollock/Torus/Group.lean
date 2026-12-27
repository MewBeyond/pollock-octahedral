module

public import Pollock.Torus.Integral

/-! Integral rotations induced by quaternion conjugation, with all
    denominators retained. Composition corresponds to quaternion product. -/
@[expose] public section
noncomputable section
namespace Pollock.Dyadic
open Pollock.Lattice

def scalar (a : Z) (u : W) (b : Z) (v : W) := a*b-dot u v

def vector (a : Z) (u : W) (b : Z) (v : W) : W :=
  ⟨a*v.x+b*u.x+u.y*v.z-u.z*v.y,
   a*v.y+b*u.y+u.z*v.x-u.x*v.z,
   a*v.z+b*u.z+u.x*v.y-u.y*v.x⟩

theorem product_norm (a : Z) (u : W) (b : Z) (v : W) :
    nrd (scalar a u b v) (vector a u b v) = nrd a u * nrd b v := by
  simp only [scalar,vector,nrd,sqn,dot]
  ring

set_option maxHeartbeats 1200000 in
theorem product_turn (a : Z) (u : W) (b : Z) (v w : W) :
    turn (scalar a u b v) (vector a u b v) w = turn a u (turn b v w) := by
  apply extV <;> simp only [turn,scalar,vector,sqn,dot] <;> ring

theorem inv_turn (a : Z) (u x y : W) (h : nrd a u ≠ 0)
    (e : scale (nrd a u) y = turn a u x) :
    scale (nrd (-a) u) x = turn (-a) u y := by
  have en : nrd (-a) u = nrd a u := by simp [nrd]
  apply scale_inj h
  rw [en,scale_mul,← sq,← turn_inverse a u x,← e,turn_scale]

theorem compose (a : Z) (u : W) (b : Z) (v x y z : W)
    (e : scale (nrd b v) y = turn b v x) (f : scale (nrd a u) z = turn a u y) :
    scale (nrd (scalar a u b v) (vector a u b v)) z =
      turn (scalar a u b v) (vector a u b v) x := by
  rw [product_norm,product_turn,← e,turn_scale,← f,scale_mul,mul_comm]

def rotations : Subgroup (Equiv.Perm W) where
  carrier := {f | ∃ (a : Z) (u : W), nrd a u ≠ 0 ∧
    ∀ x, scale (nrd a u) (f x) = turn a u x}
  one_mem' := by
    refine ⟨1,zeroV,by simp [zeroV,nrd,sqn],fun v => ?_⟩
    apply extV <;> simp [zeroV,turn,nrd,sqn,scale,dot]
  mul_mem' := by
    rintro f g ⟨a,u,ha,hf⟩ ⟨b,v,hb,hg⟩
    refine ⟨scalar a u b v, vector a u b v,?_,fun x => ?_⟩
    · rw [product_norm]; exact mul_ne_zero ha hb
    exact compose a u b v _ _ _ (hg x) (hf (g x))
  inv_mem' := by
    rintro f ⟨a,u,ha,hf⟩
    refine ⟨-a,u,by simpa [nrd] using ha,fun x => ?_⟩
    apply inv_turn a u _ _ ha
    have h := hf (f⁻¹ x)
    rw [← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply] at h
    exact h

theorem rotation_exists (a : Z) (u : W) (h : nrd a u ≠ 0) :
    ∃ f : rotations, ∀ x, scale (nrd a u) (f.val x) = turn a u x := by
  choose f hf using fun v => integral a u v h
  have nh : nrd (-a) u ≠ 0 := by simpa [nrd] using h
  choose g hg using fun v => integral (-a) u v nh
  let F : Equiv.Perm W := {
    toFun := f
    invFun := g
    left_inv := fun x => scale_inj nh ((hg _).trans (inv_turn a u _ _ h (hf x)).symm)
    right_inv := by
      intro x
      have e := inv_turn (-a) u _ _ nh (hg x)
      rw [neg_neg] at e
      exact scale_inj h ((hf _).trans e.symm) }
  exact ⟨⟨F,a,u,h,hf⟩,hf⟩

theorem isometry (f : rotations) (x : W) : sqn (f.val x) = sqn x := by
  obtain ⟨a,u,ha,hf⟩ := f.property
  have e := congrArg sqn (hf x)
  rw [scale_norm,turn_norm] at e
  exact mul_left_cancel₀ (pow_ne_zero 2 ha) e

theorem additive (f : rotations) (x y : W) :
    f.val (diff x y) = diff (f.val x) (f.val y) := by
  obtain ⟨a,u,ha,hf⟩ := f.property
  apply scale_inj ha
  rw [hf]
  have e (r : Z) (s t : W) : scale r (diff s t) = diff (scale r s) (scale r t) := by
    apply extV <;> simp only [diff,scale,mul_sub]
  rw [e,hf,hf]
  apply extV <;> simp only [diff,turn,dot] <;> ring

theorem parity_iff (f : rotations) (x y : W) :
    modp (f.val x) = modp (f.val y) ↔ modp x = modp y := by
  rw [reduce_eq,← additive,isometry,reduce_eq]

end Pollock.Dyadic
