module

public import Pollock.Orbit.Centralizer
public import Pollock.Spin.Local

/-! Compose the local rotations on the pure space by quaternion multiplication. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Pollock.Lattice Spin Quaternion Matrix Alignment
open scoped Quaternion

variable {p : ℕ} [Fact p.Prime]

namespace Alignment.Turn

def lifted (r : Turn p) := fromLocal r.a r.w

theorem formula (r : Turn p) (x : V ℚ_[p]) :
    arr (r.act x) = rot r.lifted *ᵥ arr x := by
  change arr (scale _ (turn _ _ x)) = _
  rw [arr_scale,lifted,fromLocal,rot,smul_mulVec,pack_norm,with_axis]

def identity (p : ℕ) [Fact p.Prime] : Turn p :=
  ⟨1,⟨0,0,0⟩,by simp [nrd,sqn]⟩

theorem identity_act : (identity p).act = 1 := by
  apply Equiv.ext
  intro x
  apply (Function.LeftInverse.injective (point_arr (R := ℚ_[p])))
  have h : (identity p).lifted = 1 := by
    apply Quaternion.ext <;> simp [identity,lifted,fromLocal,pack,raiseV]
  rw [formula,h,rot_one,Matrix.one_mulVec]
  rfl

def imag (r t : Turn p) : V ℤ_[p] :=
  let v := r.w
  let w := t.w
  ⟨r.a*w.x+t.a*v.x+v.y*w.z-v.z*w.y,
   r.a*w.y+t.a*v.y+v.z*w.x-v.x*w.z,
   r.a*w.z+t.a*v.z+v.x*w.y-v.y*w.x⟩

def realPart (r t : Turn p) := r.a*t.a-dot r.w t.w

theorem formula_mul (r t : Turn p) :
    pack (realPart r t) (imag r t) = pack r.a r.w * pack t.a t.w := by
  apply Quaternion.ext <;> simp [pack,realPart,imag,dot] <;> ring

def compose (r t : Turn p) : Turn p :=
  ⟨realPart r t,imag r t,by
    rw [← pack_norm,formula_mul,map_mul,pack_norm,pack_norm]
    exact mul_ne_zero r.nz t.nz⟩

theorem lift_compose (r t : Turn p) : (r.compose t).lifted = r.lifted*t.lifted := by
  apply Quaternion.ext <;>
    simp [compose,imag,realPart,dot,lifted,fromLocal,pack,raiseV] <;> ring

theorem act_compose (r t : Turn p) : (r.compose t).act = r.act*t.act := by
  apply Equiv.ext
  intro x
  apply (Function.LeftInverse.injective (point_arr (R := ℚ_[p])))
  rw [Equiv.Perm.mul_apply,formula,lift_compose,rot_mul,← mulVec_mulVec,formula,formula]

end Alignment.Turn

end Pollock.Orbit
