module

public import Pollock.Orbit.Restricted

/-! The relation from rational rotations and the prescribed compact group.
    Compose witnesses before comparing class labels. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Pollock.Lattice Pollock.Spin Matrix Quaternion
open scoped Quaternion

namespace Representative
variable {p : ℕ} [Fact p.Prime]

def rPart (g h : Representative) := g.a*h.a-dot g.w h.w

def iPart (g h : Representative) : V ℤ :=
  let v := g.w
  let w := h.w
  ⟨g.a*w.x+h.a*v.x+v.y*w.z-v.z*w.y,
   g.a*w.y+h.a*v.y+v.z*w.x-v.x*w.z,
   g.a*w.z+h.a*v.z+v.x*w.y-v.y*w.x⟩

def compose (g h : Representative) : Representative :=
  ⟨g.rPart h,g.iPart h,by
    have e : pack (g.rPart h) (g.iPart h) = pack g.a g.w*pack h.a h.w := by
      apply Quaternion.ext <;> simp [pack,rPart,iPart,dot] <;> ring
    rw [← pack_norm,e,map_mul,pack_norm,pack_norm]
    exact mul_ne_zero g.nonzero h.nonzero⟩

def quat (g : Representative) (p : ℕ) [Fact p.Prime] : ℍ[ℚ_[p]] := pack g.a (over g.w)

theorem lift_compose (g h : Representative) (p : ℕ) [Fact p.Prime] :
    (g.compose h).quat p = g.quat p * h.quat p := by
  apply Quaternion.ext <;> simp [quat,pack,compose,iPart,rPart,dot,over] <;> ring

theorem formula (g : Representative) (x : V ℚ_[p]) :
    arr (g.motion.run p x) = rot (g.quat p) *ᵥ arr x := by
  change arr (scale _ (turn _ _ x)) = _
  rw [arr_scale,quat,rot,smul_mulVec,pack_norm,with_axis]

theorem act_compose (g h : Representative) (p : ℕ) [Fact p.Prime] :
    (g.compose h).motion.run p = g.motion.run p * h.motion.run p := by
  apply Equiv.ext
  intro x
  apply Function.LeftInverse.injective (point_arr (R := ℚ_[p]))
  rw [Equiv.Perm.mul_apply,formula,lift_compose,rot_mul,← mulVec_mulVec,formula,formula]

def idRep : Representative := ⟨1,⟨0,0,0⟩,by simp [nrd,sqn]⟩

theorem idRep_run (p : ℕ) [Fact p.Prime] : idRep.motion.run p = 1 := by
  apply Equiv.ext
  intro x
  apply Function.LeftInverse.injective (point_arr (R := ℚ_[p]))
  have h : idRep.quat p = 1 := by
    apply Quaternion.ext <;> simp [pack,quat,idRep,over]
  rw [formula,h,rot_one,Matrix.one_mulVec]
  rfl

end Representative

variable {m : ℕ} {C : Compact m} {x y z : Action}

theorem Compact.same.refl (C : Compact m) (x : Action) : C.same x x := by
  refine ⟨Representative.idRep,fun p _ => ⟨1,(C.U p).one_mem,?_⟩⟩
  rw [Representative.idRep_run,one_mul,mul_one]

theorem Compact.same.trans (b : C.same x y) (c : C.same y z) : C.same x z := by
  obtain ⟨g,h⟩ := b
  obtain ⟨f,k⟩ := c
  refine ⟨f.compose g,fun p _ => ?_⟩
  obtain ⟨u,hu,r⟩ := h p
  obtain ⟨v,hv,t⟩ := k p
  exact ⟨v*u,(C.U p).mul_mem hv hu,by
    rw [Representative.act_compose,mul_assoc,r,← mul_assoc,t,mul_assoc]⟩

theorem Compact.shift (C : Compact m) (x u : Action)
    (h : ∀ p : ℕ, ∀ [Fact p.Prime], u.run p ∈ C.U p) :
    C.same (x*u) x := by
  refine ⟨Representative.idRep,fun p _ => ⟨_,h p,?_⟩⟩
  rw [Representative.idRep_run,one_mul,Action.run_mul]

end Pollock.Orbit
