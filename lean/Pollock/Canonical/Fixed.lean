module

public import Pollock.Canonical.Measures

/-! Identify the embedded quadratic algebra by the fixed pure vector.
    No primitivity or unit condition on an integral quaternion lift is needed. -/
@[expose] public section
noncomputable section
namespace Pollock.Toric
open Orbit Orbit.Alignment Pollock.Lattice Spin Quaternion
open scoped Quaternion
variable {K : Type*} [Field K]

theorem commutation (a : K) (w v : V K) (h : nrd a w ≠ 0)
    (k : rotation a w h v = v) : pack a w * pack 0 v = pack 0 v * pack a w := by
  have e := scaled a w h v
  rw [k] at e
  have m := on_pure (pack a w) (arr v)
  rw [with_axis,← e] at m
  have f : pureVec (arr (scale (nrd a w) v)) = nrd a w • pack 0 v := by
    apply Quaternion.ext <;> simp [pureVec,point,arr,scale,pack]
  rw [f] at m
  have t := congrArg (fun z => z * pack a w) m
  simp only [smul_mul_assoc,mul_assoc,star_mul_self,pack_norm,Quaternion.mul_coe_eq_smul,
    mul_smul_comm] at t
  exact (smul_right_injective _ h t).symm

theorem proportion [CharZero K] (a : K) (w v : V K) (h : nrd a w ≠ 0)
    (k : rotation a w h v = v) : scale (sqn v) w = scale (dot w v) v := by
  have t := commutation a w v h k
  have i := congrArg (fun q : ℍ[K] => q.imI) t
  have j := congrArg (fun q : ℍ[K] => q.imJ) t
  have z := congrArg (fun q : ℍ[K] => q.imK) t
  simp [pack] at i j z
  apply extV <;> simp only [scale,sqn,dot]
  · linear_combination (v.y*z-v.z*j)/2
  · linear_combination (v.z*i-v.x*z)/2
  · linear_combination (v.x*j-v.y*i)/2

variable {p : ℕ} [Fact p.Prime]

def times (c : ℤ_[p]) (hc : c ≠ 0) (r : Turn p) : Turn p :=
  ⟨c*r.a,scale c r.w,by
    have e : nrd (c*r.a) (scale c r.w) = c^2*nrd r.a r.w := by
      simp only [nrd,sqn,scale];ring
    rw [e];exact mul_ne_zero (pow_ne_zero _ hc) r.nz⟩

theorem times_eq (c : ℤ_[p]) (hc : c ≠ 0) (r : Turn p) :
    (times c hc r).act = r.act := by
  apply Equiv.ext
  intro x
  apply Function.LeftInverse.injective (point_arr (R := ℚ_[p]))
  have h : (times c hc r).lifted = (c:ℚ_[p]) • r.lifted := by
    apply Quaternion.ext <;> simp [Turn.lifted,fromLocal,pack,times,scale,raiseV]
  rw [Turn.formula,Turn.formula,h,rot_smul (PadicInt.coe_ne_zero.mpr hc)]

theorem local_inside (r : Turn p) (v : V ℤ_[p]) (n : sqn v ≠ 0)
    (h : r.act (raiseV v) = raiseV v) :
    ∃ t : Turn p, ∃ z, r.act = t.act ∧ t.w = scale z v := by
  refine ⟨_,dot r.w v,(times_eq _ n r).symm,?_⟩
  apply raise_inj
  change raiseV (scale (sqn v) r.w) = _
  rw [raise_scale,raise_scale]
  have t := proportion (r.a:ℚ_[p]) (raiseV r.w) (raiseV v)
    (by rw [← raise_norm];exact PadicInt.coe_ne_zero.mpr r.nz) h
  simpa [sqn,dot,raiseV] using t

end Pollock.Toric
