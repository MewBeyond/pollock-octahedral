module

public import Pollock.Orbit.Bundles

/-! Effect of multiplying on the right at a single good place. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Pollock.Lattice Alignment Action Split
variable {s m : ℕ}

attribute [local instance] pr

namespace Bundle
open Matrix Function
variable (p : ↥s.primeFactors) (Y : Matrices s) (A B : LocalMatrix p)

theorem live_mul (hb : B.det ≠ 0) :
    Live (update Y p (A*B)) ↔ Live (update Y p A) := by
  unfold Live
  apply forall_congr'
  intro j
  by_cases e : j = p
  · subst j
    simp [det_mul,hb]
  simp [e]

theorem regular (h : Live (update Y p A)) : A.det ≠ 0 := by
  simpa only [update_self] using h p

theorem insert (v : Valid m s) (h : Live (update Y p A)) (hb : B.det ≠ 0) :
    assemble v (update Y p (A*B)) =
      assemble v (update Y p A) * slot ((data v p).send B hb) := by
  have ha := regular _ _ _ h
  have nz : (A*B).det ≠ 0 := by rw [det_mul];exact mul_ne_zero ha hb
  apply Action.ext
  intro l _
  rw [run_mul]
  by_cases t : l = p.val
  · subst l
    rw [center,places _ _ p,places _ _ p,update_self,update_self,
      live_eq _ _ nz,live_eq _ _ ha,Data.times _ ha hb]
  rw [off_center _ t,mul_one]
  by_cases e : l ∈ s.primeFactors
  · let j : ↥s.primeFactors := ⟨l,e⟩
    have diff : j ≠ p := fun h => t (congrArg Subtype.val h)
    rw [places _ _ j,places _ _ j,update_of_ne diff,update_of_ne diff]
  rw [rest _ _ e,rest _ _ e]

theorem center_unit (v : Valid m s) (h : Live (update Y p A))
    {a : ℤ_[p.val]} (ha : a ≠ 0) :
    assemble v (update Y p (a • A)) = assemble v (update Y p A) := by
  have nz : (a • (1 : M ℤ_[p.val])).det ≠ 0 := by
    rw [det_smul,det_one,mul_one]
    exact pow_ne_zero _ ha
  have w := insert p Y A _ v h nz
  rw [Data.central,Matrix.mul_smul,Matrix.mul_one] at w
  rw [w]
  have e : slot (1 : Equiv.Perm (V ℚ_[p.val])) = 1 := by
    apply Action.ext
    intro l _
    by_cases t : l=p.val
    · subst l;exact center _
    exact off_center _ t
  rw [e,mul_one]

theorem right_equiv (v : Valid m s) (C : Catalogue m) (x : Action)
    (h : Live (update Y p A)) (b : IsUnit B.det) :
    (C.compact v.level).same (x * assemble v (update Y p (A*B)))
      (x * assemble v (update Y p A)) := by
  rw [insert p Y A B v h b.ne_zero,← mul_assoc]
  exact Compact.shift _ _ _ (inside_slot (C := C.compact v.level)
    ((data v p).inside C (odd v p) (away v p) b))

end Bundle

end Pollock.Orbit
