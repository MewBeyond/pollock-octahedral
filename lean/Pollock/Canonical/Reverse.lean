module

public import Pollock.Canonical.Direct

/-! The second projection. The fibers are the choices of endpoint at
    every odd prime of the level. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Hurwitz Stabilizer
variable {A m r : ℕ} (D : Base) (L : Level m A r) (C : Catalogue m)
    (hm : m ∣ 7410)

def back (b : Bits A) :=
  assemble L.divides (onTwo_mem 0) (w := fun v d =>
    orient (D v) (axis D v) (b v d)) (fun _ _ => edge_local (orient_mem _ _ _))

include hm in
theorem within (b : Bits A) : back D L b ∈ U C := by
  rw [conditions D L C hm]
  refine ⟨fun _ => onTwo_spec (at_two ..),fun v n => ?_,fun v d => ?_⟩
  · rw [back,outside _ _ _ v n]
    exact (integralGroup _).one_mem
  rw [back,inside _ _ _ v d]
  exact orient_mem _ _ _

include hm in
theorem match_back (b : Bits A) (k : Ad) (h : k ∈ U C) :
    (back D L b)⁻¹ * k ∈ K ↔
      ∀ v d, evalAt v.p k • here v = side (D v) (axis D v) (b v d) := by
  rw [conditions D L C hm] at h
  rw [inK_odd]
  have w (v : Place) (d : v.p ∣ A) :
      evalAt v.p ((back D L b)⁻¹*k) ∈ integralGroup v.p ↔
        evalAt v.p k • here v = side (D v) (axis D v) (b v d) := by
    rw [map_mul,map_inv,← fixes_here (v := v),mul_smul,inv_smul_eq_iff,back,
      inside _ _ _ v d,orient_spec]
  constructor
  · exact fun t v d => (w v d).mp (t v)
  intro a v
  by_cases d : v.p ∣ A
  · exact (w v d).mpr (a v d)
  rw [map_mul,map_inv,back,outside _ _ _ v d,inv_one,one_mul]
  exact h.2.1 v d

include hm in
def reverse : Slice (U C) K (Choices A) := by
  refine Slice.rekey (B := Bits A) ⟨back D L,within D L C hm,?_⟩ (bits L.divides)
  intro k h
  have f (v : Place) (d : v.p ∣ A) :=
    sides (D v) (axis D v) (((conditions D L C hm k).mp h).2.2 v d)
  let b : Bits A := fun v d => (f v d).exists.choose
  refine ⟨b,(match_back D L C hm b k h).mpr (fun v d => (f v d).exists.choose_spec),?_⟩
  intro c e
  have w := (match_back D L C hm c k h).mp e
  exact funext fun v => funext fun d => (f v d).unique (w v d) (f v d).exists.choose_spec

end Pollock.Canonical
