module

public import Pollock.Circuit.Axis

/-! Orthogonality and proportionality in the coordinates of the
    diagonal lattice. The first test selects two pairings, the
    second selects all three. -/
@[expose] public section
noncomputable section
namespace Pollock.Circuit
open Hurwitz Edges Pollock.Lattice

def vanish (p : ℕ) (v : V (ZMod p)) : Prop :=
  (p ∣ 494 → di v = 0) ∧ (p ∣ 390 → dj v = 0) ∧ (p ∣ 285 → dk v = 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem perpendicular (p : ℕ) (hp : p = 3 ∨ p = 5 ∨ p = 13 ∨ p = 19) :
    ∀ a b c : ZMod p, dot ⟨a,b,c⟩ (lineVector p) = 0 ↔ vanish p ⟨a,b,c⟩ := by
  rcases hp with rfl|rfl|rfl|rfl <;> unfold vanish <;> decide +kernel

theorem odd_level {A : ℕ} (ha : A ∣ 3705) {v : Place} (h : v.p ∣ A) :
    v.p = 3 ∨ v.p = 5 ∨ v.p = 13 ∨ v.p = 19 := by
  rcases prime_cases ha h with rfl|rfl|rfl|rfl <;> decide

theorem cast_dots (v : Place) (V : V ℤ) :
    (di (modV (R := ZMod v.p) V) = 0 ↔ (v.p:ℤ) ∣ di V) ∧
    (dj (modV (R := ZMod v.p) V) = 0 ↔ (v.p:ℤ) ∣ dj V) ∧
    (dk (modV (R := ZMod v.p) V) = 0 ↔ (v.p:ℤ) ∣ dk V) := by
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd,di,dj,dk,modV]
  push_cast
  simp

theorem ordinary {A : ℕ} (ha : A ∣ 3705) {v : Place} (h : v.p ∣ A) (w : V ℤ) :
    dot (modV w) (lineVector v.p) = 0 ↔
    (v.p ∣ 494 → (v.p:ℤ) ∣ di w) ∧ (v.p ∣ 390 → (v.p:ℤ) ∣ dj w) ∧
    (v.p ∣ 285 → (v.p:ℤ) ∣ dk w) := by
  have e : dot (modV w) (lineVector v.p) = 0 ↔ vanish v.p (modV w) :=
    perpendicular _ (odd_level ha h) _ _ _
  obtain ⟨a,b,c⟩ := cast_dots v w
  rw [e,vanish,a,b,c]

theorem on_axis {A : ℕ} (ha : A ∣ 3705) {v : Place} (h : v.p ∣ A) (w : V ℤ) :
    inLine v.p (modV w) ↔ (v.p:ℤ) ∣ di w ∧ (v.p:ℤ) ∣ dj w ∧ (v.p:ℤ) ∣ dk w := by
  obtain ⟨a,b,c⟩ := cast_dots v w
  rw [← residue_iff (h.trans (ha.trans (by decide : 3705 ∣ 7410))),a,b,c]

end Pollock.Circuit
