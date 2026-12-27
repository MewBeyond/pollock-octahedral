module

public import Pollock.Edges.Tuple

/-! A scalar reduction would force p² to divide the negative
    discriminant. For odd p the only possibility is the identity. -/
@[expose] public section
noncomputable section
namespace Pollock.Edges
open Hurwitz

def trivial (q : Element) := size q = 1 ∧ (tr q).natAbs = 2

theorem vector_zero (v : Triple) (w : sq3 v = 0) :
    v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 0 := by
  unfold sq3 at w
  constructor
  · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.2.1,sq_nonneg v.2.2])
  constructor
  · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.1,sq_nonneg v.2.2])
  · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.1,sq_nonneg v.2.1])

theorem zero_of_trivial {q : Element} (h : trivial q) : sq3 (vec q) = 0 := by
  have he := norm q
  rw [h.1] at he
  rcases Int.natAbs_eq_iff.mp h.2 with e|e <;> rw [e] at he <;> norm_num at he <;> omega

theorem identity {q : Element} (h : trivial q) (D : Base) (v : Place) : central (bar D q v) := by
  obtain ⟨a,b,c⟩ := vector_zero _ (zero_of_trivial h)
  rw [bar,scalar_image]
  simp [a,b,c]

theorem trace_cases {A : ℕ} (ha : A ∣ 3705) {q : Element} (h : admissible A q)
    (ht : tr q ≠ 0) :
    (size q = 1 ∧ ((tr q).natAbs = 1 ∨ (tr q).natAbs = 2)) ∨
    (size q = 2 ∧ (tr q).natAbs = 2) ∨ (size q = 3 ∧ (tr q).natAbs = 3) :=
  Even.Based.possibilities (Nat.pos_of_ne_zero (sf ha h.1).ne_zero)
    (Int.natAbs_pos.mpr ht) h.2 (bound q) (Nat.squarefree_iff_prime_squarefree.mp
      (sf ha h.1) 2 Nat.prime_two)

theorem disc {q : Element} {v : Place} {D : Base} (h : central (bar D q v)) :
    v.p*v.p ∣ (4*size q-(tr q).natAbs^2) := by
  rw [bar,scalar_image] at h
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  rw [← Int.natCast_dvd_natCast,Int.natCast_sub (bound q)]
  push_cast
  rw [sq_abs,norm,add_sub_cancel_left]
  unfold sq3
  exact dvd_add (dvd_add (by rw [sq];exact mul_dvd_mul h.1 h.1)
    (by rw [sq];exact mul_dvd_mul h.2.1 h.2.1)) (by rw [sq];exact mul_dvd_mul h.2.2 h.2.2)

theorem nonscalar {A : ℕ} (ha : A ∣ 3705) {q : Element} (h : admissible A q)
    (ht : ¬trivial q) (D : Base) (v : Place) : ¬central (bar D q v) := by
  intro hc
  have hw := disc hc
  have hp : 3 ≤ v.p := by have := v.prime.two_le;have := v.odd;omega
  by_cases e : tr q = 0
  · simp [e] at hw
    have hy : Nat.Coprime (v.p*v.p) 4 := by
      have he : Nat.Coprime v.p 2 := v.prime.coprime_iff_not_dvd.mpr
        (fun w => by have := Nat.le_of_dvd (by decide : 0 < 2) w;omega)
      simpa [sq] using he.pow 2 2
    exact Nat.squarefree_iff_prime_squarefree.mp (sf ha h.1) _ v.prime
      (hy.dvd_of_dvd_mul_left hw)
  have hm : 0 < 4*size q-(tr q).natAbs^2 ∧ 4*size q-(tr q).natAbs^2 ≤ 4 := by
    unfold trivial at ht
    rcases trace_cases ha h e with ⟨k,t|t⟩|⟨k,t⟩|⟨k,t⟩ <;> rw [k,t] <;> norm_num
    omega
  have := Nat.le_of_dvd hm.1 hw
  nlinarith

end Pollock.Edges
