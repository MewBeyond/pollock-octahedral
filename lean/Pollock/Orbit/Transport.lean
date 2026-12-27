module

public import Pollock.Orbit.Motion

/-! Denominators of Hermite translates. A place outside the Hecke
    index retains its original lattice condition, including at two. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Pollock.Lattice

structure Valid (m s : ℕ) : Prop where
  pos : 0 < s
  odd : s%2 = 1
  cp : s.Coprime m
  level : m ∣ 7410

theorem marked {n : ℕ} (q : Shape n) : Valid (2*q.A) q.s := by
  have c := q.primeTo.of_dvd_left (dvd_mul_left q.s q.t)
  have no := Nat.prime_two.coprime_iff_not_dvd.mp (c.symm.of_dvd_left (dvd_mul_right 2 q.A))
  exact ⟨q.sp,by omega,c,⟨q.g,by rw [mul_assoc,mul_comm q.A,q.level];rfl⟩⟩

theorem unmarked {n : ℕ} (q : Shape n) : Valid q.A q.s := by
  have h := marked q
  have d : q.A ∣ 2*q.A := dvd_mul_left _ _
  exact ⟨q.sp,h.odd,h.cp.of_dvd_right d,d.trans h.level⟩

variable {s m p : ℕ} [Fact p.Prime]

def Local (m : ℕ) (v : V ℤ_[p]) := p ∣ m → inLine p (modp v)

theorem local_iff (hd : m ∣ 7410) (v : V ℤ_[p]) :
    Local m v ↔ line (m:ℤ_[p]) v := by
  by_cases h : p ∣ m
  · have pp := h.trans hd
    have a : (p:ℤ_[p]) ∣ (m:ℤ_[p]) := map_dvd (Nat.castRingHom ℤ_[p]) h
    have b : (m:ℤ_[p]) ∣ 7410 := by simpa using map_dvd (Nat.castRingHom ℤ_[p]) hd
    have e (x : ℤ_[p]) : (7410:ℤ_[p]) ∣ x ↔ (m:ℤ_[p]) ∣ x :=
      ⟨b.trans,fun t => (index_local pp x).mpr (a.trans t)⟩
    simp only [Local,h,true_implies,← local_line pp,good,e,line]
  have u : IsUnit (m:ℤ_[p]) := by
    apply unit_of_residue
    rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
    exact h
  exact ⟨fun _ => ⟨u.dvd,u.dvd,u.dvd⟩,fun _ t => False.elim (h t)⟩

namespace Translations

theorem nonzero (i : Translations s) (hs : 0 < s) (ho : s%2=1) (hp : p ∣ s) :
    nrd ((scalar i hs ho hp):ℚ_[p]) (raiseV (vector i hs ho hp)) ≠ 0 := by
  rw [← raise_norm,PadicInt.coe_ne_zero,norm]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

def step (hs : 0 < s) (ho : s%2=1) (i : Translations s) (p : ℕ) [Fact p.Prime] :
    Equiv.Perm (V ℚ_[p]) :=
  if hp : p ∣ s then rotation _ _ (nonzero i hs ho hp) else 1

theorem clear_step (h : Valid m s) (i : Translations s) (y : V ℤ_[p]) (hy : Local m y) :
    ∃ (d : ℤ_[p]) (z : V ℤ_[p]), d ∣ (s:ℤ_[p]) ∧ Local m z ∧
      scale (d:ℚ_[p]) ((step h.pos h.odd i p)⁻¹ (raiseV y)) = raiseV z := by
  unfold step
  by_cases hp : p ∣ s
  · rw [dite_eq_left hp]
    have no := (Fact.out : p.Prime).coprime_iff_not_dvd.mp (h.cp.of_dvd_left hp)
    refine ⟨_,turn (-(scalar i h.pos h.odd hp)) (vector i h.pos h.odd hp) y,
      divides i h.pos h.odd hp,fun u => False.elim (no u),?_⟩
    rw [raise_norm,scaled_inv,raise_turn,PadicInt.coe_neg]
  refine ⟨1,y,one_dvd _,hy,?_⟩
  rw [dite_eq_right hp,inv_one,Equiv.Perm.one_apply,PadicInt.coe_one,scaling_one]

end Translations

end Pollock.Orbit
