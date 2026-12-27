module

public import Pollock.Hurwitz.Projective

/-! An integral representative of minimum norm is primitive. Odd
    stabilizer valuations and the dyadic congruence force norm 1 or 2. -/
@[expose] public section
noncomputable section
namespace Pollock.Hurwitz
open Quaternion
open scoped Quaternion

def Common (n : ℕ) (x : H) :=
  (n:ℤ) ∣ x.a ∧ (n:ℤ) ∣ x.b ∧ (n:ℤ) ∣ x.c ∧ (n:ℤ) ∣ x.d

theorem smaller {n : ℕ} (hn : 1 < n) {x : H} (h : rat x ≠ 0) (hc : Common n x) :
    ∃ y, rat y ≠ 0 ∧ proj y = proj x ∧ size y < size x := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := hc
  let y : H := ⟨a,b,c,d⟩
  have e : rat x = (n:ℚ) • rat y := by
    apply Quaternion.ext <;> simp [rat,eval,ha,hb,hc,hd,y] <;> ring
  have hy : rat y ≠ 0 := by intro t;rw [e,t,smul_zero] at h;exact h rfl
  have hp : (0:ℚ) < normSq (rat y) := lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr hy).symm
  have hq : (1:ℚ) < n := by exact_mod_cast hn
  refine ⟨y,hy,((proj_eq h hy).mpr ⟨n,by positivity,e⟩).symm,?_⟩
  rw [← Nat.cast_lt (α := ℚ),rat_size,rat_size,e,normSq_smul]
  exact lt_mul_of_one_lt_left hp (one_lt_pow₀ hq (by decide))

theorem odd_content {D : Base} {x : H} (ha : At D x origin) (v : Place)
    (h : v.p ∣ size x) : Common v.p x := by
  obtain ⟨z,B,hB,he⟩ := ha v
  change image (D v) x = z • (1 * B) at he
  rw [one_mul] at he
  let f := (PadicInt.toZMod : ℤ_[v.p] →+* ZMod v.p)
  have hz : f z = 0 := by
    have e : f (image (D v) x).det = 0 := by
      rw [image_det,map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [he,Matrix.det_smul,map_mul,map_pow,Fintype.card_fin] at e
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e).resolve_right (hB.map f).ne_zero)
  have he' : image (reduce f (D v)) x = 0 := by
    rw [← change_ring,he]
    ext i j
    simp [hz]
  have b := image_injective _ _ he'
  simpa only [Common,ZMod.intCast_zmod_eq_zero_iff_dvd] using b

set_option maxHeartbeats 0 in
theorem dyadic : ∀ a b c d : ZMod 4, a^2+a*d+b^2+b*d+c^2+c*d+d^2 = 0 →
    2*a = 0 ∧ 2*b = 0 ∧ 2*c = 0 ∧ 2*d = 0 := by decide +kernel

theorem even_of_twice {z : ℤ} (h : 2*(z:ZMod 4) = 0) : (2:ℤ) ∣ z := by
  have e : ((2*z:ℤ):ZMod 4) = 0 := by push_cast;exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e
  norm_num at e
  omega

theorem two_content {x : H} (h : 4 ∣ size x) : Common 2 x := by
  have e : ((weight x):ZMod 4) = 0 := by
    rw [← cast_size,Int.cast_natCast]
    exact (ZMod.natCast_eq_zero_iff ..).mpr h
  unfold weight at e
  push_cast at e
  obtain ⟨a,b,c,d⟩ := dyadic _ _ _ _ e
  simpa [Common] using And.intro (even_of_twice a)
    ⟨even_of_twice b,even_of_twice c,even_of_twice d⟩

theorem small {m : ℕ} (h : ¬4 ∣ m) (ho : ∀ v : Place, ¬v.p ∣ m) : m = 1 ∨ m = 2 := by
  have hp : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 := by
    intro p pr hd
    exact pr.eq_two_or_odd.resolve_right fun e => ho ⟨p,pr,e⟩ hd
  by_cases e : m = 1
  · exact .inl e
  obtain ⟨p,pr,pd⟩ := Nat.exists_prime_and_dvd e
  rw [hp p pr pd] at pd
  obtain ⟨k,rfl⟩ := pd
  by_cases f : k = 1
  · simp [f]
  obtain ⟨q,qr,qd⟩ := Nat.exists_prime_and_dvd f
  rw [hp q qr (dvd_mul_of_dvd_right qd _)] at qd
  omega

theorem normalized {g : G} {D : Base}
    (ha : ∀ x, rat x ≠ 0 → proj x = g → At D x origin) :
    ∃ x, proj x = g ∧ (size x = 1 ∨ size x = 2) ∧ positive x := by
  obtain ⟨x,hx,e,hmin⟩ := minimal g
  have no (n : ℕ) (hn : 1 < n) : ¬Common n x := by
    intro h
    obtain ⟨y,hy,ey,lt⟩ := smaller hn hx h
    exact lt.not_ge (hmin y hy (ey.trans e))
  have hm := small (mt two_content (no 2 (by decide)))
    (fun v => mt (odd_content (ha x hx e) v) (no v.p v.prime.one_lt))
  by_cases h : positive x
  · exact ⟨x,e,hm,h⟩
  exact ⟨opposite x,(proj_opposite _ hx).trans e,by rw [size_opposite];exact hm,
    (sign x (by omega)).mpr h⟩

end Pollock.Hurwitz
