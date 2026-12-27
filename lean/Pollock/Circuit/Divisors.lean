module

public import Pollock.Circuit.Local

/-! Regroup the four local divisibilities as the coordinate divisors
    in the norm enumeration. -/
@[expose] public section
noncomputable section
namespace Pollock.Circuit
open Hurwitz Edges Pollock.Lattice

variable {A k : ℕ}

theorem odd_level_two (ha : A ∣ 3705) : Nat.Coprime 2 A :=
  (by decide : Nat.Coprime 2 3705).of_dvd_right ha

theorem gcd_trace (ha : A ∣ 3705) (hk : k ∣ 2*A) : k/k.gcd 2 = k.gcd A := by
  have e := (odd_level_two ha).gcd_mul k
  rw [Nat.gcd_eq_left hk] at e
  exact Nat.div_eq_of_eq_mul_right (Nat.gcd_pos_of_pos_right _ (by decide : 0 < 2)) e

theorem by_place (ha : A ∣ 3705) {m : ℕ} (hm : m ∣ A) (a : ℤ) :
    (m:ℤ) ∣ a ↔ ∀ v : Place, v.p ∣ A → v.p ∣ m → (v.p:ℤ) ∣ a := by
  simp only [Int.ofNat_dvd_left]
  constructor
  · exact fun h _ _ e => e.trans h
  intro h
  have sfm := Squarefree.squarefree_of_dvd (hm.trans ha) (by decide +kernel : Squarefree (3705:ℕ))
  apply prime_test sfm
  intro p pr d
  have hp := d.trans hm
  have ho := pr.eq_two_or_odd.resolve_left fun he =>
    (by decide : ¬2 ∣ 3705) (he ▸ hp.trans ha)
  exact h ⟨p,pr,ho⟩ hp d

theorem trace_test (ha : A ∣ 3705) (hk : k ∣ 2*A) (t : ℤ) :
    ((k/k.gcd 2:ℕ):ℤ) ∣ t ↔ ∀ v : Place, v.p ∣ A → v.p ∣ k → (v.p:ℤ) ∣ t := by
  rw [gcd_trace ha hk,by_place ha (Nat.gcd_dvd_right k A)]
  simp only [Nat.dvd_gcd_iff]
  exact ⟨fun h p a b => h p a ⟨b,a⟩,fun h p a b => h p a b.1⟩

structure Factors (m b : ℕ) : Prop where
  cp : m.Coprime b
  odd : b.Coprime 2
  cover : 3705 ∣ m*b

theorem factors_i : Factors 494 15 := ⟨by decide,by decide,by decide⟩
theorem factors_j : Factors 390 19 := ⟨by decide,by decide,by decide⟩
theorem factors_k : Factors 285 13 := ⟨by decide,by decide,by decide⟩

theorem dot_test (ha : A ∣ 3705) (hk : k ∣ 2*A) (z : ℤ) {m b : ℕ} (e : Factors m b) :
    ((A.gcd m * k.gcd b:ℕ):ℤ) ∣ z ↔
    ∀ v : Place, v.p ∣ A → v.p ∣ m ∨ v.p ∣ k → (v.p:ℤ) ∣ z := by
  have hf : k.gcd b ∣ A := (e.odd.of_dvd_left (Nat.gcd_dvd_right k b)).dvd_of_dvd_mul_left
    ((Nat.gcd_dvd_left _ _).trans hk)
  have hm : A.gcd m * k.gcd b ∣ A :=
    (e.cp.of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)).mul_dvd_of_dvd_of_dvd
      (Nat.gcd_dvd_left _ _) hf
  rw [by_place ha hm]
  have eq (v : Place) (d : v.p ∣ A) :
      v.p ∣ A.gcd m*k.gcd b ↔ v.p ∣ m ∨ v.p ∣ k := by
    rw [v.prime.dvd_mul,Nat.dvd_gcd_iff,Nat.dvd_gcd_iff]
    have t := v.prime.dvd_mul.mp (d.trans (ha.trans e.cover))
    tauto
  exact ⟨fun h v d w => h v d ((eq v d).mpr w),fun h v d w => h v d ((eq v d).mp w)⟩

def constraints (A k : ℕ) (q : Element) :=
  ((k/k.gcd 2:ℕ):ℤ) ∣ tr q ∧
  ((A.gcd 494 * k.gcd 15:ℕ):ℤ) ∣ di (vector q) ∧
  ((A.gcd 390 * k.gcd 19:ℕ):ℤ) ∣ dj (vector q) ∧
  ((A.gcd 285 * k.gcd 13:ℕ):ℤ) ∣ dk (vector q)

theorem all_checks (ha : A ∣ 3705) (hk : k ∣ 2*A) (q : Element) :
    constraints A k q ↔ ∀ v : Place, v.p ∣ A → checks k q v := by
  rw [constraints,trace_test ha hk,dot_test ha hk _ factors_i,dot_test ha hk _ factors_j,
    dot_test ha hk _ factors_k]
  constructor
  · rintro ⟨t,i,j,l⟩ v hv
    unfold checks
    split
    next h => exact ⟨t v hv h,i v hv (.inr h),j v hv (.inr h),l v hv (.inr h)⟩
    exact ⟨fun e => i v hv (.inl e),fun e => j v hv (.inl e),fun e => l v hv (.inl e)⟩
  intro h
  refine ⟨?_,?_,?_,?_⟩ <;> intro v hv e <;> have a := h v hv <;> unfold checks at a <;>
    split at a <;> tauto

end Pollock.Circuit
