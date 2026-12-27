module

public import Pollock.Hurwitz.Rotations
public import Pollock.Orbit.Hermite
public import Mathlib.Data.ZMod.QuotientRing

/-! Matrix conditions at the odd places. The determinant k of a chart
    need not be squarefree. -/
@[expose] public section
noncomputable section
namespace Pollock.Hurwitz
open Orbit.Split

structure Place where
  p : ℕ
  prime : p.Prime
  odd : p%2 = 1

instance (v : Place) : Fact v.p.Prime := ⟨v.prime⟩

abbrev Base := ∀ v : Place, Data ℤ_[v.p]

def standard : Base := fun v => Classical.choice (exists_at v.odd)

structure Chart where
  k : ℕ
  pos : 0 < k
  odd : k%2 = 1
  A : ∀ v : Place, M ℤ_[v.p]
  determinant : ∀ v, (A v).det = (k:ℤ_[v.p])

def origin : Chart := ⟨1,by decide,by decide,fun _ => 1,by simp⟩

def At (D : Base) (x : H) (c : Chart) : Prop :=
  ∀ v : Place, ∃ (u : ℤ_[v.p]) (B : M ℤ_[v.p]), IsUnit B.det ∧
    image (D v) x = u • (c.A v * B)

section Naturality
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

def reduce (D : Data R) : Data S :=
  ⟨f D.a,f D.b,f D.t,by simpa using congrArg f D.relation,by simpa [map_ofNat] using congrArg f D.half⟩

theorem change_ring (D : Data R) (x : H) :
    f.mapMatrix (image D x) = image (reduce f D) x := by
  ext i j
  change f (image D x i j) = _
  fin_cases i <;> fin_cases j <;> simp [image,block,eval,Data.block,reduce]

theorem image_injective (D : Data R) (x : H) (h : image D x = 0) :
    (x.a:R) = 0 ∧ (x.b:R) = 0 ∧ (x.c:R) = 0 ∧ (x.d:R) = 0 := by
  let w := eval D.t x
  have h₀ : D.scalar (image D x) = w.re := D.scale_scalar _ _
  have h₁ : D.vector (image D x) = ⟨w.imI,w.imJ,w.imK⟩ := D.scale_vector _ _
  rw [h] at h₀ h₁
  have h₂ := congrArg Lattice.V.x h₁
  have h₃ := congrArg Lattice.V.y h₁
  have h₄ := congrArg Lattice.V.z h₁
  simp [Data.scalar,Data.vector,w,eval] at h₀ h₂ h₃ h₄
  have hd : (x.d:R) = 0 := by
    rw [← one_mul (x.d:R),← D.half,mul_assoc,← h₄,mul_zero]
  simp [hd] at h₀ h₂ h₃
  exact ⟨h₀.symm,h₂.symm,h₃.symm,hd⟩

end Naturality

namespace Chart
variable (c : Chart)

abbrev P := (c.k^2).primeFactors

def place (i : c.P) : Place where
  p := i.val
  prime := Nat.prime_of_mem_primeFactors i.property
  odd := by
    have pr := Nat.prime_of_mem_primeFactors i.property
    refine pr.eq_two_or_odd.resolve_left ?_
    intro he
    have d := pr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors i.property)
    rw [he] at d
    have := c.odd
    omega

def e (i : c.P) := (c.k^2).factorization i.val

def res (i : c.P) : ℤ_[(c.place i).p] →+* ZMod (i.val^c.e i) :=
  PadicInt.toZModPow _

theorem covers (i : c.P) :
    (c.k:ℤ_[(c.place i).p]) ∣ ((c.place i).p:ℤ_[(c.place i).p])^c.e i := by
  let v := c.place i
  have hz : (c.k:ℤ_[v.p]) ≠ 0 := Nat.cast_ne_zero.mpr c.pos.ne'
  let a := (c.k:ℤ_[v.p]).valuation
  let u := PadicInt.unitCoeff hz
  have h : (c.k:ℤ_[v.p]) = u*(v.p:ℤ_[v.p])^a := PadicInt.unitCoeff_spec hz
  have h₁ : v.p^a ∣ c.k := Orbit.Hermite.natural (by rw [h];exact dvd_mul_left ..)
  have h₂ : a ≤ c.e i := (v.prime.pow_dvd_iff_le_factorization (pow_ne_zero 2 c.pos.ne')).mp
    (dvd_trans h₁ (dvd_pow_self _ (by decide : 2 ≠ 0)))
  apply dvd_trans _ (pow_dvd_pow _ h₂)
  change (c.k:ℤ_[v.p]) ∣ (v.p:ℤ_[v.p])^a
  rw [h]
  exact ⟨↑u⁻¹,by rw [mul_comm (u:ℤ_[v.p]),mul_assoc,Units.mul_inv, mul_one]⟩

end Chart
end Pollock.Hurwitz
