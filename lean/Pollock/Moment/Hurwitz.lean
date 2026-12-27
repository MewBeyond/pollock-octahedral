module

public import Pollock.Moment.Enumeration
public import Pollock.Lattice

/-! The parity filter gives a bijection with doubled integral Hurwitz
    coordinates. This provides a cardinality interpretation of normCount. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment.Paths
open Pollock.Lattice

def parity (t : ℤ) (v : V ℤ) := 2 ∣ v.x-t ∧ 2 ∣ v.y-t ∧ 2 ∣ v.z-t

theorem coord (w t : ℤ) : (w-7410*t.natAbs)%14820 = 0 ↔
    ∃ u : ℤ, 2 ∣ u-t ∧ w = 7410*u := by
  constructor
  · intro h
    exact ⟨w/7410,by omega,by omega⟩
  · rintro ⟨u,h,rfl⟩
    omega

theorem parity_test (t x y z : ℤ) :
    latticeTest t.natAbs x y z = true ↔
      ∃ v : V ℤ, parity t v ∧ di v = x ∧ dj v = y ∧ dk v = z := by
  simp only [latticeTest,Bool.and_eq_true,beq_iff_eq,coord]
  constructor
  · rintro ⟨⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩,⟨w,hw,ew⟩⟩
    let a : V ℤ := ⟨u,v,w⟩
    have e : incl x y z = scale 7410 a := extV eu ev ew
    obtain ⟨h₁,h₂,h₃⟩ := inverse x y z
    rw [e] at h₁ h₂ h₃
    refine ⟨a,⟨hu,hv,hw⟩,?_,?_,?_⟩
    · simp only [di,scale] at h₁ ⊢
      omega
    · simp only [dj,scale] at h₂ ⊢
      omega
    · simp only [dk,scale] at h₃ ⊢
      omega
  · rintro ⟨v,⟨h₁,h₂,h₃⟩,rfl,rfl,rfl⟩
    have e := dual v
    exact ⟨⟨⟨v.x,h₁,congrArg V.x e⟩,⟨v.y,h₂,congrArg V.y e⟩⟩,⟨v.z,h₃,congrArg V.z e⟩⟩

def integral (o a b c m : ℕ) (t : ℤ) (v : V ℤ) : Prop :=
  (o:ℤ) ∣ t ∧ (a:ℤ) ∣ di v ∧ (b:ℤ) ∣ dj v ∧ (c:ℤ) ∣ dk v ∧
  t^2 + sqn v = m ∧ parity t v

abbrev Points (o a b c m : ℕ) := {x : ℤ × V ℤ // integral o a b c m x.1 x.2}

variable {o a b c : ℕ}

theorem norm_test (m : ℕ) (t : ℤ) (v : V ℤ) :
    7410*t.natAbs^2 + (15*(di v).natAbs^2 + (19*(dj v).natAbs^2 + 26*(dk v).natAbs^2)) =
      7410*m ↔ t^2 + sqn v = m := by
  rw [← Int.ofNat_inj]
  push_cast
  simp only [sq_abs]
  have h := dual_norm v
  omega

theorem point_test (ho : 0 < o) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (m : ℕ) (t x y z : ℤ) : (t,x,y,z) ∈ rows o a b c (7410*m) ↔
    ∃ v, integral o a b c m t v ∧ di v = x ∧ dj v = y ∧ dk v = z := by
  rw [rows_iff ho ha hb hc,parity_test]
  simp only [integral,Int.natCast_dvd]
  constructor
  · rintro ⟨ht,hx,hy,hz,he,v,h,rfl,rfl,rfl⟩
    exact ⟨v,⟨ht,hx,hy,hz,(norm_test m t v).mp he,h⟩,rfl,rfl,rfl⟩
  · rintro ⟨v,⟨ht,hx,hy,hz,he,h⟩,rfl,rfl,rfl⟩
    exact ⟨ht,hx,hy,hz,(norm_test m t v).mpr he,v,h,rfl,rfl,rfl⟩

theorem unique_vector (v w : V ℤ) (h₁ : di v = di w) (h₂ : dj v = dj w) (h₃ : dk v = dk w) :
    v = w := by
  have h := dual v
  rw [h₁,h₂,h₃,dual] at h
  apply extV
  · exact (mul_left_cancel₀ (by decide : (7410:ℤ) ≠ 0) (congrArg V.x h)).symm
  · exact (mul_left_cancel₀ (by decide : (7410:ℤ) ≠ 0) (congrArg V.y h)).symm
  · exact (mul_left_cancel₀ (by decide : (7410:ℤ) ≠ 0) (congrArg V.z h)).symm

def coordEquiv (ho : 0 < o) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (m : ℕ) :
    Points o a b c m ≃ ↥(rows o a b c (7410*m)).toFinset := by
  let f : Points o a b c m → ↥(rows o a b c (7410*m)).toFinset := fun ⟨⟨t,v⟩,h⟩ =>
    ⟨(t,di v,dj v,dk v),List.mem_toFinset.mpr ((point_test ho ha hb hc m _ _ _ _).mpr
      ⟨v,h,rfl,rfl,rfl⟩)⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨⟨t,v⟩,h⟩ ⟨⟨u,w⟩,e⟩ hf
    have he : (t,di v,dj v,dk v) = (u,di w,dj w,dk w) := congrArg Subtype.val hf
    simp only [Prod.mk.injEq] at he
    exact Subtype.ext (Prod.ext he.1 (unique_vector v w he.2.1 he.2.2.1 he.2.2.2))
  · rintro ⟨⟨t,x,y,z⟩,h⟩
    obtain ⟨v,hv,rfl,rfl,rfl⟩ := (point_test ho ha hb hc m _ _ _ _).mp (List.mem_toFinset.mp h)
    exact ⟨⟨⟨t,v⟩,hv⟩,rfl⟩

theorem card_rows (ho : 0 < o) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (m : ℕ) :
    Nat.card (Points o a b c m) = (rows o a b c (7410*m)).length := by
  rw [Nat.card_congr (coordEquiv ho ha hb hc m),Nat.card_eq_fintype_card,
    Fintype.card_coe,List.toFinset_card_of_nodup (rows_distinct ho ha hb hc _)]

end Pollock.Moment.Paths
