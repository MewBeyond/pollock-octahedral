module

public import Pollock.Orbit.Classes

/-! Integral starting vectors on the required residue lines.
    At odd places we lift a coordinate congruent to one. At two it
    suffices to permute the coordinates of the three-square seed. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit.Alignment
open Pollock.Lattice

variable {p m : ℕ} [Fact p.Prime]

theorem root_one (ho : p%2=1) (u : ℤ_[p]) (hu : PadicInt.toZMod u=1) :
    ∃ a : ℤ_[p], a^2 = u ∧ PadicInt.toZMod a = 1 := by
  obtain ⟨a,ha⟩ := lift_sq ho 1 u (by simp) 1 one_ne_zero (by simp [hu])
  rw [one_mul] at ha
  have h : (PadicInt.toZMod a)^2 = (1:ZMod p)^2 := by rw [← map_pow,ha,hu,one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact ⟨a,ha,e⟩
  exact ⟨-a,by simpa,by rw [map_neg,e,neg_neg]⟩

def representative (x : ZMod p) : ℤ_[p] := x.val

theorem residue (x : ZMod p) : PadicInt.toZMod (representative x) = x := by
  rw [representative,map_natCast,ZMod.natCast_zmod_val]

theorem lift_first (ho : p%2=1) (u : ℤ_[p]) (hu : PadicInt.toZMod u=0)
    (v : V (ZMod p)) (h : sqn v=0) (hx : v.x=1) :
    ∃ y : V ℤ_[p], sqn y = u ∧ modp y = v := by
  let b := representative v.y
  let c := representative v.z
  have e : PadicInt.toZMod (u-b^2-c^2) = 1 := by
    simp only [b,c,map_sub,map_pow,residue,hu]
    rw [sqn,hx,one_pow] at h
    linear_combination -h
  obtain ⟨a,ha,h1⟩ := root_one ho _ e
  refine ⟨⟨a,b,c⟩,?_,?_⟩
  · simp only [sqn]
    linear_combination ha
  apply extV <;> simp [modp,b,c,h1,residue,hx]

theorem lift_line (ho : p%2=1) (hp : p ∣ 7410) (u : ℤ_[p]) (hu : PadicInt.toZMod u=0) :
    ∃ y : V ℤ_[p], sqn y = u ∧ modp y = lineVector p := by
  obtain ⟨hc,h,_⟩ := direction hp
  by_cases eq : p=5
  · let v := lineVector p
    have h' : sqn (⟨v.y,v.x,v.z⟩ : V (ZMod p)) = 0 := by
      simp only [sqn,v] at h ⊢
      linear_combination h
    obtain ⟨y,hy,e⟩ := lift_first ho u hu ⟨v.y,v.x,v.z⟩ h' (by simpa [v,coord,eq] using hc)
    refine ⟨⟨y.y,y.x,y.z⟩,?_,?_⟩
    · simp only [sqn] at *
      linear_combination hy
    have hz := congrArg V.z e
    exact extV (congrArg V.y e) (congrArg V.x e) hz
  exact lift_first ho u hu _ h (by simpa [coord,eq] using hc)

theorem at_two (v : V ℤ_[2]) (h : PadicInt.toZMod (sqn v) = 0) :
    ∃ y : V ℤ_[2], sqn y = sqn v ∧ inLine 2 (modp y) := by
  have test : ∀ x y z : ZMod 2, x^2+y^2+z^2 = 0 →
      (x=y ∧ z=0) ∨ (y=z ∧ x=0) ∨ (z=x ∧ y=0) := by decide +kernel
  have good (u : V ℤ_[2]) (e : (modp u).x=(modp u).y ∧ (modp u).z=0) :
      inLine 2 (modp u) := by
    refine ⟨(modp u).x,?_⟩
    apply extV <;> simp only [lineVector,scale,mul_one,mul_zero,e.1,e.2]
  simp only [sqn,map_add,map_pow] at h
  rcases test _ _ _ h with e|e|e
  · exact ⟨v,rfl,good _ e⟩
  · exact ⟨⟨v.y,v.z,v.x⟩,by simp only [sqn];ring,good _ e⟩
  exact ⟨⟨v.z,v.x,v.y⟩,by simp only [sqn];ring,good _ e⟩

theorem target (hm : m ∣ 7410) (hp : p ∣ m) (v : V ℤ_[p])
    (h : PadicInt.toZMod (sqn v) = 0) :
    ∃ y : V ℤ_[p], sqn y = sqn v ∧ Local m y := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl|ho
  · obtain ⟨y,e,g⟩ := at_two v h
    exact ⟨y,e,fun _ => g⟩
  obtain ⟨y,e,g⟩ := lift_line ho (hp.trans hm) _ h
  exact ⟨y,e,fun _ => ⟨1,by rw [g,scaling_one]⟩⟩

end Pollock.Orbit.Alignment
