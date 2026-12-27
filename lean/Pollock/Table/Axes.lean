module

public import Pollock.Gram.Base
public import Pollock.Gram.Matrix

/-! The determinant 21 case and its coordinate sublattices. -/
@[expose] public section
noncomputable section
namespace Pollock.Table
open Gram

def Fits (A : G) (n : ℤ) := ∀ p ∈ ([2,3,7] : List ℤ), Approx A p n

def Holds (A : G) := ∀ n : ℤ, 0 < n → Fits A n → ∃ v, A.q v = n

variable {A : G} {n k c : ℤ}

theorem principal : Holds ⟨1,1,21,0,0,0⟩ := by
  intro n hn H
  have c : Conditions 21 n := by
    intro p r
    have hp : p ∈ ([2,3,7] : List ℤ) := by
      simp
      rcases r.prime with rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd r (by decide)
      · exact Or.inr (Or.inr rfl)
    exact H p hp
  have e : (n.toNat:ℤ) = n := by omega
  rw [← e] at c ⊢
  exact regular_core (d:=21) (by decide) (by omega) c

theorem sq7 (x : ℤ) :
    (x%7=0 ∧ x^2%7=0) ∨ x^2%7=1 ∨ x^2%7=2 ∨ x^2%7=4 := by
  have test : ∀ u : Fin 7, let t := (u.val:ℤ)
      (t%7=0 ∧ t^2%7=0) ∨ t^2%7=1 ∨ t^2%7=2 ∨ t^2%7=4 := by decide
  have a := res_eq (by decide : (0:ℤ) < 7) x
  have b := a.pow 2
  have e := test (res 7 (by decide) x)
  unfold Int.ModEq at a b
  dsimp only at e
  omega

theorem divides {x y : ℤ} (hk : k=1 ∨ k=3 ∨ k=7 ∨ k=21) (h : k ∣ x^2+y^2) :
    k ∣ x ∧ k ∣ y := by
  have test : ∀ i j : Fin k.toNat,
      k ∣ (i.val:ℤ)^2+(j.val:ℤ)^2 → k ∣ (i.val:ℤ) ∧ k ∣ (j.val:ℤ) := by
    rcases hk with rfl|rfl|rfl|rfl <;> decide +kernel
  have pk : 0 < k := by omega
  have hx := res_eq pk x
  have hy := res_eq pk y
  have dvd := ((hx.pow 2).add (hy.pow 2)).dvd
  have ans := test _ _ ((dvd_sub_left h).mp dvd)
  simp only [Int.dvd_iff_emod_eq_zero,show x%k = _ from hx,show y%k = _ from hy]
  simpa only [Int.dvd_iff_emod_eq_zero] using ans

theorem axes (hk : k=1 ∨ k=3 ∨ k=7 ∨ k=21) (hc : k*c=21)
    (E : Map3) (he : E.Check ⟨1,1,21,0,0,0⟩ A 1 k)
    (hn : 0 < n) (loc : Fits A n) :
    ∃ x y z : ℤ, k*x^2+k*y^2+c*z^2 = n := by
  have pk : 0 < k := by omega
  have sub : Fits ⟨1,1,21,0,0,0⟩ (k*n) := by
    intro p hp i
    obtain ⟨s,h⟩ := loc p hp i
    have t := E.correct he s
    rw [one_mul] at t
    exact ⟨E.run s,by rw [t];exact h.mul_left _⟩
  obtain ⟨⟨x,y,z⟩,rep⟩ := principal _ (mul_pos pk hn) sub
  simp only [G.q,one_mul,zero_mul,mul_zero,add_zero] at rep
  rw [← hc] at rep
  have dv : k ∣ x^2 + y^2 := (dvd_add_left ((dvd_mul_right k c).mul_right (z^2))).mp
    (by rw [rep];exact dvd_mul_right _ _)
  obtain ⟨⟨a,rfl⟩,b,rfl⟩ := divides hk dv
  refine ⟨a,b,z,mul_left_cancel₀ pk.ne' ?_⟩
  linear_combination rep

end Pollock.Table
