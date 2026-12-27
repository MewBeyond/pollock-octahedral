module

public import Pollock.Switch.Branch
public import Pollock.Gram.Verified

/-! Elementary scalar congruences and integral inclusions between diagonal forms. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
open Gram

def D (b c : ℤ) : G := ⟨1,b,c,0,0,0⟩

theorem valD (b c : ℤ) (s : V) :
    (D b c).q s = s.a^2 + b*s.b^2 + c*s.c^2 := by simp [D,G.q]

variable {A : G} {b c n : ℤ}

theorem repD (x y z : ℤ) (h : x^2+b*y^2+c*z^2=n) : ∃ s, (D b c).q s=n :=
  ⟨⟨x,y,z⟩,by rw [valD];exact h⟩

theorem squareD (s : IsSquare n) (b c : ℤ) : ∃ v, (D b c).q v=n := by
  obtain ⟨k,rfl⟩ := s
  exact repD k 0 0 (by ring)

theorem via (r : Regular (D b c)) (M : Map3) (h : M.Check (D b c) A 1 1)
    (hn : 0 < n) (a : Local A n) : ∃ x y z : ℤ, x^2 + b*y^2 + c*z^2 = n := by
  obtain ⟨s,hs⟩ := r n hn (by simpa only [one_mul] using Map3.forward h a)
  rw [valD] at hs
  exact ⟨s.a,s.b,s.c,hs⟩

theorem shape {p : ℤ} (a : Local (D b c) n) (h : p ∈ ([2,3,5] : List ℤ)) (e : ℕ) :
    ∃ x y z : ℤ, (x^2+b*y^2+c*z^2)%(p^e)=n%(p^e) := by
  obtain ⟨s,v⟩ := a p h e
  rw [valD] at v
  exact ⟨s.a,s.b,s.c,v⟩

theorem sq8 (x : ℤ) :
    (x%2=1 ∧ x^2%8=1) ∨ (x%4=0 ∧ x^2%8=0) ∨ (x%4=2 ∧ x^2%8=4) := by
  have f : ∀ u : Fin 8, let t := (u.val:ℤ)
      (t%2=1 ∧ t^2%8=1) ∨ (t%4=0 ∧ t^2%8=0) ∨ (t%4=2 ∧ t^2%8=4) := by decide
  have a := res_eq (by decide : (0:ℤ) < 8) x
  have b := a.pow 2
  have c := f (res 8 (by decide) x)
  unfold Int.ModEq at a b
  dsimp only at c
  omega

theorem sq3 (x : ℤ) : (x%3=0 ∧ x^2%3=0) ∨ (x%3≠0 ∧ x^2%3=1) := by
  have f : ∀ u : Fin 3, let t := (u.val:ℤ)
      (t%3=0 ∧ t^2%3=0) ∨ (t%3≠0 ∧ t^2%3=1) := by decide
  have a := res_eq (by decide : (0:ℤ) < 3) x
  have b := a.pow 2
  have c := f (res 3 (by decide) x)
  unfold Int.ModEq at a b
  dsimp only at c
  omega

theorem sq5 (x : ℤ) :
    (x%5=0 ∧ x^2%5=0) ∨ x^2%5=1 ∨ x^2%5=4 := by
  have f : ∀ u : Fin 5, let t := (u.val:ℤ)
      (t%5=0 ∧ t^2%5=0) ∨ t^2%5=1 ∨ t^2%5=4 := by decide
  have a := res_eq (by decide : (0:ℤ) < 5) x
  have b := a.pow 2
  have c := f (res 5 (by decide) x)
  unfold Int.ModEq at a b
  dsimp only at c
  omega

end Pollock.Switch
