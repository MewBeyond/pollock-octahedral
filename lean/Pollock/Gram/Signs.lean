module

public import Pollock.Gram.Jacobi

/-! Selecting the auxiliary prime class and its multiplier by quadratic reciprocity. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
open jacobiSym

variable {g h k e p t : ℕ}

theorem OddPart.symbol (u : OddPart g h e k)
    (t₀ : t = 1 ∨ t = 2)
    (a : (t:ℤ)*p ≡ -(g:ℤ) [ZMOD (k:ℤ)])
    (b : (t:ℤ)*p ≡ 22*g [ZMOD (h:ℤ)]) :
    jacobiSym p (h*k) = jacobiSym t (h*k) * delta g h k := by
  have oh := u.split.part.facts.2.2.2.1
  have hz := oh.mul u.odd
  have jt : jacobiSym t (h*k) ^ 2 = 1 := by
    apply sq_one
    rw [Int.gcd_natCast_natCast]
    rcases t₀ with rfl|rfl
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_two_left.mpr hz
  have r : jacobiSym t (h*k) * jacobiSym p (h*k) = delta g h k := by
    have nz : k ≠ 0 := by have := Nat.odd_iff.mp u.odd;omega
    rw [← mul_left,mul_right' _ u.split.part.facts.2.1.ne' nz,
      mod_left' b,mod_left' a]
    rfl
  rw [← r,← mul_assoc,← sq,jt,one_mul]

def Selects (g h e k t a : ℕ) : Prop :=
  (t=1 ∨ t=2 ∧ e=1) ∧ (a=1 ∨ a=3 ∨ a=5) ∧
  ∀ p : ℕ, p%8=a →
    jacobiSym p (h*k) = jacobiSym t (h*k) * delta g h k →
    jacobiSym (-((h:ℤ)*(e*k))) p = 1

theorem main_law (hz : Odd (h*k)) (hp : Odd p) (hq : p%4=1 ∨ (h*k)%4=1) :
    jacobiSym (-((h:ℤ)*(e*k))) p =
    ZMod.χ₄ p * (jacobiSym e p * jacobiSym p (h*k)) := by
  rw [show (h:ℤ)*(e*k) = (e:ℤ)*((h*k:ℕ):ℤ) by push_cast;ring,
    jacobiSym.neg _ hp,mul_left]
  rcases hq with a|a
  · rw [quadratic_reciprocity_one_mod_four' hz a]
  · rw [quadratic_reciprocity_one_mod_four a hp]

theorem OddPart.choose (u : OddPart g h e k) : ∃ t a, Selects g h e k t a := by
  have hz := u.split.part.facts.2.2.2.1.mul u.odd
  have h2 : (h*k)%2 = 1 := Nat.odd_iff.mp hz
  rcases u.sign with s|s
  · refine ⟨1,1,Or.inl rfl,Or.inl rfl,?_⟩
    intro p hp j
    have op : Odd p := Nat.odd_iff.mpr (by omega)
    have p4 : p%4=1 := by omega
    have b : jacobiSym e p = 1 := by
      rcases u.small with rfl|rfl
      · rw [Nat.cast_one,one_left]
      · rw [Nat.cast_ofNat,at_two op,ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hp,show p%2=1 by omega]
    rw [main_law hz op (Or.inl p4),ZMod.χ₄_nat_one_mod_four p4,j,b,s,Nat.cast_one,one_left]
    decide
  rcases u.small with rfl|rfl
  · by_cases w : h*k%4=1
    · refine ⟨1,3,Or.inl rfl,Or.inr (Or.inl rfl),?_⟩
      intro p hp j
      have op : Odd p := Nat.odd_iff.mpr (by omega)
      rw [main_law hz op (Or.inr w),ZMod.χ₄_nat_three_mod_four (by omega),j,s,
        Nat.cast_one,one_left,one_left]
      decide
    have ne : h*k%8 ≠ 7 := fun v => by have := u.exception v;omega
    have w3 : h*k%8 = 3 := by omega
    refine ⟨2,1,Or.inr ⟨rfl,rfl⟩,Or.inl rfl,?_⟩
    intro p hp j
    have op : Odd p := Nat.odd_iff.mpr (by omega)
    have p4 : p%4=1 := by omega
    rw [main_law hz op (Or.inl p4),ZMod.χ₄_nat_one_mod_four p4,j,s,
      Nat.cast_one,one_left,Nat.cast_ofNat,at_two hz,ZMod.χ₈_nat_eq_if_mod_eight,h2,w3]
    decide
  · refine ⟨1,5,Or.inl rfl,Or.inr (Or.inr rfl),?_⟩
    intro p hp j
    have op : Odd p := Nat.odd_iff.mpr (by omega)
    have p4 : p%4=1 := by omega
    rw [main_law hz op (Or.inl p4),ZMod.χ₄_nat_one_mod_four p4,j,s,
      Nat.cast_one,one_left,Nat.cast_ofNat,at_two op,ZMod.χ₈_nat_eq_if_mod_eight,
      show p%2=1 by omega,hp]
    decide

end Pollock.Gram
