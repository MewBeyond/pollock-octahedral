module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

public import Pollock.Gram.Factors

/-! The only exceptional sign case has hk congruent to 7 modulo 8. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
open jacobiSym

variable {g h k e p : ℕ}

structure OddPart (g h e k : ℕ) : Prop where
  split : Split g h (e*k)
  small : e=1 ∨ e=2
  odd : Odd k

def delta (g h k : ℕ) : ℤ := jacobiSym (22*g) h * jacobiSym (-(g:ℤ)) k

theorem OddPart.cop (u : OddPart g h e k) : Nat.Coprime k g ∧ Nat.Coprime k h :=
  Nat.coprime_mul_iff_right.mp (Nat.Coprime.of_dvd_left (dvd_mul_left k e) u.split.cop)

theorem OddPart.sign (u : OddPart g h e k) : delta g h k = 1 ∨ delta g h k = -1 := by
  have a : Int.gcd (22*g:ℤ) h = 1 := by
    rw [← show ((22*g:ℕ):ℤ) = 22*g by push_cast;rfl,Int.gcd_natCast_natCast]
    exact u.split.part.facts.2.2.2.2.2.1
  have b : Int.gcd (-(g:ℤ)) k = 1 := by
    rw [Int.gcd_eq_natAbs,Int.natAbs_neg,Int.natAbs_natCast,Int.natAbs_natCast]
    exact u.cop.1.symm
  unfold delta
  rcases eq_one_or_neg_one a with x|x <;> rcases eq_one_or_neg_one b with y|y <;>
    rw [x,y] <;> decide

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem NS.symbol {a : ℤ} (hp : p=3 ∨ p=5) (u : NS p a) : jacobiSym a p = -1 := by
  rw [mod_left]
  rcases u with ⟨_,v|⟨w,v⟩⟩|t
  · rw [v]
    rcases hp with rfl|rfl
    · rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
      unfold IsSquare;decide
    · rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
      unfold IsSquare;decide
  · have : p=5 := by omega
    rw [this] at v ⊢
    rw [v,ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
    unfold IsSquare;decide
  · omega

theorem OddPart.exception (u : OddPart g h 1 k) (z : h*k%8 = 7) : delta g h k = 1 := by
  have ns : ¬(g*h=1 ∨ g*h=15 ∨ g*h=21) := by
    intro a
    have t := u.split.two a
    rw [one_mul] at t
    exact t z
  have ok := u.odd
  unfold delta
  rcases u.split.part.prime_case ns with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have a : jacobiSym 22 3 = 1 := (mod_left' (by decide : (22:ℤ)%((3:ℕ):ℤ) = 1%((3:ℕ):ℤ))).trans
      (one_left 3)
    rw [Nat.cast_one,mul_one,a,at_neg_one ok,ZMod.χ₄_nat_one_mod_four (by omega),mul_one]
  · have a : jacobiSym 22 5 = -1 := NS.symbol (by decide) (by decide)
    rw [Nat.cast_one,mul_one,a,at_neg_one ok,ZMod.χ₄_nat_three_mod_four (by omega)]
    decide
  · have a : NS ((3:ℕ):ℤ) (-(k:ℤ)) := by
      simpa using u.split.odd 3 (by decide) (by decide)
    have b := NS.symbol (p:=3) (by decide) a
    rw [jacobiSym.neg _ (Nat.odd_iff.mpr (by decide : (3:ℕ)%2=1)),
      ZMod.χ₄_nat_three_mod_four (by decide)] at b
    rw [one_right,one_mul,jacobiSym.neg _ ok,ZMod.χ₄_nat_three_mod_four (by omega),
      quadratic_reciprocity_three_mod_four (by decide) (by omega)]
    linarith
  · have a : NS ((5:ℕ):ℤ) (-(k:ℤ)) := by
      simpa using u.split.odd 5 (by decide) (by decide)
    have b := NS.symbol (p:=5) (by decide) a
    rw [jacobiSym.neg _ (Nat.odd_iff.mpr (by decide : (5:ℕ)%2=1)),
      ZMod.χ₄_nat_one_mod_four (by decide)] at b
    rw [one_right,one_mul,jacobiSym.neg _ ok,ZMod.χ₄_nat_three_mod_four (by omega),
      quadratic_reciprocity_one_mod_four (by decide) ok]
    linarith

end Pollock.Gram
