module

public import Pollock.Switch.Basic

/-! A Jacobi nonresidue for every odd nonsquare conductor. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
open Gram

theorem nonresidue {n : ℕ} (hn : Odd n) (ns : ¬ IsSquare n) :
    ∃ a : ℤ, IsCoprime a n ∧ jacobiSym a n = -1 := by
  rw [Nat.isSquare_iff_even_factorization] at ns
  push Not at ns
  obtain ⟨p,hp,h⟩ := ns
  have pn : n ≠ 0 := by have := Nat.odd_iff.mp hn;omega
  have ne : p ≠ 2 := by
    rintro rfl
    have e := Nat.factorization_eq_zero_of_not_dvd
      (show ¬ 2 ∣ n by have := Nat.odd_iff.mp hn;omega)
    rw [e] at h
    exact Nat.not_even_iff_odd.mpr h Even.zero
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,hb⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n];exact ne)
  have j : jacobiSym (b.val:ℤ) p = -1 := by
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
    simpa using hb
  let m := n / p^n.factorization p
  have co : p.Coprime m := Nat.coprime_ordCompl hp pn
  obtain ⟨a,ha,ga⟩ := join_mod co.isCoprime (b.val:ℤ) 1
  have j₁ := (jacobiSym.mod_left' ha).trans j
  have j₂ := (jacobiSym.mod_left' ga).trans (jacobiSym.one_left m)
  have e : p^n.factorization p * m = n := Nat.ordProj_mul_ordCompl_eq_self _ _
  have js : jacobiSym a n = -1 := by
    conv => lhs;arg 2;rw [← e]
    rw [jacobiSym.mul_right' a (Nat.ordProj_pos n p).ne' (Nat.ordCompl_pos p pn).ne',
      jacobiSym.pow_right,j₁,j₂,mul_one,h.neg_one_pow]
  refine ⟨a,?_,js⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra v
  have f := jacobiSym.eq_zero_iff.mpr ⟨pn,v⟩
  omega

theorem progress {n d : ℕ} (hn : Odd n) (ns : ¬ IsSquare n)
    (co : n.Coprime d) (hd : 0 < d) {r : ℕ} (hr : r.Coprime d) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ p%d = r%d ∧ jacobiSym p n = -1 := by
  obtain ⟨a,c,j⟩ := nonresidue hn ns
  obtain ⟨b,hb,gb⟩ := join_mod co.isCoprime a r
  have ub : IsCoprime b ((n*d:ℕ):ℤ) := by
    rw [Nat.cast_mul]
    exact (unit_mod (by rw [one_mul];exact hb : 1*b ≡ a [ZMOD (n:ℤ)]) c).mul_right
      (unit_mod (by rw [one_mul];exact gb : 1*b ≡ r [ZMOD (d:ℤ)]) hr.isCoprime)
  have pn : 0 < n := by have := Nat.odd_iff.mp hn;omega
  obtain ⟨p,hp,pr,eq⟩ := Nat.forall_exists_prime_gt_and_zmodEq B (by positivity) ub
  rw [Nat.cast_mul] at eq
  have e := (eq.of_dvd (dvd_mul_left _ _)).trans gb
  have f := (eq.of_dvd (dvd_mul_right _ _)).trans hb
  unfold Int.ModEq at e
  exact ⟨p,pr,hp,by exact_mod_cast e,(jacobiSym.mod_left' f).trans j⟩

end Pollock.Switch
