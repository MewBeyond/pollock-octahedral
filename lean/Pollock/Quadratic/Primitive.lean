module

public import Pollock.Quadratic.Symbol
public import Mathlib.Data.Nat.Squarefree

/-! Primitivity at every prime of the discriminant. The dyadic
    witness is 1 + 2d, for both d = 1 and d = 2 modulo four. -/
@[expose] public section
noncomputable section
namespace Pollock.Kronecker
open ZMod

variable {p d n : ℕ}

theorem jacobi_one {n b : ℕ} (h : b ≡ 1 [MOD n]) : jacobiSym (b:ℤ) n = 1 := by
  have e : (b:ℤ) ≡ (1:ℤ) [ZMOD (n:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    simpa using h.dvd
  rw [jacobiSym.mod_left' e,jacobiSym.one_left]

theorem test_two (h : d%4 = 1 ∨ d%4 = 2) : jacobiSym (-(d:ℤ)) (1+2*d) = -1 := by
  have ho : Odd (1+2*d) := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ ho,χ₄_nat_eq_if_mod_four]
  rcases h with h|h
  · have hm : 1+2*d ≡ 1 [MOD d] := by
      simp
    rw [jacobiSym.quadratic_reciprocity_one_mod_four h ho,jacobi_one hm]
    split_ifs <;> omega
  obtain ⟨a,rfl⟩ : ∃ a, d=2*a := ⟨d/2,by omega⟩
  have ha : Odd a := Nat.odd_iff.mpr (by omega)
  have hm : 1+2*(2*a) ≡ 1 [MOD a] := by
    simp [← mul_assoc]
  rw [Nat.cast_mul,Nat.cast_two,jacobiSym.mul_left,jacobiSym.at_two ho,
    χ₈_nat_eq_if_mod_eight,jacobiSym.quadratic_reciprocity_one_mod_four' ha (by omega),
    jacobi_one hm]
  split_ifs <;> omega

theorem nonresidue (pr : p.Prime) (h : p ≠ 2) :
    ∃ k : ℕ, jacobiSym (k:ℤ) p = -1 := by
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one
    (show ringChar (ZMod p) ≠ 2 by rw [ringChar_zmod_n]; exact h)
  refine ⟨a.val,?_⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  simpa only [legendreSym,Int.cast_natCast,natCast_zmod_val] using ha

theorem test_odd {a : ℕ} (pr : p.Prime) (hp : p ≠ 2) (co : p.Coprime a) :
    ∃ b : ℕ, b ≡ 1 [MOD 4*a] ∧ jacobiSym (-(↑(p*a:ℕ):ℤ)) b = -1 := by
  have ho := pr.odd_of_ne_two hp
  have h₄ : p.Coprime 4 := (Nat.coprime_two_right.mpr ho).pow_right 2
  obtain ⟨k,hk⟩ := nonresidue pr hp
  obtain ⟨b,hb,hc⟩ := Nat.chineseRemainder ((h₄.mul_right co).symm) 1 k
  have hf : b%4 = 1 := hb.of_dvd (dvd_mul_right 4 a)
  have he := Nat.odd_iff.mpr (show b%2=1 by omega)
  have e : jacobiSym (a:ℤ) b = 1 := by
    rw [jacobiSym.mod_right' a he,hb,← jacobiSym.mod_right' a (by decide : Odd 1),
      jacobiSym.one_right]
  refine ⟨b,hb,?_⟩
  rw [jacobiSym.neg _ he,χ₄_nat_eq_if_mod_four,Nat.cast_mul,jacobiSym.mul_left,e,
    jacobiSym.quadratic_reciprocity_one_mod_four' ho hf,
    jacobiSym.mod_left' (show (b:ℤ) ≡ (k:ℤ) [ZMOD (p:ℤ)] from Int.modEq_iff_dvd.mpr hc.dvd),
    hk]
  split_ifs <;> omega

theorem witness (hd : Squarefree d) (hm : d%4=1 ∨ d%4=2) (pr : p.Prime)
    (hn : p*n ∣ 4*d) : ∃ b : ℕ, b ≡ 1 [MOD n] ∧ b.Coprime (4*d) ∧
      jacobiSym (-(d:ℤ)) b = -1 := by
  obtain ⟨b,ho,hb,hj⟩ : ∃ b : ℕ, Odd b ∧ b ≡ 1 [MOD n] ∧ jacobiSym (-(d:ℤ)) b = -1 := by
    by_cases hp : p=2
    · subst p
      have hh : n ∣ 2*d := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
        (by rwa [show 2*(2*d) = 4*d by ring])
      exact ⟨1+2*d,Nat.odd_iff.mpr (by omega),
        by simpa using (Nat.modEq_zero_iff_dvd.mpr hh).add_left 1,test_two hm⟩
    have h₄ : p.Coprime 4 := (Nat.coprime_two_right.mpr (pr.odd_of_ne_two hp)).pow_right 2
    have he := h₄.dvd_of_dvd_mul_left ((dvd_mul_right p n).trans hn)
    obtain ⟨a,rfl⟩ := he
    have ha : n ∣ 4*a := Nat.dvd_of_mul_dvd_mul_left pr.pos (by rwa [mul_left_comm])
    obtain ⟨b,hb,hj⟩ := test_odd pr hp (Nat.squarefree_mul_iff.mp hd).1
    have hf : b%4 = 1 := hb.of_dvd (dvd_mul_right 4 a)
    exact ⟨b,Nat.odd_iff.mpr (by omega),hb.of_dvd ha,hj⟩
  let _ : NeZero b := ⟨by have := Nat.odd_iff.mp ho;omega⟩
  have hc : Int.gcd (-(d:ℤ)) b = 1 := by
    by_contra hn
    have := jacobiSym.eq_zero_iff_not_coprime.mpr hn
    omega
  have hbd : d.Coprime b := by simpa [Int.gcd,Nat.Coprime] using hc
  exact ⟨b,hb,((Nat.coprime_two_right.mpr ho).pow_right 2).mul_right hbd.symm,hj⟩

theorem full (hd : 0 < d) (sf : Squarefree d) (hm : d%4=1 ∨ d%4=2) :
    (symbol hd).IsPrimitive := by
  obtain ⟨k,hk⟩ := modulus_dvd hd
  suffices k=1 by
    rw [this,mul_one] at hk
    exact hk.symm
  by_contra h
  obtain ⟨p,pr,hp⟩ := Nat.exists_prime_and_dvd h
  have he : p*modulus hd ∣ 4*d := by
    rw [hk,mul_comm p]
    exact Nat.mul_dvd_mul_left _ hp
  obtain ⟨b,hb,hc,hj⟩ := witness sf hm pr he
  have a := eval hd hc
  rw [show (b:ZMod (modulus hd)) = ((1:ℕ):ZMod (modulus hd)) by
    rw [natCast_eq_natCast_iff];exact hb,Nat.cast_one,map_one,hj] at a
  norm_num at a

theorem edge [NeZero (4*d)] (hd : 0 < d) : (symbol hd).LFunction 1 ≠ 0 := by
  apply DirichletCharacter.LFunction_apply_one_ne_zero
  intro e
  have a : symbol hd (-1) = -1 := symbol_odd hd
  rw [e,MulChar.one_apply isUnit_neg_one] at a
  norm_num at a

end Pollock.Kronecker
