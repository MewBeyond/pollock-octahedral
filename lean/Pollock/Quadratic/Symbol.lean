module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Tactic.LinearCombination
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! Construct the primitive odd quadratic character directly, including
    arbitrary square divisors of d. We only compare values away from 4d. -/
@[expose] public section
noncomputable section
namespace Pollock.Kronecker
open ZMod

theorem plus_one {d b : ℕ} (hd : 0 < d) (hm : 4*d ∣ b+1) : jacobiSym (d:ℤ) b = 1 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hf : 4 ∣ b+1 := dvd_trans (dvd_mul_right _ d) hm
    have hb : b%2 = 1 := by omega
    rcases Nat.even_or_odd d with hd'|hd'
    · obtain ⟨k,rfl⟩ := hd'
      have hk : 4*k ∣ b+1 := dvd_trans (by rw [mul_add];exact dvd_add (dvd_refl _) (dvd_refl _)) hm
      have t : 8 ∣ b+1 := dvd_trans (by rw [show 4*(k+k) = 8*k by ring];exact dvd_mul_right _ _) hm
      rw [show k+k = 2*k by omega,Nat.cast_mul,Nat.cast_two,jacobiSym.mul_left,
        jacobiSym.at_two (Nat.odd_iff.mpr hb),χ₈_nat_eq_if_mod_eight,
        ih k (by omega) (by omega) hk]
      simp [show b%8 = 7 by omega,hb]
    have h1 := Nat.odd_iff.mp hd'
    have he : (-1:ℤ) ≡ (b:ℤ) [ZMOD (d:ℤ)] := by
      rw [Int.modEq_iff_dvd,sub_neg_eq_add]
      exact_mod_cast (dvd_trans (dvd_mul_left d 4) hm : d ∣ b+1)
    have eq := jacobiSym.mod_left' he
    rw [← jacobiSym.quadratic_reciprocity_if h1 hb,← eq,jacobiSym.at_neg_one hd',
      χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega

theorem minus_one {d : ℕ} (hd : 0 < d) : jacobiSym (-(d:ℤ)) (4*d-1) = -1 := by
  have hb : (4*d-1)%2 = 1 := by omega
  rw [jacobiSym.neg _ (Nat.odd_iff.mpr hb),χ₄_nat_eq_if_mod_four,
    plus_one hd (by rw [Nat.sub_add_cancel (by omega)])]
  split_ifs <;> omega

variable {d : ℕ}

theorem unit_odd (hd : 0 < d) {a : ZMod (4*d)} (ha : IsUnit a) : Odd a.val := by
  let _ : NeZero (4*d) := ⟨by omega⟩
  have h : a.val.Coprime (4*d) := (isUnit_iff_coprime _ _).mp (by simpa)
  exact (h.of_dvd_right (show 2 ∣ 4*d by omega)).odd_of_right

open Classical in
def value (d : ℕ) (a : ZMod (4*d)) : ℂ := if IsUnit a then (jacobiSym (-(d:ℤ)) a.val:ℂ) else 0

theorem value_unit {a : ZMod (4*d)} (ha : IsUnit a) :
    value d a = (jacobiSym (-(d:ℤ)) a.val:ℂ) := by
  classical
  exact ite_eq_left ha

theorem value_mul (hd : 0 < d) (a b : ZMod (4*d)) :
    value d (a*b) = value d a * value d b := by
  classical
  by_cases ha : IsUnit a
  · by_cases hb : IsUnit b
    · have oa := unit_odd hd ha
      have ob := unit_odd hd hb
      have e := jacobiSym.mod_right (-(d:ℤ)) (oa.mul ob)
      rw [Int.natAbs_neg,Int.natAbs_natCast] at e
      rw [value_unit (ha.mul hb),value_unit ha,value_unit hb,val_mul,← e,
        jacobiSym.mul_right' _ (by have := Nat.odd_iff.mp oa;omega) (by have := Nat.odd_iff.mp ob;omega),Int.cast_mul]
    simp [value,IsUnit.mul_iff,hb]
  simp [value,IsUnit.mul_iff,ha]

def symbol (hd : 0 < d) : DirichletCharacter ℂ (4*d) where
  toFun := value d
  map_one' := by
    let _ : Fact (1 < 4*d) := ⟨by omega⟩
    rw [value_unit isUnit_one,val_one,jacobiSym.one_right,Int.cast_one]
  map_mul' := value_mul hd
  map_nonunit' := by
    classical
    intro a h
    simp [value,h]

theorem symbol_eval (hd : 0 < d) {n : ℕ} (hn : n.Coprime (4*d)) :
    symbol hd n = (jacobiSym (-(d:ℤ)) n:ℂ) := by
  have ho := (hn.of_dvd_right (show 2 ∣ 4*d by omega)).odd_of_right
  have e := jacobiSym.mod_right (-(d:ℤ)) ho
  rw [Int.natAbs_neg,Int.natAbs_natCast] at e
  change value d _ = _
  rw [value_unit ((isUnit_iff_coprime _ _).mpr hn),val_natCast,← e]

theorem symbol_odd (hd : 0 < d) : (symbol hd).Odd := by
  let _ : NeZero (4*d) := ⟨by omega⟩
  let _ : Fact (1 < 4*d) := ⟨by omega⟩
  change value d (-1) = -1
  rw [value_unit isUnit_neg_one,val_neg_of_ne_zero,val_one,minus_one hd,Int.cast_neg,Int.cast_one]

theorem symbol_quad (hd : 0 < d) : (symbol hd).IsQuadratic := by
  intro a
  by_cases h : IsUnit a
  · change value d a = 0 ∨ value d a = 1 ∨ value d a = -1
    rw [value_unit h]
    exact_mod_cast jacobiSym.trichotomy (-(d:ℤ)) a.val
  left
  exact (symbol hd).map_nonunit h

def modulus (hd : 0 < d) := (symbol hd).conductor
def primitive (hd : 0 < d) : DirichletCharacter ℂ (modulus hd) := (symbol hd).primitiveCharacter

theorem modulus_pos (hd : 0 < d) : 0 < modulus hd := by
  let _ : NeZero (4*d) := ⟨by omega⟩
  exact Nat.pos_of_ne_zero (symbol hd).conductor_ne_zero

theorem modulus_dvd (hd : 0 < d) : modulus hd ∣ 4*d := (symbol hd).conductor_dvd_level

theorem modulus_le (hd : 0 < d) : modulus hd ≤ 4*d :=
  Nat.le_of_dvd (by omega) (modulus_dvd hd)

theorem is_primitive (hd : 0 < d) : (primitive hd).IsPrimitive :=
  (symbol hd).primitiveCharacter_isPrimitive

theorem lift (hd : 0 < d) : DirichletCharacter.changeLevel (modulus_dvd hd)
    (primitive hd) = symbol hd := (symbol hd).changeLevel_primitiveCharacter

theorem is_quad (hd : 0 < d) : (primitive hd).IsQuadratic := by
  let _ : NeZero (4*d) := ⟨by omega⟩
  apply MulChar.isQuadratic_iff_sq_eq_one.mpr
  apply DirichletCharacter.changeLevel_injective (R := ℂ) (modulus_dvd hd)
  rw [map_pow,lift,map_one,(symbol_quad hd).sq_eq_one]

theorem primitive_eq (hd : 0 < d) {n : ℤ} (hn : IsCoprime n (↑(4*d:ℕ):ℤ)) :
    primitive hd n = symbol hd n := by
  rw [← DirichletCharacter.changeLevel_eq_cast_of_dvd' (primitive hd) (modulus_dvd hd) hn,
    lift]

theorem is_odd (hd : 0 < d) : (primitive hd).Odd := by
  have eq := primitive_eq hd (n := -1) (by simp [Int.isCoprime_iff_nat_coprime])
  rw [Int.cast_neg,Int.cast_one,Int.cast_neg,Int.cast_one] at eq
  exact eq.trans (symbol_odd hd)

theorem nontriv (hd : 0 < d) : primitive hd ≠ 1 := by
  intro e
  have h := is_odd hd
  rw [e] at h
  have a : (1:DirichletCharacter ℂ (modulus hd)) (-1) = -1 := h
  rw [MulChar.one_apply isUnit_neg_one] at a
  norm_num at a

theorem eval (hd : 0 < d) {n : ℕ} (hn : n.Coprime (4*d)) :
    primitive hd n = (jacobiSym (-(d:ℤ)) n:ℂ) := by
  have e := primitive_eq hd hn.isCoprime
  rw [Int.cast_natCast,Int.cast_natCast] at e
  exact e.trans (symbol_eval hd hn)

def real (hd : 0 < d) (n : ℕ) := (primitive hd n).re

theorem real_values (hd : 0 < d) (n : ℕ) :
    (real hd n : ℂ) = primitive hd n ∧ |real hd n| ≤ 1 := by
  rcases is_quad hd n with h|h|h <;> simp [real,h]

theorem prime_value (hd : 0 < d) {p : ℕ} (pr : p.Prime) (hp : 2 < p) (e : ¬ p ∣ d) :
    real hd p ^ 2 = 1 ∧ (IsSquare (-(d:ZMod p)) → real hd p = 1) := by
  let _ : Fact p.Prime := ⟨pr⟩
  have h₄ : p.Coprime 4 := by
    have a := pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    exact a.mul_right a
  have hc := pr.coprime_iff_not_dvd.mpr e
  have g : Int.gcd (-(d:ℤ)) p = 1 := by simpa [Int.gcd] using hc.symm.gcd_eq_one
  have eq : real hd p = (jacobiSym (-(d:ℤ)) p:ℝ) := by
    unfold real
    rw [eval hd (h₄.mul_right hc)]
    simp
  rw [eq]
  refine ⟨by exact_mod_cast jacobiSym.sq_one g,fun hs => ?_⟩
  have ne : jacobiSym (-(d:ℤ)) p ≠ -1 := by
    intro he
    exact (ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp he) (by simpa using hs)
  exact_mod_cast (jacobiSym.eq_one_or_neg_one g).resolve_right ne

end Pollock.Kronecker
