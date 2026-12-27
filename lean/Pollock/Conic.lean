module

public import Pollock.Fourier
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Tactic.FieldSimp

/-! The zero fibre needs only the smooth conic. Its point count is
    elementary, with no invocation of a projective point estimate. -/
@[expose] public section
noncomputable section
namespace Pollock.PrimeBox
open Finset

section Field
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private theorem hyperbola (h : (2:K) ≠ 0) {t : K} (ht : t ≠ 0) :
    #{r : K × K | r.2^2 = r.1^2+t} = (univ.erase (0:K)).card := by
  refine card_bij' (fun r _ => r.2-r.1) (fun a _ => ((t/a-a)/2,(t/a+a)/2))
    ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ hr
    simp at hr ⊢
    intro e
    apply ht
    linear_combination (y+x)*e - hr
  · intro a ha
    have e := (mem_erase.mp ha).1
    simp only [mem_filter,mem_univ,true_and]
    field_simp
    ring
  · rintro ⟨x,y⟩ hr
    simp only [mem_filter,mem_univ,true_and] at hr
    have e : y-x ≠ 0 := by
      intro g
      apply ht
      linear_combination (y+x)*g - hr
    have f : t/(y-x)=x+y := by rw [div_eq_iff e]; linear_combination -hr
    simp only [f,Prod.mk.injEq]
    constructor <;> field_simp <;> ring
  · intro a ha
    have hn := (mem_erase.mp ha).1
    field_simp
    ring

private theorem character_sum (h : (2:K) ≠ 0) (hc : ringChar K ≠ 2) {t : K} (ht : t ≠ 0) :
    ∑ x : K, quadraticChar K (x^2+t) = -1 := by
  have e := quadraticChar_card_sqrts_comp hc (fun x : K => x^2+t)
  rw [hyperbola h ht, card_erase_of_mem (mem_univ (0:K)), card_univ] at e
  have d := Fintype.card_pos (α := K)
  omega

theorem quadratic_count (h : (2:K) ≠ 0) (hc : ringChar K ≠ 2) {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (#{r : K × K | r.2^2 = a*r.1^2+b} : ℤ) =
      (Fintype.card K : ℤ) - quadraticChar K a := by
  rw [quadraticChar_card_sqrts_comp hc (fun x : K => a*x^2+b)]
  have e (x : K) : a*x^2+b = a*(x^2+b/a) := by field_simp
  simp_rw [e,map_mul]
  rw [← mul_sum,character_sum h hc (div_ne_zero hb ha)]
  ring

end Field
variable {p : ℕ} [Fact p.Prime]

theorem zero_fibre_iff {l x y : ℕ} (hl : p ∣ l) :
    OnCurve p l x y ↔ Curve.D (x:ZMod p) y 1 = 0 := by
  have hh := (ZMod.natCast_eq_zero_iff l p).mpr hl
  simp only [OnCurve,hl,forall_const,← ZMod.natCast_eq_natCast_iff,raw]
  push_cast
  rw [hh]
  unfold Curve.D
  constructor
  · intro h
    linear_combination h.2
  · intro h
    constructor
    · linear_combination ((x:ZMod p)+y)*h
    · linear_combination h

private theorem zero_fibre_card {l : ℕ} (hl : p ∣ l) (h : (2:ZMod p) ≠ 0) :
    (fibre p l).card = #{r : ZMod p × ZMod p | r.2^2 = (-3)*r.1^2+(-2)} := by
  classical
  refine card_bij' (fun r _ => ((r.2:ZMod p),2*r.1-r.2))
    (fun r _ => (((r.2+r.1)/2).val,r.1.val)) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ hr
    have e := (zero_fibre_iff hl).mp (mem_filter.mp hr).2
    simp only [mem_filter,mem_univ,true_and]
    unfold Curve.D at e
    linear_combination 2*e
  · rintro ⟨y,z⟩ hr
    have e := (mem_filter.mp hr).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (ZMod.val_lt _),
      mem_range.mpr (ZMod.val_lt _)⟩,(zero_fibre_iff hl).mpr ?_⟩
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    unfold Curve.D
    field_simp
    linear_combination e
  · rintro ⟨x,y⟩ hr
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hr).1
    have e : (2*(x:ZMod p)-y+y)/2 = x := by field_simp; ring
    simp only [e,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hx),
      Nat.mod_eq_of_lt (mem_range.mp hy)]
  · rintro ⟨y,z⟩ _
    simp only [ZMod.natCast_zmod_val,Prod.mk.injEq,true_and]
    field_simp
    ring

theorem zero_count (hp : 5 ≤ p) {l : ℕ} (hl : p ∣ l) :
    ((fibre p l).card : ℤ) = p - quadraticChar (ZMod p) (-3) := by
  have h₂ : (2:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h₃ : (3:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n];omega
  rw [zero_fibre_card hl h₂,quadratic_count h₂ hc (neg_ne_zero.mpr h₃)
    (neg_ne_zero.mpr h₂),ZMod.card]

end Pollock.PrimeBox
