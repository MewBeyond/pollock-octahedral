module

public import Pollock.Components

/-! Work in the chart X = 1 at infinity. Its coordinates are T = Y/X
    and U = Z/X. These identities determine the regular value of a
    linear phase when its numerator vanishes at infinity. -/
@[expose] public section
noncomputable section
namespace Pollock.Projective
open Finset

variable {K : Type*} [Field K]

def degree (conic : Bool) : ℕ := if conic then 2 else 3
def top (conic : Bool) (t : K) : K := if conic then 1-t+t^2 else 1+t^3
def tail (conic : Bool) (l t u : K) : K := if conic then 1 else 1+t-3*l*u
def chart (conic : Bool) (l t u : K) : K := 2*top conic t + u^2*tail conic l t u

def slope (conic : Bool) (t s : K) : K :=
  if conic then 2*(t+s-1) else 2*(t^2+t*s+s^2)

theorem cubic_chart {x y l : K} (hx : x ≠ 0) :
    x^3 * chart false l (y/x) x⁻¹ = Curve.C l x y := by
  simp [chart,top,tail,Curve.C]
  field_simp
  ring

theorem conic_chart {x y l : K} (hx : x ≠ 0) :
    x^2 * chart true l (y/x) x⁻¹ = Curve.D x y 1 := by
  simp [chart,top,tail,Curve.D]
  field_simp

theorem simple {s : K} {c : Bool} (hs : top c s = 0) (h : (6:K) ≠ 0) :
    slope c s s ≠ 0 := by
  intro e
  apply h
  cases c
  · simp only [slope,top,Bool.false_eq_true,ite_false] at e hs
    linear_combination 6*hs - s*e
  · simp only [slope,top,ite_true] at e hs
    linear_combination 8*hs - (2*s-1)*e

theorem difference (c : Bool) (s t : K) :
    (t-s)*slope c t s = 2*(top c t - top c s) := by
  cases c <;> simp [slope,top] <;> ring

theorem regular_value {c : Bool} {l s t u z w : K} (hs : top c s = 0)
    (h : chart c l t u = 0) (e : z+w*s = 0) :
    (z+w*t)*slope c t s = -w*u^2*tail c l t u := by
  have a : z+w*t = w*(t-s) := by linear_combination e
  rw [a,mul_assoc,difference,hs,sub_zero]
  unfold chart at h
  linear_combination w*h

theorem branch_simple {s : K} (h : (2:K) ≠ 0) (e : 1+s^2 = 0) : 2*s ≠ 0 := by
  exact mul_ne_zero h (fun z => by simp [z] at e)

theorem split_quadratic {d : K} (h : (2:K) ≠ 0) (a : K) (e : a^2 = d) (n : d ≠ 0) :
    a ≠ -a ∧ ∀ t : K, t^2 = d ↔ t = a ∨ t = -a := by
  refine ⟨?_,fun t => ?_⟩
  · intro z
    have u : 2*a = 0 := by linear_combination z
    exact n (by rw [← e,(mul_eq_zero.mp u).resolve_left h]; ring)
  rw [← e]
  exact sq_eq_sq_iff_eq_or_eq_neg

theorem roots [IsAlgClosed K] (h : (6:K) ≠ 0) :
    ∃ a b : K, a ≠ b ∧ a ≠ -1 ∧ b ≠ -1 ∧
      ∀ t : K, top true t = 0 ↔ t = a ∨ t = b := by
  have h₂ : (2:K) ≠ 0 := fun e => h (by linear_combination 3*e)
  have h₃ : (3:K) ≠ 0 := fun e => h (by linear_combination 2*e)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3:K) (show 0 < (2:ℕ) by decide)
  obtain ⟨ne,test⟩ := split_quadratic h₂ s hs (neg_ne_zero.mpr h₃)
  let a := (1+s)/2
  let b := (1-s)/2
  have q (t : K) : top true t = 0 ↔ t = a ∨ t = b := by
    have u : top true t = 0 ↔ (2*t-1)^2 = -3 := by
      simp only [top,ite_true]
      constructor
      · intro z; linear_combination 4*z
      intro z
      have nz : (4:K) ≠ 0 := by rw [show (4:K)=2^2 by ring]; exact pow_ne_zero _ h₂
      apply (mul_eq_zero.mp (show 4*(1-t+t^2) = 0 by linear_combination z)).resolve_left nz
    rw [u,test]
    dsimp [a,b]
    rw [eq_div_iff h₂,eq_div_iff h₂]
    constructor
    · rintro (e|e)
      · left; linear_combination e
      right; linear_combination e
    · rintro (e|e)
      · left; linear_combination e
      right; linear_combination e
  have e : top true (-1:K) ≠ 0 := by
    rw [show top true (-1:K) = 3 by simp [top];ring]
    exact h₃
  refine ⟨a,b,?_,fun ha => e ((q _).mpr (.inl ha.symm)),fun hb => e ((q _).mpr (.inr hb.symm)),q⟩
  intro he
  apply ne
  dsimp [a,b] at he
  field_simp at he
  linear_combination he

theorem three_roots {t : K} : top false t = 0 ↔ t = -1 ∨ top true t = 0 := by
  rw [show top false t = (t+1)*top true t by simp [top];ring,mul_eq_zero,add_eq_zero_iff_eq_neg]

end Pollock.Projective
