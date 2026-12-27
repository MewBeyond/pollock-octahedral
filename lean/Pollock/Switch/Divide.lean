module

public import Pollock.Switch.Scalar

/-! A local division lemma for integral embeddings whose norm multiplier is a prime power. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
open Gram

variable {A B : G} {M : Map3} {p n k : ℤ}

def Descent (A : G) (M : Map3) (p k : ℤ) : Prop :=
  ∀ s : V, p^2 ∣ k*A.q s → M.Hit p s

theorem descend (place : p ∈ ([2,3,5] : List ℤ)) (inc : M.Check B A 1 k)
    (des : Descent A M p k) (h : Local A n) (v : ℤ) (eq : k*n = p^2*v) :
    Local B v := by
  have pn : 0 < p := by simp at place;omega
  intro r hr
  by_cases e : r=p
  · subst r
    intro i
    obtain ⟨s,hs⟩ := h p place (2+i)
    have a := hs.mul_left k
    rw [eq,pow_add] at a
    have dv := (dvd_mul_right _ _).trans a.dvd
    have hit := des s ((dvd_sub_right (dvd_mul_right (p^2) v)).mp dv)
    obtain ⟨t,ht⟩ := V.divisible hit.1 hit.2.1 hit.2.2
    have c := Map3.correct inc s
    rw [one_mul,ht,G.smul] at c
    rw [← c] at a
    have u := a.dvd
    rw [← mul_sub] at u
    obtain ⟨z,hz⟩ := u
    rw [mul_assoc] at hz
    exact ⟨t,Int.modEq_iff_dvd.mpr ⟨z,mul_left_cancel₀ (by positivity : p^2 ≠ 0) hz⟩⟩
  have a := Map3.forward inc h r hr
  rw [eq] at a
  apply a.cancel
  simp at place hr
  rcases place with rfl|rfl|rfl <;> rcases hr with rfl|rfl|rfl <;>
    first | contradiction | rw [Int.isCoprime_iff_gcd_eq_one];decide

theorem divide_first {b c : ℤ} (place : p ∈ ([2,3,5] : List ℤ))
    (s : p=2 ∨ p=3) (h : Local (D (p^2*b) (p^2*c)) (p^2*n)) :
    Local (D b c) n := by
  let M : Map3 := ⟨⟨1,0,0⟩,⟨0,p,0⟩,⟨0,0,p⟩⟩
  have e : M.Check (D b c) (D (p^2*b) (p^2*c)) 1 1 := by
    simp [Map3.Check,M,D,G.q,G.b]
    constructor <;> ring
  refine descend place e ?_ h _ (one_mul _)
  intro v dv
  rw [one_mul,valD] at dv
  have w := (dvd_mul_right p p).trans (show p*p ∣ p^2 by rw [sq])
  have d := w.trans dv
  simp only [Map3.Hit,Map3.run,M,one_mul,zero_mul,add_zero,zero_add]
  refine ⟨?_,dvd_mul_right _ _,dvd_mul_right _ _⟩
  have g : p ∣ v.a^2 := by
    exact (dvd_add_left ((w.mul_right b).mul_right _)).mp
      ((dvd_add_left ((w.mul_right c).mul_right _)).mp d)
  rcases s with rfl|rfl
  · have := sq8 v.a;omega
  have := sq3 v.a;omega

end Pollock.Switch
