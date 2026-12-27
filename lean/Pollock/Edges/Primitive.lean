module

public import Pollock.Edges.Lines
public import Mathlib.Data.Nat.Squarefree

/-! Content and projective uniqueness for squarefree norm. -/
@[expose] public section
noncomputable section
namespace Pollock.Edges

open Hurwitz Quaternion

abbrev Element := Hurwitz.H

def primitive (q : Element) := rat q ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬Common p q

theorem has_primitive (g : G) : ∃ q, primitive q ∧ proj q = g := by
  obtain ⟨x,h,e,hmin⟩ := minimal g
  refine ⟨x,⟨h,?_⟩,e⟩
  intro p hp hd
  obtain ⟨y,hy,py,less⟩ := smaller hp.one_lt h hd
  exact less.not_ge (hmin y hy (py.trans e))

theorem size_common (n : ℕ) {q : Element} (h : Common n q) : n*n ∣ size q := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := h
  rw [← Int.natCast_dvd_natCast,cast_size]
  refine ⟨weight ⟨a,b,c,d⟩,?_⟩
  simp [weight,ha,hb,hc,hd]
  ring

theorem primitive_of_squarefree {q : Element} (h : Squarefree (size q)) : primitive q := by
  refine ⟨mt (size_zero q).mpr h.ne_zero,fun p hp e => ?_⟩
  exact (Nat.squarefree_iff_prime_squarefree.mp h p hp) (size_common _ e)

theorem prime_test {k n : ℕ} (hk : Squarefree k) (h : ∀ p : ℕ, p.Prime → p ∣ k → p ∣ n) :
    k ∣ n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [← Nat.prod_primeFactors_of_squarefree hk,Nat.prod_primeFactors_dvd_iff hn]
  intro p hp
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨pr,h _ pr hd,hn⟩

theorem squarefree_ratio {r : ℚ} {m n : ℕ} (hm : Squarefree m) (hn : Squarefree n)
    (h : (m:ℚ) = r^2*n) : r = 1 ∨ r = -1 := by
  have d : (r.den:ℚ)^2*m = (r.num:ℚ)^2*n := by
    rw [h,← mul_assoc,← mul_pow,Rat.den_mul_eq_num]
  have hi : (r.den:ℤ)^2*m = r.num^2*n := by exact_mod_cast d
  have e := congrArg Int.natAbs hi
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have c := r.reduced.pow 2 2
  have a : r.den^2 ∣ n := c.symm.dvd_of_dvd_mul_left ⟨m,e.symm⟩
  have b : r.num.natAbs^2 ∣ m := c.dvd_of_dvd_mul_left ⟨n,e⟩
  have h₁ := Nat.isUnit_iff.mp (hn _ (by rw [← sq]; exact a))
  have h₂ := Nat.isUnit_iff.mp (hm _ (by rw [← sq]; exact b))
  rw [← r.num_div_den,h₁]
  rcases Int.natAbs_eq_iff.mp h₂ with s|s <;> norm_num [s]

theorem same {x y : Element} (hx : Squarefree (size x)) (hy : Squarefree (size y))
    (he : proj x = proj y) : x = y ∨ x = opposite y := by
  obtain ⟨r,_,hr⟩ := (proj_eq (primitive_of_squarefree hx).1
    (primitive_of_squarefree hy).1).mp he
  have h : (size x:ℚ) = r^2*size y := by rw [rat_size,rat_size,hr,normSq_smul]
  rcases squarefree_ratio hx hy h with rfl|e
  · exact .inl (rat_injective (by rw [hr,one_smul]))
  exact .inr (rat_injective (by
    rw [opposite,rat_sub,rat_scalar,Int.cast_zero,zero_sub,hr,e,neg_one_smul]))

theorem squarefree_level {A : ℕ} (ha : A ∣ 3705) : Squarefree (2*A) :=
  Squarefree.squarefree_of_dvd (mul_dvd_mul_left _ ha) (by decide +kernel)

theorem sf {A : ℕ} {q : Element} (ha : A ∣ 3705) (hd : size q ∣ 2*A) : Squarefree (size q) :=
  Squarefree.squarefree_of_dvd hd (squarefree_level ha)

end Pollock.Edges
