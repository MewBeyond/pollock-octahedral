module

public import Pollock.Poisson.Primes

/-! All prime powers in the explicit formula, with the compact support
    and the bounds on both indices deduced before rounding. -/
@[expose] public section
noncomputable section
namespace Pollock.Poisson
open Finset Sharp Side

def primeTerm (c : ℕ → ℕ → ℝ) (f : ℝ → ℝ) (i : ℕ × ℕ) :=
  let p := i.1
  let k := i.2+1
  if p.Prime then (L p*c p k)/Real.sqrt (p^k:ℕ) * f (L (p^k)) else 0

def allPrimes := insert 2 oddPrimes

theorem allPrimes_iff {p : ℕ} : p ∈ allPrimes ↔ p.Prime ∧ p < 1600 := by
  unfold allPrimes oddPrimes
  simp only [mem_insert,mem_filter,mem_range]
  constructor
  · rintro (rfl|⟨a,_,b⟩)
    · decide
    exact ⟨b,a⟩
  rintro ⟨h,t⟩
  exact (eq_or_lt_of_le h.two_le).imp Eq.symm (fun e => ⟨t,e,h⟩)

variable {X p j : ℕ} (c : ℕ → ℕ → ℝ) (s : Side) (a : ℝ)

theorem last_power (pr : p.Prime) (h : p^(j+1) < 1600) :
    (p.Prime ∧ p < 1600) ∧ j < 10 := by
  refine ⟨⟨pr,(Nat.le_self_pow (by omega : j+1 ≠ 0) p).trans_lt h⟩,?_⟩
  by_contra! e
  have t : 2^11 ≤ p^(j+1) :=
    (Nat.pow_le_pow_left pr.two_le 11).trans (Nat.pow_le_pow_right pr.pos (by omega))
  omega

theorem out (hx : 0 < X) (hu : X ≤ 1600) (h : 1600 ≤ p^(j+1)) :
    primeTerm c (s.transform (L X) a) (p,j) = 0 := by
  have t := Lmono hx (hu.trans h)
  simp [primeTerm,transform,not_lt.mpr t]

theorem supported (hx : 0 < X) (hu : X ≤ 1600) :
    HasSum (primeTerm c (s.transform (L X) a))
      (∑ i ∈ allPrimes ×ˢ range 10, primeTerm c (s.transform (L X) a) i) := by
  apply hasSum_sum_of_ne_finset_zero
  rintro ⟨p,j⟩ hn
  rw [mem_product,allPrimes_iff,mem_range] at hn
  by_cases pr : p.Prime
  · exact out (p := p) (j := j) c s a hx hu (le_of_not_gt (fun h => hn (last_power pr h)))
  simp [primeTerm,pr]

theorem normalize (pr : p.Prime) (hx : 0 < X) (hu : X ≤ 1600) (j : ℕ) :
    s.sign * primeTerm c (s.transform (L X) a) (p,j) =
    if p^(j+1) < 1600 then
      s.sign*c p (j+1) * coefficient s X (p^(j+1)) (j+1) a else 0 := by
  split
  · have h := pr.pos
    simp only [primeTerm,ite_eq_left pr,coefficient]
    rw [Lpow]
    field_simp
  · rename_i hn
    rw [out _ _ _ hx hu (le_of_not_gt hn),mul_zero]

theorem prime_sum (hx : 0 < X) (hu : X ≤ 1600) {P : ℝ}
    (h : HasSum (primeTerm c (s.transform (L X) a)) P) :
    s.sign * P = primes s X c a := by
  rw [h.unique (supported c s a hx hu),sum_product,mul_sum]
  have t : 2 ∉ oddPrimes := by simp [oddPrimes]
  have e : primes s X c a = ∑ p ∈ allPrimes, powers
      (fun p k => s.sign*c p k * coefficient s X (p^k) k a) p := by
    rw [allPrimes,sum_insert t]
    rfl
  rw [e]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum,powers]
  exact sum_congr rfl fun j _ => normalize c s a (allPrimes_iff.mp hp).1 hx hu j

end Pollock.Poisson
