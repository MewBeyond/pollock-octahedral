module

public import Pollock.Euler.Artin
public import Pollock.Euler.Satake
public import Pollock.Quadratic.Discriminant

/-! Prime-power coefficients of the single packet used throughout.
    Standard and adjoint coefficients share the same local parameter.
    Twisting uses the character of the specified negative discriminant. -/
@[expose] public section
noncomputable section
namespace Pollock.Chandee
open Finset

abbrev Coeff := ℕ → ℕ → ℝ

theorem four_primes {A p : ℕ} (h : p ∈ removed A) :
    2 < p ∧ p.Prime ∧ p ≤ 19 := by
  have e := (mem_filter.mp h).1
  fin_cases e <;> decide

structure LocalData (A D q : ℕ) where
  qt : ℕ
  qa : ℕ
  artin : Artin.Data D q qt qa
  radicand : ℕ
  pos : 0 < radicand
  disc : 4*radicand = D
  support : 2*A ∣ D
  level : A ∣ 3705
  c : Coeff
  ct : Coeff
  b : ℕ → ℝ
  adj : ℕ → ℝ
  twoData : Torus.Place A q c
  wild : Torus.Wild ct
  adjTwo : ∀ k, 0 < k → adj (2^k) = twoData.s^k
  off : ∀ n, ¬ IsPrimePow n → adj n = 0
  odd : ∀ p, 2 < p → p.Prime → Satake.model p q (c p) adj (b p)
  twisted : ∀ p, 2 < p → p.Prime → ∀ k, 0 < k →
    ct p k = (Kronecker.atLevel pos disc (↑(p^k:ℕ) : ZMod D)).re*c p k

namespace LocalData
variable {A D q : ℕ} (B : LocalData A D q)

def eta : DirichletCharacter ℂ D := Kronecker.atLevel B.pos B.disc

theorem eta_eq {d : ℕ} (hd : 0 < d) (he : 4*d = D) :
    B.eta = Kronecker.atLevel hd he := by
  have r := B.disc
  have e : d = B.radicand := by omega
  subst d
  rfl

def value (n : ℕ) := (B.eta (n : ZMod D)).re

theorem signs (n : ℕ) : B.value n = 0 ∨ B.value n = 1 ∨ B.value n = -1 := by
  have h : B.eta.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr
    (Kronecker.quadratic B.pos B.disc)
  unfold value
  rcases h (n : ZMod D) with e|e|e <;> simp [e]

theorem square (n : ℕ) (hn : B.value n = -1) : B.value (n^2) = 1 := by
  have h : B.eta.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr
    (Kronecker.quadratic B.pos B.disc)
  unfold value at hn ⊢
  rw [Nat.cast_pow,map_pow]
  rcases h (n : ZMod D) with e|e|e
  · norm_num [e] at hn
  · norm_num [e] at hn
  norm_num [e]

theorem magnitude (n : ℕ) : |B.value n| ≤ 1 := by
  rcases B.signs n with e|e|e <;> norm_num [e]

theorem absence (p : ℕ) (h : p = 2 ∨ p ∈ removed A) (k : ℕ) (hk : 0 < k) :
    B.value (p^k) = 0 := by
  have ⟨pr,m⟩ : p.Prime ∧ p ∣ 2*A := by
    rcases h with rfl|a
    · exact ⟨Nat.prime_two,dvd_mul_right _ _⟩
    exact ⟨(four_primes a).2.1,dvd_mul_of_dvd_right (mem_filter.mp a).2 _⟩
  have u : ¬ IsUnit (↑(p^k:ℕ) : ZMod D) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,dvd_pow_self _ hk.ne',m.trans B.support⟩
  rw [value,B.eta.map_nonunit u,Complex.zero_re]

theorem twist_all (p : ℕ) (pr : p.Prime) (k : ℕ) (hk : 0 < k) :
    B.ct p k = B.value (p^k)*B.c p k := by
  rcases eq_or_lt_of_le pr.two_le with rfl|hp
  · rw [B.wild.vanish k hk,B.absence 2 (Or.inl rfl) k hk,zero_mul]
  exact B.twisted p hp pr k hk

theorem oddAbsent (p : ℕ) (hm : p ∈ removed A) (k : ℕ) (hk : 0 < k) :
    B.ct p k = 0 := by
  rw [B.twist_all p (four_primes hm).2.1 k hk,B.absence p (Or.inr hm) k hk,zero_mul]

theorem localModel (p : ℕ) (hm : p ∈ removed A) : localEuler p (B.c p 1) (B.b p) :=
  (B.odd p (four_primes hm).1 (four_primes hm).2.1).quot

theorem bound (p : ℕ) (hp : 2 < p) (pr : p.Prime) (k : ℕ) (hk : 0 < k) :
    |2*B.c p k| ≤ 2 :=
  (B.odd p hp pr).bound pr.pos hk

theorem basic (p : ℕ) (pr : p.Prime) (k : ℕ) (hk : 0 < k) : B.c p k ≤ 1 := by
  rcases eq_or_lt_of_le pr.two_le with rfl|hp
  · refine (B.twoData.std_bound k hk).trans ?_
    have s : (1:ℝ) ≤ (2^k:ℕ) := by exact_mod_cast (Nat.one_le_pow k 2 (by decide))
    have r : 1 ≤ Real.sqrt (2^k:ℕ) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using s)
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith only [(abs_le.mp (B.bound p hp pr k hk)).2]

theorem twist (p : ℕ) (pr : p.Prime) (k : ℕ) (hk : 0 < k) : B.ct p k ≤ 1 := by
  rcases eq_or_lt_of_le pr.two_le with rfl|hp
  · rw [B.wild.vanish k hk]; norm_num
  rw [B.twist_all p pr k hk]
  have t := abs_le.mp (B.bound p hp pr k hk)
  rcases B.signs (p^k) with e|e|e <;> rw [e] <;> linarith

theorem symmetric (p : ℕ) (hp : 2 < p) (pr : p.Prime) (k : ℕ) (hk : 0 < k) :
    (2*B.c p k)^2-1 ≤ B.adj (p^k) :=
  (B.odd p hp pr).symmetric hk

theorem dyadicMatch : B.twoData.Matches B.twoData.τ B.adj := ⟨rfl,B.adjTwo⟩

theorem lower (n : ℕ) : -1 ≤ B.adj n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p,k,pr,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hn
    rcases eq_or_lt_of_le pr.two_le with rfl|hp
    · have t := B.twoData.trace B.dyadicMatch
      cases h : B.twoData.τ
      · rw [h] at t
        rw [t.special k hk]
        exact (by norm_num : (-1:ℝ) ≤ 0).trans (by positivity)
      rw [h] at t
      rw [(t.tame k hk).2]
      split <;> norm_num
    linarith only [B.symmetric p hp pr k hk,sq_nonneg (2*B.c p k)]
  rw [B.off n hn]
  norm_num

include B in
theorem good {p : ℕ} (hp : 2 < p) (pr : p.Prime) (hn : p ∉ removed A) : ¬ p ∣ q := by
  intro h
  have a := (pr.dvd_mul.mp (h.trans B.twoData.divides)).resolve_left (fun e =>
    (show p ≠ 2 by omega) (Nat.dvd_prime Nat.prime_two |>.mp
      (pr.dvd_of_dvd_pow (n := 2) (by exact e)) |>.resolve_left pr.ne_one))
  have w := a.trans B.level
  rw [show 3705=3*5*13*19 by decide,pr.dvd_mul,pr.dvd_mul,pr.dvd_mul,
    Nat.dvd_prime (by decide : Nat.Prime 3),Nat.dvd_prime (by decide : Nat.Prime 5),
    Nat.dvd_prime (by decide : Nat.Prime 13),Nat.dvd_prime (by decide : Nat.Prime 19)] at w
  apply hn
  refine mem_filter.mpr ⟨?_,a⟩
  simp only [mem_insert,mem_singleton]
  have := pr.ne_one
  tauto

theorem spherical {p : ℕ} (hp : 2 < p) (pr : p.Prime) (hn : p ∉ removed A) :
    Satake.spherical p (B.c p) B.adj (B.b p) :=
  (B.odd p hp pr).good (B.good hp pr hn)

theorem qt_pos : 0 < B.qt := B.artin.tpos

theorem qt_le : B.qt ≤ D^2 := le_of_eq (Artin.twist_eq B.artin)

theorem qt_log : L B.qt / 2 = L D := Artin.half_log B.artin

theorem qa_exact : B.qa = (2*B.twoData.oddLevel)^2 :=
  Artin.adj_place B.artin B.twoData B.level

theorem qa_small : B.qa ∣ 7410^2 :=
  (Artin.adj_level B.artin B.twoData B.level).trans
    (pow_dvd_pow_of_dvd (mul_dvd_mul_left 2 B.level) 2)

theorem qa_two : B.qa.factorization 2 = 2 :=
  Artin.adj_bad_exponent B.artin Nat.prime_two B.twoData.even

theorem qa_log : L B.qa / 2 ≤ L q := Artin.adj_log B.artin B.twoData.positive

end LocalData
end Pollock.Chandee
