module

public import Pollock.LocalNorm
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Finite ideles over the rationals. At odd places we use binary norm forms
on orthogonal axes. At two we use 1 + 2*x*ω with ω of trace and norm one.
In both cases the rotations preserve the actual lattice.
-/
@[expose] public section
noncomputable section
namespace Pollock

open Polynomial

theorem twoNormSurjective (u : ℤ_[2]) (hu : IsUnit u) :
    ∃ x : ℤ_[2], 1 + 2*x + 4*x^2 = u := by
  have h0 : PadicInt.toZMod u ≠ 0 := (hu.map PadicInt.toZMod).ne_zero
  have h1 : PadicInt.toZMod u = 1 :=
    (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ h0
  have hu' : (2 : ℤ_[2]) ∣ u-1 := by
    have h : u-1 ∈ RingHom.ker PadicInt.toZMod := by simp [RingHom.mem_ker,h1]
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
    simpa using h
  obtain ⟨a,ha⟩ := hu'
  let f : ℤ_[2][X] := X + C (2:ℤ_[2])*X^2 - C a
  have ev (x : ℤ_[2]) : aeval x f = x + 2*x^2 - a := by simp [f]
  have der : aeval a (derivative f) = 1 + 4*a := by
    simp [f,derivative_pow]
    ring
  have k : IsUnit (1 + 4*a) := by
    have hu0 : PadicInt.toZMod (1+4*a) = 1 := by
      have h4 : (4:ZMod 2) = 0 := by decide
      rw [map_add, map_one, map_mul, map_ofNat, h4, zero_mul, add_zero]
    by_contra hn
    have h : 1+4*a ∈ IsLocalRing.maximalIdeal ℤ_[2] := hn
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, hu0] at h
    exact one_ne_zero h
  have hn : ‖aeval a f‖ < ‖aeval a (derivative f)‖^2 := by
    rw [der, PadicInt.isUnit_iff.mp k, one_pow, ev, PadicInt.norm_lt_one_iff_dvd]
    exact ⟨a^2, by push_cast; ring⟩
  obtain ⟨x,hx,_⟩ := hensels_lemma hn
  rw [ev] at hx
  refine ⟨x,?_⟩
  linear_combination 2*hx - ha

local instance primeFact (p : Nat.Primes) : Fact (p:ℕ).Prime := ⟨p.property⟩

theorem realizeValuations (e : Nat.Primes → ℤ) (S : Finset Nat.Primes) :
    ∃ r : ℚ, 0 < r ∧ ∀ p : Nat.Primes,
      padicValRat p r = if p ∈ S then e p else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert q S hq ih =>
    obtain ⟨r,hr,h⟩ := ih
    have pos : 0 < ((q:ℕ):ℚ) := by exact_mod_cast q.property.pos
    have qpos := zpow_pos pos (e q)
    refine ⟨r * ((q:ℕ):ℚ)^(e q), mul_pos hr qpos,?_⟩
    intro p
    rw [padicValRat.mul hr.ne' qpos.ne', h, padicValRat.zpow]
    by_cases hp : p = q
    · subst p
      rw [padicValRat.self q.property.one_lt]
      simp [hq]
    · have hd : ¬(p:ℕ) ∣ (q:ℕ) := by
        intro hv
        exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hv))
      rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hd]
      simp [hp]

open _root_.Pollock.Lattice

theorem two_rotations (u : ℤ_[2]) (hu : IsUnit u) :
    ∃ (a : ℤ_[2]) (w : V ℤ_[2]), nrd a w = u ∧ Stable w := by
  obtain ⟨x,hx⟩ := twoNormSurjective u hu
  have e : IsUnit (3705:ℤ_[2]) := unit_of_residue (by rw [map_ofNat]; decide)
  obtain ⟨r,hr⟩ := (e.dvd : (3705:ℤ_[2]) ∣ 1)
  have h2 : (7410:ℤ_[2]) ∣ 2 := ⟨r,by linear_combination 2*hr⟩
  exact ⟨1+x,⟨x,x,x⟩,by simp only [nrd,sqn]; linear_combination hx,stable_two h2 _⟩

/-- A local spinor norm, using the quaternion model of SO(3). -/
def inLocalNorm (p : ℕ) [Fact p.Prime] (v : ℚ_[p]) : Prop :=
  ∃ u : ℤ_[p], IsUnit u ∧ (u:ℚ_[p]) = v ∧
    ∃ (a : ℤ_[p]) (w : V ℤ_[p]), nrd a w = u ∧ Stable w

theorem localNormOfUnit {p : ℕ} [Fact p.Prime] (v : ℚ_[p]) (hv : ‖v‖ = 1) :
    inLocalNorm p v := by
  let u : ℤ_[p] := ⟨v,hv.le⟩
  have hu : IsUnit u := PadicInt.isUnit_iff.mpr (by rw [PadicInt.norm_def]; exact hv)
  refine ⟨u,hu,rfl,?_⟩
  rcases (Fact.out : p.Prime).eq_two_or_odd with h|h
  · subst p
    exact two_rotations u hu
  · exact odd_rotations h u hu

/-- The spinor class quotient is trivial. A positive rational simultaneously
    clears all valuations and the remaining components are local norms. -/
theorem spinorTrivial (v : (p : Nat.Primes) → ℚ_[(p:ℕ)])
    (nonzero : ∀ p, v p ≠ 0) (S : Finset Nat.Primes)
    (finite : ∀ p, p ∉ S → (v p).valuation = 0) :
    ∃ r : ℚ, 0 < r ∧ ∀ p : Nat.Primes, inLocalNorm p (v p / r) := by
  obtain ⟨r,hr,h⟩ := realizeValuations (fun p => (v p).valuation) S
  refine ⟨r,hr,fun p => localNormOfUnit _ ?_⟩
  have h' : (r:ℚ_[(p:ℕ)]) ≠ 0 := Rat.cast_ne_zero.mpr hr.ne'
  have he : (r:ℚ_[(p:ℕ)]).valuation = (v p).valuation := by
    rw [Padic.valuation_ratCast, h]
    split
    · rfl
    · exact (finite _ (by assumption)).symm
  rw [norm_div, Padic.norm_eq_zpow_neg_valuation (nonzero p),
    Padic.norm_eq_zpow_neg_valuation h', he, div_self]
  have pp : 0 < (p:ℕ) := p.property.pos
  exact zpow_ne_zero _ (Nat.cast_ne_zero.mpr pp.ne')

end Pollock
