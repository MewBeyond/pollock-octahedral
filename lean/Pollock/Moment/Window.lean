module

public import Pollock.Quadratic.Symbol
public import Pollock.Moment.Size

/-! All prime powers in the short interval, with a proof of uniqueness
    of the exponent once the prime is fixed. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment.Tent
open Finset

def window (x : ℝ) : Finset (ℕ × ℕ) := by
  classical
  let a := range (⌊x * Real.exp (2*h)⌋₊+1)
  exact (a ×ˢ a).filter fun t => t.1.Prime ∧ 0 < t.2 ∧
    x < (t.1:ℝ)^t.2 ∧ (t.1:ℝ)^t.2 ≤ x * Real.exp (2*h)

variable {x : ℝ} {d p k : ℕ}

theorem mem_window {r : ℕ × ℕ} : r ∈ window x ↔ r.1.Prime ∧ 0 < r.2 ∧
    x < (r.1:ℝ)^r.2 ∧ (r.1:ℝ)^r.2 ≤ x * Real.exp (2*h) := by
  classical
  refine ⟨fun e => (mem_filter.mp e).2,fun e => mem_filter.mpr ⟨?_,e⟩⟩
  have h₁ : ((r.1^r.2:ℕ):ℝ) ≤ x * Real.exp (2*h) := by simpa only [Nat.cast_pow] using e.2.2.2
  have h₂ := Nat.le_floor h₁
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.le_self_pow e.2.1.ne' r.1).trans h₂)),
    mem_range.mpr (Nat.lt_succ_of_le ((Nat.lt_pow_self e.1.one_lt).le.trans h₂))⟩

theorem separated {m : ℕ} (hk : (p,k) ∈ window x) (hm : (p,m) ∈ window x) : ¬ k < m := by
  intro hkm
  obtain ⟨hp,_,h,_⟩ := mem_window.mp hk
  have e := (mem_window.mp hm).2.2.2
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₁ : (1:ℝ) ≤ p := by linarith
  have t : 2*x < (p:ℝ)^(k+1) := by
    rw [pow_succ,mul_comm ((p:ℝ)^k)]
    exact (mul_lt_mul_of_pos_left h (by norm_num : (0:ℝ) < 2)).trans_le
      (mul_le_mul_of_nonneg_right h₂ (by positivity))
  have w := (pow_le_pow_right₀ h₁ hkm).trans e
  rcases le_or_gt x 0 with hx|hx
  · exact (pow_pos (by linarith : (0:ℝ) < p) m).not_ge
      (e.trans (mul_nonpos_of_nonpos_of_nonneg hx (Real.exp_pos _).le))
  have tt : 2*x < x * Real.exp (2*Tent.h) := t.trans_le w
  linarith only [tt,mul_le_mul_of_nonneg_left width hx.le,hx]

theorem injective (x : ℝ) : Set.InjOn Prod.fst (window x : Set (ℕ × ℕ)) := by
  rintro ⟨p,k⟩ hk ⟨q,m⟩ hm h
  change p=q at h
  subst q
  have a := separated hk hm
  have b := separated hm hk
  exact Prod.ext rfl (by dsimp;omega)

def primes (x : ℝ) := (window x).image Prod.fst

theorem in_primes : p ∈ primes x ↔ ∃ k : ℕ, (p,k) ∈ window x := by
  constructor
  · intro e
    obtain ⟨⟨q,k⟩,h,rfl⟩ := mem_image.mp e
    exact ⟨k,h⟩
  rintro ⟨k,h⟩
  exact mem_image.mpr ⟨(p,k),h,rfl⟩

def exponent (x : ℝ) (p : ℕ) :=
  if e : p ∈ primes x then Classical.choose (in_primes.mp e) else 0

theorem selected (hp : p ∈ primes x) : (p,exponent x p) ∈ window x := by
  rw [exponent,dite_eq_left hp]
  exact Classical.choose_spec (in_primes.mp hp)

theorem exp_eq (hp : (p,k) ∈ window x) : exponent x p = k := by
  have h := selected (in_primes.mpr ⟨_,hp⟩)
  exact congrArg Prod.snd (injective x h hp rfl)

theorem prime_cond (hp : p ∈ primes x) : p.Prime := (mem_window.mp (selected hp)).1

def support (hd : 0 < d) (x : ℝ) : Support d x where
  S := primes x
  k := exponent x
  χ := Kronecker.real hd
  conductor := Kronecker.modulus hd
  conductor_pos := Kronecker.modulus_pos hd
  conductor_le := Kronecker.modulus_le hd
  prime := fun _ h => prime_cond h
  exp_pos := fun _ h => (mem_window.mp (selected h)).2.1
  interval := fun _ h => (mem_window.mp (selected h)).2.2
  quadratic := fun p _ => (Kronecker.real_values hd p).2
  unit := fun _ h e f => (Kronecker.prime_value hd (prime_cond h) e f).1
  split := fun _ h e f => (Kronecker.prime_value hd (prime_cond h) e f).2

end Pollock.Moment.Tent
