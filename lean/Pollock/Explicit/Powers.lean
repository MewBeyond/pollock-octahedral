module

public import Pollock.Explicit.Spectrum

/-! Equivalence of the von Mangoldt and prime-power versions of the Euler expansion. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open ArithmeticFunction

def power (i : Power) := i.1^(i.2+1)

/-- Reindex absolutely convergent series. Zero coefficients can occur at
    arbitrary prime powers, including the primes of bad reduction. -/
theorem reindex {f : ℕ → ℝ} {g : Power → ℝ} {V : ℝ}
    (hf : ∀ n, ¬IsPrimePow n → f n = 0)
    (hg : ∀ i, ¬i.1.Prime → g i = 0)
    (h : ∀ i, i.1.Prime → g i = f (power i)) :
    HasSum f V ↔ HasSum g V := by
  have hp (i : Function.support g) : i.val.1.Prime :=
    by_contra fun e => i.property (hg _ e)
  refine hasSum_iff_hasSum_of_ne_zero_bij (fun i => power i.val) ?_ ?_
    (fun i => (h _ (hp i)).symm)
  · intro x y e
    obtain ⟨u,v⟩ := (hp x).pow_inj' (hp y) (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) e
    exact Subtype.ext (Prod.ext u (Nat.succ.inj v))
  · intro n hn
    have hn' : IsPrimePow n := by_contra fun e => hn (hf _ e)
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hn'
    cases k with
    | zero => omega
    | succ k =>
      have he : g (p,k) ≠ 0 := by rw [h _ hp];exact hn
      exact ⟨⟨(p,k),he⟩,rfl⟩

def mangoldt (c : ℕ → ℝ) (b : ℝ) (n : ℕ) :=
  c n * vonMangoldt n / (n:ℝ)^(1/2+b)

def Derivative (F : ℂ → ℂ) (c : ℕ → ℝ) : Prop :=
  ∀ b : ℝ, 1/2 < b → HasSum (mangoldt c b) (-realSlope F b)

theorem weight_eq (x b : ℝ) (hx : 0 < x) :
    x^(1/2+b) = sqrt x * exp (b*log x) := by
  rw [rpow_add hx,sqrt_eq_rpow,rpow_def_of_pos hx b,mul_comm (log x)]

theorem powers_iff (c : ℕ → ℝ) (b V : ℝ) :
    HasSum (mangoldt c b) V ↔
    HasSum (fun i => amplitude (fun p k => c (p^k)) i * exp (-(b*freq i))) V := by
  apply reindex
  · intro n hn
    rw [mangoldt,vonMangoldt_eq_zero_iff.mpr hn,mul_zero,zero_div]
  · intro i hi
    simp [amplitude,hi]
  · rintro ⟨p,k⟩ hp
    have h : 0 < (↑(p^(k+1):ℕ):ℝ) := Nat.cast_pos.mpr (pow_pos (show 0 < p from hp.pos) _)
    simp only [amplitude,ite_eq_left hp,mangoldt,power,freq,L,
      vonMangoldt_apply_pow (Nat.succ_ne_zero _),vonMangoldt_apply_prime hp,weight_eq _ _ h,
      exp_neg]
    ring

theorem Derivative.euler {F : ℂ → ℂ} {c : ℕ → ℝ} (h : Derivative F c) :
    Euler F (fun p k => c (p^k)) :=
  fun b hb => (powers_iff _ _ _).mp (h b hb)

end Pollock.Explicit
