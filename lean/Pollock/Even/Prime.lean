module

public import Pollock.Even.Hypothesis
public import Pollock.Even.Ideal
public import Pollock.Sharp.Scale

/-! A narrower interval at a smaller starting scale. -/
@[expose] public section
noncomputable section
namespace Pollock.Even
open Finset Sharp

theorem inert_exists {F : LFamily} (gm : PrimeIdeal) (g : SquarefreeGRH F)
    (d : ℕ) (hd : 0 < d) (x y : ℝ) (hx : 6400000000 ≤ x) (hy : 1000*y = 1023*x)
    (hs : L (4*d) ≤ 7.3*Real.log x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p:ℝ) ≤ y ∧ ¬ IsSquare (-(d:ZMod p)) := by
  classical
  have hxy : x ≤ y := by linarith
  have yl : 6400000000 ≤ y := hx.trans hxy
  have hp : 0 < y := by linarith
  have hL := (log_scale yl).1
  have lg : 0 < Real.log y := by linarith
  have sh := Real.log_le_log (by linarith : 0 < x) hxy
  have ds : (d:ℝ) ≤ x^8 := by
    have a := Lmono hd (show d ≤ 4*d by omega)
    have h := (log_scale hx).1
    rw [← Real.log_le_log_iff (by positivity) (pow_pos (show 0 < x by linarith) 8),Real.log_pow]
    change L d ≤ (↑(8:ℕ):ℝ)*Real.log x
    push_cast
    linarith
  obtain ⟨M,hm,h₁,h₂⟩ := gm g.dirichlet d hd x y (by linarith) hxy
  have v := combined yl (by positivity : 0 < 4*d) (by linarith)
  have hmain : 3.48*Real.sqrt y * Real.log y + 16 < M := by
    have hb := mul_le_mul_of_nonneg_left (log_scale yl).2 (Real.sqrt_nonneg y)
    rw [← sq, Real.sq_sqrt hp.le] at hb
    have hz : 100 ≤ Real.sqrt y := by
      rw [Real.le_sqrt (by norm_num) hp.le]
      linarith
    have hc : 2000*Real.log y ≤ Real.sqrt y * (Real.log y)^2 := by
      calc
        _ ≤ 100*(Real.log y)^2 := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hz (sq_nonneg _)
    apply lt_of_lt_of_le _ hm
    rw [lt_div_iff₀ lg]
    linarith only [hy,hb,hc,lg]
  by_contra! h
  let T := primes x y
  have subset : T.filter (fun p => ¬ p ∣ d) ⊆ splitSet d x y := by
    intro p hp
    obtain ⟨e,e'⟩ := mem_filter.mp hp
    obtain ⟨a,b,c⟩ := (mem_filter.mp e).2
    exact mem_filter.mpr ⟨e,e',h p a b c⟩
  have hc : T.card ≤ (splitSet d x y).card + 8 := by
    have he := card_filter_add_card_filter_not (s := T) (fun p => p ∣ d)
    have hb := bad_count d hd x y hx ds
    have he' := card_le_card subset
    unfold T at *
    omega
  have hh : ((primes x y).card:ℝ) ≤ (splitSet d x y).card + (8:ℝ) := by
    exact_mod_cast hc
  linarith only [v,h₁,h₂,hh,hmain]

theorem scale {F : LFamily} (gm : PrimeIdeal) (g : SquarefreeGRH F)
    (n : ℕ) (hn : 135*10^32 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 6400000000 ≤ p ∧ 47240*p^3 ≤ n ∧ n ≤ 50580*p^3 ∧
      ¬ IsSquare (-(normD n:ZMod p)) := by
  let x := ((n:ℝ)/50580)^((↑(3:ℕ):ℝ)⁻¹)
  let y := 1023*x/1000
  have xe : x^3 = (n:ℝ)/50580 :=
    Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have xp : 0 ≤ x := by unfold x; positivity
  have xl : 6400000000 ≤ x := by
    apply (pow_le_pow_iff_left₀ (by norm_num) xp (by decide : (3:ℕ) ≠ 0)).mp
    rw [xe]
    have hh : 135*(10:ℝ)^32 ≤ n := by exact_mod_cast hn
    linarith
  have ye : 1000*y = 1023*x := by unfold y; ring
  have he : L (4*normD n) ≤ 7.3*Real.log x := by
    have hn' : (n:ℝ) = 50580*x^3 := by linarith
    have hl : 1 ≤ x^6 := one_le_pow₀ (by linarith)
    have a : (↑(4*normD n):ℝ) ≤ 2500000000000*x^6 := by
      unfold normD
      push_cast
      rw [hn']
      linarith only [hl]
    have t := Real.log_le_log (by unfold normD; positivity) a
    have ht : 0 < x := by linarith
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at t
    have u := highLog (x := 2500000000000) (y := 1) (k := 29) (n := 1)
      (by decide) (by decide) (by decide +kernel)
    norm_num [L] at u
    unfold L
    push_cast at t ⊢
    linarith only [t,u,(log_scale xl).1]
  obtain ⟨p,hp,h₁,h₂,e⟩ := inert_exists gm g (normD n) (by unfold normD; omega)
    x y (by linarith) ye he
  have pl : (6400000000:ℝ) ≤ p := xl.trans h₁.le
  have lo : (47240:ℝ)*(p:ℝ)^3 ≤ n := by
    have l := pow_le_pow_left₀ (by positivity) h₂ 3
    unfold y at l
    linarith only [l,xe,Nat.cast_nonneg (α := ℝ) n]
  have hi : (n:ℝ) ≤ 50580*(p:ℝ)^3 := by
    linarith only [pow_le_pow_left₀ xp h₁.le 3,xe]
  refine ⟨p,hp,by exact_mod_cast pl,by exact_mod_cast lo,by exact_mod_cast hi,?_⟩
  exact e

end Pollock.Even
