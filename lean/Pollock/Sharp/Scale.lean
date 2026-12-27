module

public import Pollock.Sharp.Ideal

/-! Extracting a prime scale from the two prime ideal counts. -/
@[expose] public section
noncomputable section
namespace Pollock.Sharp
open Finset

theorem inert_exists {F : LFamily} (gm : GrenieMolteni) (g : GRH F)
    (d : ℕ) (hd : 0 < d) (x y : ℝ) (hx : 10^13 ≤ x) (hy : 50*y = 51*x)
    (hs : 4*(d:ℝ) ≤ x^7) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p:ℝ) ≤ y ∧ ¬ IsSquare (-(d:ZMod p)) := by
  classical
  have hxy : x ≤ y := by linarith
  have yl : 10^13 ≤ y := hx.trans hxy
  have hp : 0 < y := by linarith
  have hL := (log_scale yl).1
  have lg : 0 < Real.log y := by linarith
  have ys : (1:ℝ) ≤ y^7 := one_le_pow₀ (by linarith)
  have ads : ((↑(4*d):ℝ)) ≤ y^7 := by
    push_cast
    exact hs.trans (pow_le_pow_left₀ (by linarith) hxy 7)
  obtain ⟨M,hm,h₁,h₂⟩ := gm g.dirichlet d hd x y (by linarith) hxy
  have r := gm_bound (n := 1) (D := 1) yl (by decide) (by simpa using ys) (by decide)
  have s := gm_bound (n := 2) yl (by positivity : 0 < 4*d) ads (by decide)
  have hmain : 12*Real.sqrt y * Real.log y + 14 < M := by
    have hb := mul_le_mul_of_nonneg_left (log_scale yl).2 (Real.sqrt_nonneg y)
    rw [← sq, Real.sq_sqrt hp.le] at hb
    have hz : 1 ≤ Real.sqrt y := by
      rw [Real.le_sqrt (by norm_num) hp.le]
      linarith
    have hc : 20*Real.log y ≤ Real.sqrt y * (Real.log y)^2 := by
      calc
        _ ≤ 1*(Real.log y)^2 := by nlinarith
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
  have hc : T.card ≤ (splitSet d x y).card + 7 := by
    have he := card_filter_add_card_filter_not (s := T) (fun p => p ∣ d)
    have hb := bad_count d hd x y hx (by linarith)
    have he' := card_le_card subset
    unfold T at *
    omega
  have hh : ((primes x y).card:ℝ) ≤ (splitSet d x y).card + (7:ℝ) := by
    exact_mod_cast hc
  linarith only [r,s,h₁,h₂,hh,hmain]

def normD (n : ℕ) := 2+243*n^2

theorem scale {F : LFamily} (gm : GrenieMolteni) (g : GRH F)
    (n : ℕ) (hn : 10^44 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 12500000000000 ≤ p ∧ 47500*p^3 ≤ n ∧ n ≤ 50580*p^3 ∧
      ¬ IsSquare (-(normD n:ZMod p)) := by
  let x := ((n:ℝ)/50580)^((↑(3:ℕ):ℝ)⁻¹)
  let y := 51*x/50
  have xe : x^3 = (n:ℝ)/50580 :=
    Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have xp : 0 ≤ x := by unfold x; positivity
  have xl : 12500000000000 ≤ x := by
    apply (pow_le_pow_iff_left₀ (by norm_num) xp (by decide : (3:ℕ) ≠ 0)).mp
    rw [xe]
    have hh : (10:ℝ)^44 ≤ n := by exact_mod_cast hn
    linarith
  have ye : 50*y = 51*x := by unfold y; ring
  have he : 4*(normD n:ℝ) ≤ x^7 := by
    have hn' : (n:ℝ) = 50580*x^3 := by linarith
    have hl : 1 ≤ x^6 := one_le_pow₀ (by linarith)
    have a := mul_le_mul_of_nonneg_right xl (by positivity : 0 ≤ x^6)
    unfold normD
    push_cast
    rw [hn']
    linarith only [hl,a]
  obtain ⟨p,hp,h₁,h₂,e⟩ := inert_exists gm g (normD n) (by unfold normD; omega)
    x y (by linarith) ye he
  have pl : (12500000000000:ℝ) ≤ p := xl.trans h₁.le
  have lo : (47500:ℝ)*(p:ℝ)^3 ≤ n := by
    have l := pow_le_pow_left₀ (by positivity) h₂ 3
    unfold y at l
    linarith only [l,xe,Nat.cast_nonneg (α := ℝ) n]
  have hi : (n:ℝ) ≤ 50580*(p:ℝ)^3 := by
    linarith only [pow_le_pow_left₀ xp h₁.le 3,xe]
  refine ⟨p,hp,by exact_mod_cast pl,by exact_mod_cast lo,by exact_mod_cast hi,?_⟩
  exact e

end Pollock.Sharp
