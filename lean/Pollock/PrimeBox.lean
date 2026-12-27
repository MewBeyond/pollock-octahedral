module

public import Pollock.Curve
public import Pollock.Eight
public import Pollock.Hundred
public import Pollock.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A second eight-term proof. Only this route uses an analytic interface.
    The intersection with the line is retained on the conic at level zero. -/
@[expose] public section
noncomputable section
namespace Pollock.PrimeBox

def Allowed (p l u v : ℕ) : Prop :=
  0 < u ∧ 25*u < 17*p ∧ 0 < v ∧ 25*v < 17*p ∧ u ≡ 0 [MOD 4] ∧ v ≡ l [MOD 4] ∧
  raw u + raw v ≡ 3*l [MOD p] ∧
  (p ∣ l → 2*u^2+2*v^2+1 ≡ 2*u*v [MOD p])

def points (p l : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range p) ×ˢ (Finset.range p)).filter fun w => Allowed p l w.1 w.2

def ShortPrime : Prop := ∀ n : ℕ, 10^31 ≤ n → ∃ p : ℕ,
  Nat.Prime p ∧ n ≤ p^3 ∧ 100^3*p^3 ≤ 101^3*n

def Lehmer : Prop := ∀ p l : ℕ, Nat.Prime p → 20000000000 ≤ p →
  |((points p l).card : ℝ) - 0.0289*((p:ℝ)+1)| ≤ 6.0003*Real.sqrt p*(L p)^2

theorem log_ceiling : L 20000000000 ≤ 24 := by
  have h := highLog (x := 20000000000) (y := 1) (k := 24) (n := 1) (by decide)
    (by decide) (by decide +kernel)
  norm_num at h
  exact h

theorem uniform_log {p : ℕ} (hp : 20000000000 ≤ p) :
    141421*(L p)^2 ≤ 576*Real.sqrt p := by
  let a := (20000000000:ℝ)
  let t := Real.sqrt (Real.sqrt ((p:ℝ)/a))
  have ha : 0 < a := by unfold a; norm_num
  have e : a ≤ (p:ℝ) := by unfold a; exact_mod_cast hp
  have hp' := ha.trans_le e
  have ratio := (one_le_div ha).mpr e
  have ht : (1:ℝ) ≤ t := by
    have i := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ratio)
    simpa [t] using i
  have ht' := zero_lt_one.trans_le ht
  have hlog := Real.log_le_sub_one_of_pos ht'
  unfold t at hlog
  rw [Real.log_sqrt (by positivity),Real.log_sqrt (by positivity),
    Real.log_div hp'.ne' ha.ne'] at hlog
  have ce : Real.log a ≤ 24 := by simpa [L,a] using log_ceiling
  have e1 : L p ≤ 24*t := by
    unfold L
    change (Real.log p-Real.log a)/2/2 ≤ t-1 at hlog
    linarith
  have e2 := pow_le_pow_left₀ (Lnonneg (show 0 < p by omega)) e1 2
  have hr : t^2*Real.sqrt a = Real.sqrt p := by
    unfold t
    rw [Real.sq_sqrt (by positivity), Real.sqrt_div hp'.le,
      div_mul_cancel₀ _ (Real.sqrt_pos_of_pos ha).ne']
  have hsq : (141421:ℝ) ≤ Real.sqrt a := by
    exact (Real.le_sqrt (by norm_num) ha.le).mpr (by unfold a; norm_num)
  have h := (mul_le_mul_of_nonneg_left hsq (sq_nonneg t)).trans hr.le
  linarith

theorem positive {p : ℕ} (hp : 20000000000 ≤ p) :
    6.0003*Real.sqrt p*(L p)^2 < 0.0289*((p:ℝ)+1) := by
  have h := mul_le_mul_of_nonneg_left (uniform_log hp) (Real.sqrt_nonneg p)
  rw [← mul_assoc, mul_comm (Real.sqrt p) 141421] at h
  have hs : (Real.sqrt p)^2 = p := Real.sq_sqrt (by positivity)
  linarith only [hs,h,Nat.cast_nonneg (α := ℝ) p]

theorem found (w : Lehmer) {p : ℕ} (prime : Nat.Prime p) (hp : 20000000000 ≤ p)
    (l : ℕ) : ∃ u v, Allowed p l u v := by
  classical
  have h := (abs_le.mp (w p l prime hp)).1
  have hc : 0 < ((points p l).card : ℝ) := by linarith [positive hp]
  have hn : 0 < (points p l).card := by exact_mod_cast hc
  obtain ⟨⟨u,v⟩,hh⟩ := Finset.card_pos.mp hn
  exact ⟨u,v,(Finset.mem_filter.mp hh).2⟩

theorem prime_reduction (s : ShortPrime) (w : Lehmer) (n : ℕ) (hn : 10^31 ≤ n) :
    Rep 8 n := by
  obtain ⟨p,pr,hnp,hpn⟩ := s n hn
  have hp : 20000000000 ≤ p := by
    by_contra! e
    have h := Nat.pow_le_pow_left (Nat.le_of_lt e) 3
    omega
  have ho := pr.eq_two_or_odd.resolve_left (by omega)
  have e := doubleBase ho
  obtain ⟨u,v,_,hu,_,hv,h₄,h₄',hr,_⟩ := found w pr hp (n-base p)
  have pu := Nat.pow_le_pow_left hu.le 3
  have pv := Nat.pow_le_pow_left hv.le 3
  rw [mul_pow,mul_pow] at pu pv
  have lin : 100*p ≤ p^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right p ((by decide : 100 ≤ (10:ℕ)^2).trans
      (Nat.pow_le_pow_left (by omega) 2))
  have left : base p+(oct u+oct v) ≤ n := by
    have a := triple u
    have b := triple v
    unfold raw at a b
    linarith only [a,b,e,hu,hv,pu,pv,lin,hpn,Nat.zero_le p]
  apply pairReduction ho left _ (by omega)
  have hc₄ := pr.coprime_iff_not_dvd.mpr (show ¬p ∣ 4 from fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 4) h
    omega)
  have hc₃ := pr.coprime_iff_not_dvd.mpr (show ¬p ∣ 3 from fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega)
  have hmod : oct u + oct v ≡ n-base p [MOD 4*p] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc₄.symm).mp
    constructor
    · simpa only [zero_add] using ((oct_mod_four u).trans h₄).add ((oct_mod_four v).trans h₄')
    · apply Nat.ModEq.cancel_left_of_coprime hc₃
      rw [mul_add,triple,triple]
      exact hr
  simpa only [Nat.add_sub_of_le (show base p ≤ n by omega)] using hmod.add_left (base p)

theorem alternative (s : ShortPrime) (w : Lehmer) (n : ℕ) : Rep 8 n := by
  by_cases hn : 10^31 ≤ n
  · exact prime_reduction s w n hn
  by_cases hs : n ≤ 65285683
  · exact (initial_seven n (by omega) hs).pad
  exact raw_finite n (by omega) (by omega)

end Pollock.PrimeBox
