module

public import Pollock.Sharp.Arch
public import Pollock.Sharp.Sum

/-! Each spherical bad place lowers the conductor of the newform.
    We charge this improvement once, including the adjoint. -/
@[expose] public section
noncomputable section
namespace Pollock.Even
open Finset Sharp

def rebate (q p : ℕ) : ℝ := if p ∣ q then 0 else 0.15 * L p

theorem omitted {q A : ℕ} (hp : 0 < q) (ha : 0 < A) (hq : q ∣ 2*A) :
    (∑ p ∈ removed A, rebate q p) ≤ 0.15*(L 2 + L A - L q) := by
  obtain ⟨k,hk⟩ := hq
  have kp : 0 < k := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at hk; omega
  let s := (removed A).filter fun p => ¬ p ∣ q
  have sub : s ⊆ k.primeFactors := by
    intro p h
    obtain ⟨t,he⟩ := mem_filter.mp h
    have pr := (Chandee.four_primes t).2.1
    have u : p ∣ 2*A := dvd_mul_of_dvd_right (mem_filter.mp t).2 _
    rw [hk] at u
    exact Nat.mem_primeFactors.mpr ⟨pr,(pr.dvd_mul.mp u).resolve_left he,kp.ne'⟩
  have a : (∏ p ∈ s, p) ≤ k := by
    refine le_trans ?_ (Nat.le_of_dvd kp (Nat.prod_primeFactors_dvd k))
    exact prod_le_prod_of_subset_of_one_le sub (fun _ h _ => (Nat.prime_of_mem_primeFactors h).one_lt.le)
  have ppos : ∀ p ∈ s, 0 < p := fun _ h => (Nat.prime_of_mem_primeFactors (sub h)).pos
  have e := Lmono (prod_pos ppos) a
  have le : L (∏ p ∈ s, p) = ∑ p ∈ s, L p := by
    unfold L
    rw [Nat.cast_prod,Real.log_prod (fun i hi => by exact_mod_cast (ppos i hi).ne')]
  rw [le] at e
  have b := congrArg L hk
  rw [Lmul (by decide) ha,Lmul hp kp] at b
  have c : (∑ p ∈ removed A, rebate q p) = 0.15 * ∑ p ∈ s, L p := by
    unfold rebate s
    rw [mul_sum,sum_filter]
    simp only [ite_not]
  rw [c]
  linarith only [e,b]

theorem rate_floor : 0.15 ≤ growth 121/2 + edgeRate := by
  have h := highLog (x := 121) (y := 1) (k := 48) (n := 10)
    (by decide) (by decide) (by decide +kernel)
  have k := highLog (x := 1600) (y := 1) (k := 74) (n := 10)
    (by decide) (by decide) (by decide +kernel)
  have l := Chandee.log_lo (x := 40) (y := 39) (k := 25) (d := 1000)
    (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h k l
  have g : 0.288 ≤ growth 121 := by
    rw [growth,le_div_iff₀ (Chandee.Lpos (by decide))]
    linarith only [h,Real.log_two_gt_d9]
  have e : 0.006 ≤ edgeRate := by
    rw [edgeRate,le_div_iff₀ (Chandee.Lpos (by decide))]
    linarith only [k,l]
  linarith

theorem total_level {q A D : ℕ} (hp : 0 < q) (ha : 0 < A) (hq : q ∣ 2*A)
    (hc : q ∣ 14820) (hd : 0 < D) :
    centralCost 121 (L q/2) + centralCost 900 (L D) + edgeRate*(L q+L D) +
      (∑ p ∈ removed A, rebate q p) ≤ 0.46+0.211*L D-0.15*(8.90-L A) := by
  have b := total_cost D hd
  have d := mul_le_mul_of_nonneg_right rate_floor
    (sub_nonneg.mpr (Lmono hp (Nat.le_of_dvd (by decide) hc)))
  have l := lowLog (x := 7410) (y := 1) (k := 890) (n := 100)
    (by decide) (by decide) (by decide +kernel)
  norm_num at l
  have m := Lmul (by decide : 0 < 2) (by decide : 0 < 7410)
  change L 14820 = L 2 + L 7410 at m
  unfold Sharp.cost centralCost at b
  unfold centralCost
  linarith only [l,m,b,d,omitted hp ha hq]

end Pollock.Even
