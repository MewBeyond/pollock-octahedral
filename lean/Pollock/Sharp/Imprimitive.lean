module

public import Pollock.Hecke

/-! A sharper charge for the imprimitive part. We use the earlier
    monotonicity lemma and re-evaluate the short initial ranges. -/
@[expose] public section
noncomputable section
namespace Pollock.Sharp

def excess (p j : ℕ) := loss p j - 0.42*(j:ℝ)*L p

def allowance : ℕ → ℕ
  | 3 => 6030
  | 5 => 4160
  | 7 => 3020
  | 11 => 2060
  | 13 => 1610
  | 17 => 830
  | 19 => 480
  | _ => 0

theorem finite_powers : ∀ p : Fin 49, p.val.Prime → 3 ≤ p.val → ∀ j : Fin 5,
    1000000^allowance p * ((j.val+1)*p.val^j.val)^20000 ≤
      2718281^allowance p * (geom p j)^20000 * p.val^(4200*j.val) := by
  decide +kernel

theorem small_excess {p j : ℕ} (hp : p.Prime) (ho : 3 ≤ p) (hl : p < 49) (hj : j ≤ 4) :
    excess p j ≤ (allowance p : ℝ)/10000 := by
  have g := geom_pos p j
  have pp : 0 < p := hp.pos
  have h := finite_powers ⟨p,hl⟩ hp ho ⟨j,by omega⟩
  dsimp only at h
  have hh := Lmono (by positivity) h
  rw [Lmul (by positivity) (by positivity), Lmul (by positivity) (by positivity),
      Lmul (by positivity) (by positivity), Lpow, Lpow, Lpow, Lpow, Lpow,
      Lmul (by positivity) (by positivity),Lpow] at hh
  have he := mul_le_mul_of_nonneg_left eApprox.1 (Nat.cast_nonneg (α := ℝ) (allowance p))
  unfold excess loss
  push_cast at hh
  linarith only [hh,he]

theorem excess_step {p j : ℕ} (hp : 3 ≤ p) (h : 49 ≤ p ∨ 4 ≤ j) :
    excess p (j+1) ≤ excess p j := by
  have e := Pollock.excess_step hp h
  unfold Pollock.excess at e
  unfold excess
  push_cast at *
  linarith only [e,Lnonneg (by omega : 0 < p)]

theorem all_excess {p : ℕ} (hp : p.Prime) (ho : 3 ≤ p) (j : ℕ) :
    excess p j ≤ (allowance p : ℝ)/10000 := by
  induction j with
  | zero =>
    simp [excess,loss,geom]
    positivity
  | succ j ih =>
    by_cases h : 49 ≤ p ∨ 4 ≤ j
    · exact (excess_step ho h).trans ih
    · exact small_excess hp ho (by omega) (by omega)

def charged : Finset ℕ := {3,5,7,11,13,17,19}

theorem supported (p : ℕ) (hp : allowance p ≠ 0) : p ∈ charged := by
  unfold allowance at hp
  split at hp <;> simp_all [charged]

theorem missing_cost (a : ℕ) :
    ∑ p ∈ removed a, allowance p =
      flag a 3*6030+flag a 5*4160+flag a 13*1610+flag a 19*480 := by
  unfold removed flag
  rw [Finset.sum_filter]
  norm_num [Finset.sum_insert, allowance]
  split_ifs <;> norm_num

theorem total_charge (S : Finset ℕ) : ∑ p ∈ S, allowance p ≤ 18190 := by
  rw [← Finset.sum_filter_of_ne (p := fun p => p ∈ charged)
    (fun x _ hx => supported x hx)]
  have hh : ∑ p ∈ charged, allowance p = 18190 := by decide +kernel
  rw [← hh]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx => (Finset.mem_filter.mp hx).2) (by intros; omega)

theorem total_savings {m : ℕ} (q : Shape m) :
    (∑ p ∈ q.s.primeFactors, (allowance p : ℝ)/10000) ≤
      1.82 - weighted q.A 0.60 0.41 0.16 0.04 := by
  have d : Disjoint q.s.primeFactors (removed q.A) := by
    apply Finset.disjoint_left.mpr
    intro p h₁ h₂
    exact square_disjoint q h₁ (dvd_mul_of_dvd_right (Finset.mem_filter.mp h₂).2 2)
  have b := total_charge (q.s.primeFactors ∪ removed q.A)
  rw [Finset.sum_union d, missing_cost] at b
  have g := Nat.cast_le (α := ℝ) |>.mpr b
  push_cast at g
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  unfold weighted
  linarith [Nat.cast_nonneg (α := ℝ) (flag q.A 3), Nat.cast_nonneg (α := ℝ) (flag q.A 5),
    Nat.cast_nonneg (α := ℝ) (flag q.A 13), Nat.cast_nonneg (α := ℝ) (flag q.A 19)]

theorem square_inflation {m : ℕ} (q : Shape m) :
    heckeLoss q.s ≤ 0.42*L q.s + 1.82 - weighted q.A 0.60 0.41 0.16 0.04 := by
  have logsum : L q.s = ∑ p ∈ q.s.primeFactors, (q.s.factorization p:ℝ)*L p := by
    conv => lhs; rw [Nat.prod_primeFactors_pow_factorization q.sp.ne']
    unfold L
    rw [Nat.cast_prod, Real.log_prod]
    · simp [Nat.cast_pow, Real.log_pow]
    · intro p hp
      have pp := (Nat.prime_of_mem_primeFactors hp).pos
      positivity
  have bound : ∑ p ∈ q.s.primeFactors, excess p (q.s.factorization p) ≤
      ∑ p ∈ q.s.primeFactors, (allowance p:ℝ)/10000 := by
    apply Finset.sum_le_sum
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun ep => square_disjoint q hp (ep ▸ dvd_mul_right 2 q.A)
    exact all_excess pr (by have := pr.two_le; omega) _
  simp only [excess, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at bound
  rw [← logsum] at bound
  unfold heckeLoss
  linarith only [bound,total_savings q]

end Pollock.Sharp
