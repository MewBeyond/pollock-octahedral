module

public import Pollock.Edge
public import Pollock.Central

/-! Simultaneous estimates at the spherical odd primes. The adjoint and
    twisted degree-two Euler factors have to use the same Satake roots. -/
@[expose] public section
noncomputable section
namespace Pollock.Chandee

open Finset

def testPrime (p : ℕ) : Bool :=
  2 < p && (List.range 64).all (fun d => d < 2 || p < d*d || p%d != 0)

theorem test_sound {p : ℕ} (h : p ≤ 4000) (e : testPrime p = true) :
    2 < p ∧ p.Prime := by
  simp only [testPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Bool.or_eq_true,bne_iff_ne] at e
  refine ⟨e.1,Nat.prime_def_le_sqrt.mpr ⟨e.1.le,?_⟩⟩
  intro d hd hh hp
  have hs : p.sqrt < 64 := Nat.sqrt_lt.mpr (by omega)
  have ht := (Nat.mul_self_le_mul_self hh).trans (Nat.sqrt_le p)
  have := e.2 d (by omega)
  have := Nat.mod_eq_zero_of_dvd hp
  omega

def fifthStep (n k a : ℕ) := if (a+k)^5*n^6 ≤ scale^5 then a+k else a

def fifthSearch (n : ℕ) :=
  let f := fifthStep n
  let a := f 2097152 (f 4194304 (f 8388608 (f 16777216 (f 33554432 (f 67108864 0)))))
  let b := f 32768 (f 65536 (f 131072 (f 262144 (f 524288 (f 1048576 a)))))
  let c := f 512 (f 1024 (f 2048 (f 4096 (f 8192 (f 16384 b)))))
  let d := f 8 (f 16 (f 32 (f 64 (f 128 (f 256 c)))))
  f 1 (f 2 (f 4 d))

def fifth (n : ℕ) :=
  let a := fifthSearch n
  if a^5*n^6 ≤ scale^5 then a else 0

def den : ℕ := 1000 * 10000 * 4096

def quadratic (p : ℕ) :=
  4*fifth p*(den + 235*6931*bits p) / den

def minimum (t c : ℕ) :=
  if t ≤ 2*c then (4*c*t-t*t)/(4*c) else c

def credit (p : ℕ) := minimum (down 4000 p 1) (quadratic p)

def sumCredit := ∑ p ∈ range 4001, if testPrime p then credit p else 0

set_option maxRecDepth 16000 in
theorem certificate_credit : sumCredit = 530865124 := by decide +kernel

theorem small_credit :
    credit 3 = 77434602 ∧ credit 5 = 52030425 ∧
    credit 13 = 23701406 ∧ credit 19 = 17013715 := by decide +kernel

theorem fifth_le {n : ℕ} (hn : 0 < n) : (fifth n:ℝ) ≤ scale * Edge.w n := by
  have eq : fifth n^5*n^6 ≤ scale^5 := by
    unfold fifth
    dsimp only
    split
    · assumption
    · simp
  have h : (fifth n:ℝ)^5*n^6 ≤ (scale:ℝ)^5 := by exact_mod_cast eq
  have he : 0 < Edge.w n := by unfold Edge.w; positivity
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (5:ℕ) ≠ 0 by decide)).mp
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^6 by positivity)
  rw [mul_pow,mul_assoc,Edge.pow5 (by positivity),mul_one]
  exact h

theorem quadratic_le {p : ℕ} (hp : p.Prime) :
    (quadratic p:ℝ) ≤ scale * (4*Edge.cost p) := by
  have e : (quadratic p:ℝ)*den ≤ 4*(fifth p:ℝ)*(den+235*6931*(bits p:ℝ)) := by
    exact_mod_cast Nat.div_mul_le_self (4*fifth p*(den+235*6931*bits p)) den
  have d : 0 < (den:ℝ) := by norm_num [den]
  have h₁ : 0.6931 ≤ L 2 := by unfold L; push_cast; linarith only [Real.log_two_gt_d9]
  have h₂ : 0.6931*(bits p:ℝ) ≤ 4096*L p := by
    linarith only [(bits_bounds hp.pos).1,mul_le_mul_of_nonneg_right h₁
      (Nat.cast_nonneg (α := ℝ) (bits p))]
  have h₃ : (den:ℝ)+235*6931*(bits p:ℝ) ≤ den*(1+Edge.J*L p) := by
    rw [show (den:ℝ) = 40960000000 by norm_num [den]]
    linarith only [h₂,mul_le_mul_of_nonneg_right Edge.J_lower (Lnonneg hp.pos)]
  rw [Edge.prime_cost hp]
  apply le_of_mul_le_mul_right _ d
  refine e.trans ?_
  have h₄ := mul_le_mul (fifth_le hp.pos) h₃ (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) (Edge.w_nonneg _ (Nat.cast_nonneg _)))
  linarith only [h₄]

theorem minimum_le (t c : ℕ) (z : ℝ) (hz : z ≤ 1) :
    (minimum t c:ℝ) ≤ (1-z)*t+c*z^2 := by
  by_cases hc : c = 0
  · rw [hc]
    have he : minimum t 0 = 0 := by simp [minimum]
    rw [he]
    push_cast
    simpa using mul_nonneg (sub_nonneg.mpr hz) (Nat.cast_nonneg (α := ℝ) t)
  unfold minimum
  split
  · rename_i h
    have h' : t*t ≤ 4*c*t := Nat.mul_le_mul_right _ (by omega)
    have u := Nat.cast_le (α := ℝ) |>.mpr (Nat.div_mul_le_self (4*c*t-t*t) (4*c))
    rw [Nat.cast_mul,Nat.cast_sub h'] at u
    push_cast at u
    apply le_of_mul_le_mul_right _ (show 0 < 4*(c:ℝ) by positivity)
    linarith only [u,sq_nonneg (2*(c:ℝ)*z-t)]
  · rename_i h
    have e : (2:ℝ)*c ≤ t := by exact_mod_cast (by omega : 2*c ≤ t)
    linarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hz),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (sq_nonneg (1-z))]

def creditR (p : ℕ) := (credit p:ℝ)/scale

theorem on_prime {p : ℕ} (hp : p.Prime) (hx : p ≤ 4000) {z : ℝ} (hz : z ≤ 1)
    {c : ℕ → ℝ} (hc : 4*z^2 ≤ 1+c p) :
    creditR p ≤ (1-z)*V 4000 p 1 + Edge.gain c p := by
  have hs : 0 < (scale:ℝ) := by exact_mod_cast scale_pos
  have h := V_lower (by decide : 1 < 4000) hp.pos hx (by decide : 0 < 1)
  have t := (div_le_iff₀ hs).mp h
  have a := mul_le_mul_of_nonneg_left t (sub_nonneg.mpr hz)
  have b := mul_le_mul_of_nonneg_right (quadratic_le hp) (sq_nonneg z)
  have d := mul_le_mul_of_nonneg_right hc (mul_nonneg (Edge.cost_nonneg p) hs.le)
  unfold creditR credit Edge.gain
  rw [div_le_iff₀ hs]
  linarith only [a,b,d,minimum_le (down 4000 p 1) (quadratic p) z hz]

def primes : Finset ℕ := (range 4001).filter (fun p => 2 < p ∧ p.Prime)

theorem mem_primes {p : ℕ} : p ∈ primes ↔ p ≤ 4000 ∧ 2 < p ∧ p.Prime := by
  simp only [primes,mem_filter,mem_range,Nat.lt_succ_iff]

theorem total_credit : 5.308 ≤ ∑ p ∈ primes, creditR p := by
  have h : (sumCredit:ℝ)/scale ≤ ∑ p ∈ primes, creditR p := by
    unfold sumCredit primes creditR
    rw [Nat.cast_sum,div_eq_mul_inv,sum_mul,sum_filter]
    simp_rw [← div_eq_mul_inv]
    refine sum_le_sum fun i hi => ?_
    split
    · rename_i h
      rw [ite_eq_left (test_sound (Nat.le_of_lt_succ (mem_range.mp hi)) h)]
    · simp only [Nat.cast_zero,zero_div]
      split <;> positivity
  refine le_trans ?_ h
  rw [certificate_credit]
  norm_num [scale]

theorem removed_credit (A : ℕ) : ∑ p ∈ removed A, creditR p ≤
    weighted A 0.775 0.521 0.238 0.171 := by
  rw [four_sum]
  obtain ⟨a,b,c,d⟩ := small_credit
  apply weighted_mono <;> norm_num [creditR,a,b,c,d,scale]

end Pollock.Chandee
