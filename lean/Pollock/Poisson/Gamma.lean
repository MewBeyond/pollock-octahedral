module

public import Pollock.Poisson.Masses

/-! Elementary estimates from the digamma and trigamma series on
    [3/4, 5/4]. The tail comparison telescopes starting at index 2. -/
@[expose] public section
noncomputable section
namespace Pollock.Poisson
open Real MeasureTheory Set Filter Topology Finset Side Sharp

def psi (z : ℝ) (n : ℕ) := 1/((n:ℝ)+1) - 1/((n:ℝ)+z)
def tri (z : ℝ) (n : ℕ) := 1/((n:ℝ)+z)^2

variable {z x : ℝ}

theorem psi_bound (hl : 3/4 ≤ z) (hu : z ≤ 5/4) (h : HasSum (psi z) x) :
    x - Real.eulerMascheroniConstant - log π ≤ -1 := by
  have e (n : ℕ) : psi z n ≤ (1/4)*(1/((n:ℝ)+1)^2) := by
    have hn := Nat.cast_nonneg (α := ℝ) n
    have hz : 0 < z := by linarith
    have h₀ : 1/((n:ℝ)+5/4) ≤ 1/((n:ℝ)+z) := by gcongr
    unfold psi
    refine le_trans (sub_le_sub_left h₀ _) ?_
    field_simp
    linarith
  have a := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [sum_range_one,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,div_zero,sub_zero,Nat.cast_add,Nat.cast_one] at a
  have h' := hasSum_le e h (a.mul_left (1/4))
  have p : 1 ≤ log π := (le_log_iff_exp_le pi_pos).mpr
    (by linarith [pi_gt_d4,exp_one_lt_d9])
  linarith only [h',p,gamma_lower,pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2]

def tail (n : ℕ) := 1 / ((n:ℝ)+7/4)

theorem tele : HasSum (fun n => tail n - tail (n+1)) (4/7) := by
  have h (n : ℕ) : 0 ≤ tail n-tail (n+1) := by
    rw [sub_nonneg,tail,tail]
    gcongr
    omega
  rw [hasSum_iff_tendsto_nat_of_nonneg h]
  simp_rw [sum_range_sub' tail]
  have h' : Tendsto tail atTop (𝓝 0) := by
    unfold tail
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have q := (tendsto_const_nhds (x := tail 0)).sub h'
  have h₀ : tail 0 = 4/7 := by norm_num [tail]
  rw [h₀]
  rwa [sub_zero,h₀] at q

theorem tri_bound (hl : 3/4 ≤ z) (h : HasSum (tri z) x) : x ≤ 2.8 := by
  have hz : 0 < z := by linarith
  have e (n : ℕ) : tri z n ≤ tri (3/4) n := by
    unfold tri
    gcongr
  have u (n : ℕ) : tri z (n+2) ≤ tail n - tail (n+1) := by
    refine (e (n+2)).trans ?_
    unfold tail tri
    push_cast
    have hn := Nat.cast_nonneg (α := ℝ) n
    field_simp
    linarith
  have a := hasSum_le u ((hasSum_nat_add_iff' 2).mpr h) tele
  rw [sum_range_succ,sum_range_one] at a
  have b := e 0
  have c := e 1
  norm_num [tri] at a b c
  linarith

/-- At the edge, z = (1/2 + shift)/2. The values U and V are
    respectively the digamma increment and trigamma value. -/
structure EdgeShifts (a b : ℝ) where
  d : ℕ
  z : Fin d → ℝ
  U : Fin d → ℝ
  V : Fin d → ℝ
  lower : ∀ i, 3/4 ≤ z i
  upper : ∀ i, z i ≤ 5/4
  psiSum : ∀ i, HasSum (psi (z i)) (U i)
  triSum : ∀ i, HasSum (tri (z i)) (V i)
  value : a = ∑ i, (U i - Real.eulerMascheroniConstant - log π)/2
  moment : b = ∑ i, V i/4

theorem edge_bounds {a b : ℝ} (e : EdgeShifts a b) :
    a ≤ -(e.d:ℝ)/2 ∧ b ≤ 0.7*e.d := by
  have u := sum_le_sum (s := univ) (fun i _ =>
    div_le_div_of_nonneg_right (psi_bound (e.lower i) (e.upper i) (e.psiSum i))
      (by norm_num : (0:ℝ) ≤ 2))
  have v := sum_le_sum (s := univ) (fun i _ =>
    div_le_div_of_nonneg_right (tri_bound (e.lower i) (e.triSum i)) (by norm_num : (0:ℝ) ≤ 4))
  have hu := e.value
  have hv := e.moment
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u v
  constructor <;> linarith only [u,v,hu,hv]

end Pollock.Poisson
