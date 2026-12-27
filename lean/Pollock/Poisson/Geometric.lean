module

public import Pollock.Poisson.Masses
public import Pollock.Poisson.Central

/-! Integrate the geometric expansion of the majorant termwise.
    The two frequencies have the same difference at every index. -/
@[expose] public section
noncomputable section
namespace Pollock.Poisson
open Real MeasureTheory Set Filter Topology Side Sharp

def atom (z : ℝ) (j : ℕ) (a : ℝ) :=
  ((j:ℝ)+1)*(radius (((j:ℝ)+z)*bandwidth) a-radius (((j:ℝ)+2-z)*bandwidth) a)

theorem shifted (l a z : ℝ) (j : ℕ) :
    radius (((j:ℝ)+z)*l) a = (radius l a)^j * radius (z*l) a := by
  rw [←radius_mul,radius,radius,radius,←exp_add]
  congr 1
  ring

variable {z a : ℝ}

theorem atom_pos (hz : z ≤ 1) (ha : 0 < a) (j : ℕ) : 0 ≤ atom z j a := by
  unfold atom
  have hl := bandwidth_pos
  apply mul_nonneg (by positivity)
  rw [sub_nonneg,radius,radius,exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hl.le) ha.le

theorem geometric (hz : z < 1) (ha : 0 < a) :
    HasSum (fun j => atom z j a) (edge.transform bandwidth a (z*bandwidth)) := by
  have hl := bandwidth_pos
  obtain ⟨hr,hs⟩ := radius_bounds hl ha
  have e : ‖radius bandwidth a‖ < 1 := by rwa [Real.norm_of_nonneg hr.le]
  have t := hasSum_choose_mul_geometric_of_norm_lt_one 1 e
  simp only [Nat.choose_one_right,Nat.cast_add,Nat.cast_one] at t
  have v := t.mul_left (radius (z*bandwidth) a-radius ((2-z)*bandwidth) a)
  rw [transform,ite_eq_left (show z*bandwidth < bandwidth by nlinarith),
      sign,neg_one_mul,←sub_eq_add_neg,numerator,div_eq_mul_one_div]
  refine v.congr_fun fun j => ?_
  rw [atom,add_sub_assoc,shifted,shifted bandwidth a (2-z) j]
  ring

theorem whole_sum {n : ℕ} (hn : n ≤ 1600) (hz : 0 < z) (hu : z ≤ 1) :
    HasSum (Series.whole n z) (Series.concrete.edge n z) := by
  rw [←Series.edge_series hn hz hu]
  apply Summable.hasSum
  rw [←summable_nat_add_iff 2]
  simp_rw [Series.shifted]
  exact (Series.E_summable hn hz hu).mul_left (1/1600)

theorem edge_pos {n : ℕ} (hn : n < 1600) (hz : 0 < z) (hu : z < 1) :
    0 < Series.concrete.edge n z := by
  rw [←Series.edge_series hn.le hz hu.le]
  apply (whole_sum hn.le hz hu.le).summable.tsum_pos _ 0
  · simp only [Series.whole,Series.bracket,Nat.cast_zero,zero_add,div_self hz.ne',
      pow_zero,one_mul]
    have e : (n:ℝ)/1600 < 1 := (div_lt_one (by norm_num)).mpr (by exact_mod_cast hn)
    have he : z/(2-z) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    exact sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) he) e)
  · intro j
    have t := (Series.bracket_bounds hn.le hz hu.le j).1
    unfold Series.whole
    positivity

theorem endpoints {n : ℕ} (hn : 0 < n) (ht : z*bandwidth = L n) :
    radius (z*bandwidth) (1/2) = 1/Real.sqrt n ∧
    radius ((2-z)*bandwidth) (1/2) = ((n:ℝ)/1600)/Real.sqrt n := by
  have e : exp (L n) = n := exp_log (by positivity)
  have h : 0 < (n:ℝ) := by positivity
  have hb : radius (z*bandwidth) (1/2) = 1/Real.sqrt n := by
    rw [ht,radius,exp_neg,one_div_mul_eq_div,exp_half,e,one_div]
  refine ⟨hb,?_⟩
  rw [← numerator,initial_radius,ht,one_div_mul_eq_div,exp_half,e]
  have hs := Real.sq_sqrt h.le
  field_simp
  linarith only [hs]

theorem atom_eval {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hz : 0 < z) (hu : z < 1)
    (ht : z*bandwidth = L n) (j : ℕ) :
    Eval (1/2) (fun a => L n/(k*Real.sqrt n)*atom z j a)
      (Series.whole n z j / ((n:ℝ)*k)) := by
  have hb := bandwidth_pos
  have hp : 0 < (j:ℝ)+2-z := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have f := radius_integral (show 0 < ((j:ℝ)+z)*bandwidth by positivity) (1/2)
  have g := radius_integral (mul_pos hp hb) (1/2)
  apply (((f.sub g).scale ((j:ℝ)+1)).scale (L n/(k*Real.sqrt n))).change
  · exact fun _ _ => rfl
  · obtain ⟨u,v⟩ := endpoints hn ht
    rw [shifted,show (j:ℝ)+2-z=j+(2-z) by ring,shifted bandwidth _ (2-z) j,
      initial_radius,u,v,←ht,Series.whole,Series.bracket]
    have hp' : 0 < (j:ℝ)+(2-z) := by linarith
    have h₂ : 0 < 2-z := by linarith
    field_simp
    ring_nf
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    ring

theorem edge_term {n k : ℕ} (hn : 1 < n) (hu : n < 1600) (hk : 0 < k) :
    Eval (1/2) (coefficient edge 1600 n k) (Series.concrete.D n k) := by
  let z := unitRatio 1600 n
  have hz : 0 < z := (interval hn hu).2.2.1
  have hl := bandwidth_pos
  have he : z*bandwidth = L n := div_mul_cancel₀ _ hl.ne'
  have h' : z < 1 := by
    have v : L n < L 1600 := Real.log_lt_log (by exact_mod_cast (show 0 < n by omega))
      (by exact_mod_cast hu)
    exact (div_lt_one hl).mpr v
  have hp : 0 < n := by omega
  apply Eval.infinite (fun j a => L n/(k*Real.sqrt n)*atom z j a)
    (fun j => Series.whole n z j/((n:ℝ)*k)) (atom_eval hp hk hz h' he)
  · exact (whole_sum hu.le hz h'.le).div_const _
  · exact div_pos (edge_pos hu hz h') (by positivity)
  · intro j a ha
    exact mul_nonneg (div_nonneg (Chandee.Lpos hn).le (by positivity))
      (atom_pos h'.le (by linarith : 0 < a) j)
  · intro a ha
    have h := (geometric h' (by linarith : 0 < a)).mul_left (L n/(k*Real.sqrt n))
    rw [he] at h
    exact h

end Pollock.Poisson
