module

public import Pollock.Sharp.Weights

/-! Concrete series for the two Poisson estimates. The normalized beta
    factor is uniquely determined by its bounded recurrence. The other
    series is the tail starting at the third term, multiplied by 1600. -/
@[expose] public section
noncomputable section
namespace Pollock.Sharp.Series

def ratio (t : ℝ) (j : ℕ) := (j+1:ℕ)/(t+(j+1:ℕ))

def term (t : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 1/2
  | m+1 => (ratio t j/2) * term t (j+1) m

def B (t : ℝ) (j : ℕ) := ∑' m, term t j m

theorem ratio_interval {t : ℝ} (ht : 0 < t) (j : ℕ) :
    0 ≤ ratio t j ∧ ratio t j ≤ 1 := by
  unfold ratio
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem term_bounds {t : ℝ} (ht : 0 < t) (j m : ℕ) :
    0 ≤ term t j m ∧ term t j m ≤ 1/2*(1/2:ℝ)^m := by
  induction m generalizing j with
  | zero => norm_num [term]
  | succ m ih =>
    obtain ⟨p,q⟩ := ih (j+1)
    obtain ⟨a,b⟩ := ratio_interval ht j
    rw [term,pow_succ]
    constructor
    · positivity
    · have e := mul_le_mul (div_le_div_of_nonneg_right b (by norm_num : (0:ℝ) ≤ 2))
        q p (by norm_num)
      linarith only [e]

theorem summable {t : ℝ} (ht : 0 < t) (j : ℕ) : Summable (term t j) :=
  Summable.of_nonneg_of_le (fun m => (term_bounds ht j m).1) (fun m => (term_bounds ht j m).2)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (1/2))

theorem bounds (t : ℝ) (ht : 0 < t) (j : ℕ) : 0 ≤ B t j ∧ B t j ≤ 1 := by
  refine ⟨tsum_nonneg fun m => (term_bounds ht j m).1,?_⟩
  have e := (summable ht j).tsum_le_tsum (fun m => (term_bounds ht j m).2)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (1/2))
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at e
  norm_num at e
  exact e

theorem step (t : ℝ) (ht : 0 < t) (j : ℕ) :
    B t j = (1+ratio t j*B t (j+1))/2 := by
  unfold B
  rw [(summable ht j).tsum_eq_zero_add]
  simp only [term,tsum_mul_left]
  ring

theorem unique (f : ℕ → ℝ) {t : ℝ} (ht : 0 < t) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    (hs : ∀ j, f j = (1+ratio t j*f (j+1))/2) (j : ℕ) : f j = B t j := by
  have est (m : ℕ) : |f j-B t j| ≤ (1/2:ℝ)^m := by
    induction m generalizing j with
    | zero =>
      rw [pow_zero,abs_le]
      constructor <;> linarith [hf j,bounds t ht j]
    | succ m ih =>
      rw [hs j,step t ht j,show (1+ratio t j*f (j+1))/2-(1+ratio t j*B t (j+1))/2 =
        ratio t j * (f (j+1)-B t (j+1)) / 2 by ring,abs_div,abs_mul,
        abs_of_nonneg (ratio_interval ht j).1,abs_of_pos (by norm_num : (0:ℝ)<2),pow_succ]
      have h := mul_le_mul (ratio_interval ht j).2 (ih (j+1)) (abs_nonneg _) (by norm_num)
      linarith only [h]
  have a : |f j-B t j| ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) est
  exact sub_eq_zero.mp (abs_nonpos_iff.mp a)

def bracket (n : ℕ) (z : ℝ) (j : ℕ) :=
  z/(j+z) - (n:ℝ)/1600 * (z/(j+2-z))

def Eterm (n : ℕ) (z : ℝ) (j : ℕ) :=
  (j+3:ℝ)*(1/40:ℝ)^j * bracket n z (j+2)

def E (n : ℕ) (z : ℝ) := ∑' j, Eterm n z j

theorem bracket_bounds {n : ℕ} (hn : n ≤ 1600) {z : ℝ} (hz : 0 < z) (hu : z ≤ 1)
    (j : ℕ) : 0 ≤ bracket n z j ∧ bracket n z j ≤ 1 := by
  have hp : 0 < (j:ℝ)+2-z := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have he : (n:ℝ)/1600 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast hn
  have a : z/(j+2-z) ≤ z/(j+z) := div_le_div_of_nonneg_left hz.le (by positivity) (by linarith)
  have b := mul_le_mul he a (by positivity) (by norm_num)
  have c : z/(j+z) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  unfold bracket
  exact ⟨by linarith only [b],(sub_le_self _ (by positivity)).trans c⟩

theorem E_bound {n : ℕ} (hn : n ≤ 1600) {z : ℝ} (hz : 0 < z) (hu : z ≤ 1)
    (j : ℕ) : 0 ≤ Eterm n z j ∧ Eterm n z j ≤ 3*(1/20:ℝ)^j := by
  have hp : (j:ℝ)+3 ≤ 3*(2:ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih => rw [Nat.cast_succ,pow_succ]; linarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨a,b⟩ := bracket_bounds hn hz hu (j+2)
  unfold Eterm
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 3*2^j*(1/40:ℝ)^j*1 := mul_le_mul (by gcongr) b a (by positivity)
    _ = _ := by rw [mul_one,mul_assoc,← mul_pow];norm_num

theorem E_summable {n : ℕ} (hn : n ≤ 1600) {z : ℝ} (hz : 0 < z) (hu : z ≤ 1) :
    Summable (Eterm n z) :=
  Summable.of_nonneg_of_le (fun m => (E_bound hn hz hu m).1) (fun m => (E_bound hn hz hu m).2)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/20) (by norm_num)).mul_left 3)

theorem tail (n : ℕ) (_ : 0 < n) (hn : n ≤ 1600) (z : ℝ) (hz : 0 < z) (hu : z ≤ 1) :
    0 ≤ E n z ∧ E n z ≤ 4 := by
  refine ⟨tsum_nonneg fun m => (E_bound hn hz hu m).1,?_⟩
  have e := (E_summable hn hz hu).tsum_le_tsum (fun m => (E_bound hn hz hu m).2)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/20) (by norm_num)).mul_left 3)
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at e
  exact e.trans (by norm_num)

def concrete : Kernels := ⟨B,bounds,step,E,tail⟩

def whole (n : ℕ) (z : ℝ) (j : ℕ) :=
  (j+1:ℝ)*(1/40:ℝ)^j * bracket n z j

theorem shifted (n : ℕ) (z : ℝ) (j : ℕ) :
    whole n z (j+2) = (1/1600)*Eterm n z j := by
  unfold whole Eterm
  rw [pow_add]
  push_cast
  ring

theorem edge_series {n : ℕ} (hn : n ≤ 1600) {z : ℝ} (hz : 0 < z) (hu : z ≤ 1) :
    ∑' j, whole n z j = concrete.edge n z := by
  have h : Summable (whole n z) := by
    rw [← summable_nat_add_iff 2]
    simp_rw [shifted]
    exact (E_summable hn hz hu).mul_left (1/1600)
  rw [← h.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  simp_rw [shifted]
  rw [tsum_mul_left]
  change whole n z 0 + whole n z 1 + (1/1600)*E n z = _
  simp only [whole,bracket,Kernels.edge,concrete,Nat.cast_zero,Nat.cast_one,
      zero_add,div_self hz.ne',pow_zero,pow_one]
  rw [show (1:ℝ)+2=3 by norm_num]
  ring

end Pollock.Sharp.Series
