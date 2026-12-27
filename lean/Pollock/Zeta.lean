module

public import Pollock.ZetaGrid
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SumIntegralComparisons

/-! Integral comparison for ζ(6/5), ζ(12/5) and the logarithmic derivative. -/
@[expose] public section
noncomputable section
namespace Pollock.Edge

open Filter MeasureTheory Set
open scoped Topology

def series (f : ℝ → ℝ) : ℝ := ∑' n : ℕ, f (↑(n+1:ℕ):ℝ)
def Z := series w
def Z₂ := series (fun x => w x ^ 2)
def Z' := series dw

theorem w_nonneg (x : ℝ) (h : 0 ≤ x) : 0 ≤ w x := Real.rpow_nonneg h _

theorem w_mono {a : ℝ} (ha : 0 < a) : AntitoneOn w (Ici a) :=
  fun _ hx _ _ h => Real.rpow_le_rpow_of_nonpos (ha.trans_le hx) h (by norm_num)

theorem w_integrable {a : ℝ} (ha : 0 < a) : IntegrableOn w (Ioi a) :=
  integrableOn_Ioi_rpow_of_lt (by norm_num) ha

theorem w_integral {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi a, w x = 5*a*w a := by
  unfold w
  rw [integral_Ioi_rpow_of_lt (by norm_num) ha,Real.rpow_add_one ha.ne']
  ring

theorem w_summable : Summable (fun n : ℕ => w n) :=
  AntitoneOn.summable_of_integrableOn_Ioi (N := 1)
    (w_mono (by norm_num)) (w_integrable (by norm_num))
    (fun x hx => w_nonneg x (le_trans (by norm_num : (0:ℝ) ≤ (1:ℕ)) hx.le))

theorem series_split {f : ℝ → ℝ} (h : Summable fun n : ℕ => f n) :
    series f = firstSum f + ∑' n : ℕ, f (↑(n+20+1:ℕ):ℝ) := by
  have e := (summable_nat_add_iff 1 (f := fun n : ℕ => f n)).mpr h
  exact (e.sum_add_tsum_nat_add 20).symm

theorem Z_bounds : 5.57 ≤ Z ∧ Z ≤ 5.61 := by
  have la : 0 < (↑(20:ℕ):ℝ) := by norm_num
  have lb : 0 < (↑(21:ℕ):ℝ) := by norm_num
  have a := AntitoneOn.tsum_comp_add_le_integral 20 (w_mono la)
    (w_integrable la) (fun x hx => w_nonneg x (la.le.trans hx.le))
  have b := AntitoneOn.integral_le_tsum_comp_add 21 (w_mono lb)
    w_summable (fun x hx => w_nonneg x (lb.le.trans hx.le))
  rw [w_integral la] at a
  rw [w_integral lb] at b
  simp only [Nat.add_assoc,Nat.cast_ofNat] at a b
  unfold Z
  rw [series_split w_summable]
  simp only [Nat.add_assoc]
  constructor <;> linarith only [a,b,sum_w.1,sum_w.2]

theorem Z₂_lower : 1.37 ≤ Z₂ := by
  have s : Summable fun n : ℕ => (w n)^2 := by
    have e : (fun n : ℕ => w n ^ 2) = (fun n : ℕ => (n:ℝ) ^ (-(12/5):ℝ)) := by
      funext n
      unfold w
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    rw [e]
    exact AntitoneOn.summable_of_integrableOn_Ioi (N := 1)
      (fun _ hx _ _ h => Real.rpow_le_rpow_of_nonpos
        ((by norm_num : 0 < (↑(1:ℕ):ℝ)).trans_le hx) h (by norm_num))
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num))
      (fun x hx => Real.rpow_nonneg (le_trans (by norm_num : (0:ℝ) ≤ (1:ℕ)) hx.le) _)
  exact sum_w_sq.trans (((summable_nat_add_iff 1).mpr s).sum_le_tsum _ (by
    intros; exact sq_nonneg _))

def primitive (x : ℝ) := -5*x^(-(1/5):ℝ)*(Real.log x+5)

theorem primitive_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt primitive (dw x) x := by
  have e := ((Real.hasDerivAt_rpow_const (p := -(1/5:ℝ)) (Or.inl hx.ne')).const_mul (-5)).mul
    ((Real.hasDerivAt_log hx.ne').add_const 5)
  convert e using 1
  · rfl
  unfold dw w
  rw [show -(1/5:ℝ)-1 = -(6/5:ℝ) by ring,
    show -(1/5:ℝ) = -(6/5:ℝ)+1 by ring,Real.rpow_add_one hx.ne']
  field_simp
  ring

theorem primitive_limit : Tendsto primitive atTop (𝓝 0) := by
  have e := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).tendsto_div_nhds_zero
  have f := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)
  have g := (e.add (f.mul_const 5)).const_mul (-5)
  norm_num at g
  refine g.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  unfold primitive
  rw [Real.rpow_neg hx.le]
  ring

theorem log_floor {x : ℝ} (hx : 20 ≤ x) : 1 ≤ Real.log x :=
  (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])

theorem dw_mono : AntitoneOn dw (Ici 20) := by
  intro x hx y _ h
  have a : (0:ℝ) < x := lt_of_lt_of_le (by norm_num) hx
  have b := a.trans_le h
  have l := log_floor hx
  have e := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div b.ne' a.ne'] at e
  have t : Real.log y ≤ y/x*Real.log x := by
    nlinarith only [e,mul_nonneg (sub_nonneg.mpr ((one_le_div a).mpr h)) (sub_nonneg.mpr l)]
  have z : y*w y ≤ x*w x := by
    unfold w
    rw [mul_comm y,mul_comm x,← Real.rpow_add_one b.ne',← Real.rpow_add_one a.ne']
    exact Real.rpow_le_rpow_of_nonpos a h (by norm_num)
  have z' : y/x*w y ≤ w x := by
    rw [div_mul_eq_mul_div,div_le_iff₀ a,mul_comm (w x)]
    exact z
  unfold dw
  refine (mul_le_mul_of_nonneg_right t (w_nonneg _ b.le)).trans ?_
  rw [mul_comm (y/x),mul_assoc]
  exact mul_le_mul_of_nonneg_left z' (by linarith)

theorem dw_sum_bound : Summable (fun n : ℕ => dw n) ∧ Z' ≤ 25 := by
  have anti : AntitoneOn dw (Ici (↑(20:ℕ):ℝ)) := by norm_num; exact dw_mono
  have hd : ∀ x ∈ Ici (↑(20:ℕ):ℝ), HasDerivAt primitive (dw x) x :=
    fun x hx => primitive_deriv ((by norm_num : 0 < (↑(20:ℕ):ℝ)).trans_le hx)
  have g : ∀ x ∈ Ioi (↑(20:ℕ):ℝ), 0 ≤ dw x := by
    intro x hx
    have h : 20 ≤ x := by exact_mod_cast hx.le
    exact mul_nonneg (le_trans zero_le_one (log_floor h)) (w_nonneg _ (by linarith))
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd g primitive_limit
  have e := (anti.tsum_comp_add_le_integral 20 hi g).trans_eq
    (integral_Ioi_of_hasDerivAt_of_nonneg' hd g primitive_limit)
  have eq : 0 - primitive 20 = 100*(dw 20+5*w 20) := by
    unfold primitive dw w
    rw [show -(1/5:ℝ) = -(6/5:ℝ)+1 by ring,Real.rpow_add_one (by norm_num)]
    ring
  rw [Nat.cast_ofNat,eq] at e
  have hs := anti.summable_of_integrableOn_Ioi hi g
  refine ⟨hs,?_⟩
  unfold Z'
  rw [series_split hs]
  exact (add_le_add_right e _).trans sum_dw

theorem derivative : Z'/Z ≤ 4.5 := by
  rw [div_le_iff₀ (by linarith [Z_bounds.1])]
  linarith only [dw_sum_bound.2,Z_bounds.1]

end Pollock.Edge
