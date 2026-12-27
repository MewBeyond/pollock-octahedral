module

public import Pollock.Fourier

/-! Reduction of the progression count to the two standard curve estimates.
    In the zero fibre both inputs concern the conic alone. -/
@[expose] public section
noncomputable section
namespace Pollock.PrimeBox
open Finset ZMod

def HasseWeil : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], 5 ≤ p → ∀ l : ℕ,
    |((fibre p l).card : ℝ) - ((p:ℝ)+1)| ≤ 2*Real.sqrt p+4

def BombieriWeil : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], 5 ≤ p → ∀ (l : ℕ) (z w : ZMod p),
    ¬ (z = 0 ∧ w = 0) → ‖S l z w‖ ≤ 6*Real.sqrt p + 9

variable {p : ℕ}

def main (p l : ℕ) : ℝ :=
  ((width p 0:ℝ)/p)*((width p l:ℝ)/p)*(fibre p l).card

theorem large_sqrt (h : 20000000000 ≤ p) : 100000 ≤ Real.sqrt p := by
  apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
  have : (20000000000:ℝ) ≤ p := by exact_mod_cast h
  linarith

theorem large_log (h : 20000000000 ≤ p) : 23 ≤ L p := by
  have hl := lowLog (x := 10) (y := 1) (k := 23) (n := 10)
    (by decide) (by decide) (by decide +kernel)
  have he := Lmono (by decide) (show 10^10 ≤ p by omega)
  rw [Lpow] at he
  norm_num at he hl
  linarith

theorem zero_error {P u a b c : ℝ} (hP : 1 ≤ P) (hu : 100000 ≤ u)
    (ha : |a| ≤ 0.171) (hb : |b| ≤ 0.171)
    (ha' : |a-0.17| ≤ 1/P) (hb' : |b-0.17| ≤ 1/P)
    (hc : |c-(P+1)| ≤ 2*u+4) : |a*b*c-0.0289*(P+1)| ≤ 0.060*u := by
  have h : 0 < P := by linarith
  have hq : (1/P)*(P+1) ≤ 2 := by field_simp; linarith
  have ab : |a*b| ≤ 0.171*0.171 := by rw [abs_mul]; gcongr
  have diff : |a*b-0.0289| ≤ 0.341*(1/P) := by
    rw [show a*b-0.0289 = a*(b-0.17)+0.17*(a-0.17) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.17)]
    have e := mul_le_mul ha hb' (abs_nonneg _) (by norm_num)
    linarith
  rw [show a*b*c-0.0289*(P+1) = a*b*(c-(P+1))+(a*b-0.0289)*(P+1) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul (a*b-0.0289),abs_of_pos (show 0<P+1 by linarith)]
  have e := mul_le_mul ab hc (abs_nonneg _) (by norm_num)
  have g := mul_le_mul_of_nonneg_right diff (show 0 ≤ P+1 by linarith)
  linarith

variable [Fact p.Prime]

theorem main_error (hw : HasseWeil) (l : ℕ) (hp : 20000000000 ≤ p) :
    |main p l - 0.0289*((p:ℝ)+1)| ≤ 0.060*Real.sqrt p := by
  have he : 5 ≤ p := by omega
  have hs (b : ℕ) : |(width p b:ℝ)/p| ≤ 0.171 := by
    rw [abs_of_nonneg (by positivity)]
    exact width_small b hp
  exact zero_error (by exact_mod_cast (show 1 ≤ p by omega)) (large_sqrt hp)
    (hs 0) (hs l) (width_close _ he) (width_close _ he) (hw p he l)

theorem main_value (l : ℕ) :
    hat 0 (0:ZMod p) * hat l (0:ZMod p) * S l (0:ZMod p) 0 = (main p l : ℂ) := by
  simp [main,hat,coeff_zero,S,phase,AddChar.map_zero_eq_one]

theorem error_point (bw : BombieriWeil) (l : ℕ) (z w : ZMod p) (hp : 20000000000 ≤ p) :
    ‖hat 0 z * hat l w * S l z w -
      (if z = 0 then if w = 0 then (main p l:ℂ) else 0 else 0)‖ ≤
        ‖hat 0 z‖ * ‖hat l w‖ * (6.0001*Real.sqrt p) := by
  by_cases hz : z = 0 ∧ w = 0
  · obtain ⟨rfl,rfl⟩ := hz
    rw [main_value,ite_eq_left rfl,ite_eq_left rfl,sub_self,norm_zero]
    positivity
  have e : (if z = 0 then if w = 0 then (main p l:ℂ) else 0 else 0) = 0 := by
    split_ifs <;> tauto
  rw [e,sub_zero,norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [bw p (by omega) l z w hz,large_sqrt hp]

theorem nonzero_error (bw : BombieriWeil) (l : ℕ) (hp : 20000000000 ≤ p) :
    |((points p l).card:ℝ)-main p l| ≤ 6.0001*Real.sqrt p*(L p)^2 := by
  let R (z w : ZMod p) := hat 0 z * hat l w * S l z w -
      (if z = 0 then if w = 0 then (main p l:ℂ) else 0 else 0)
  have em : (∑ z : ZMod p, ∑ w : ZMod p, R z w) =
      ((points p l).card:ℂ) - (main p l:ℂ) := by
    simp only [R,sum_sub_distrib]
    rw [← point_fourier]
    congr 1
    simp
  have eh (b : ℕ) : ∑ z : ZMod p, ‖hat b z‖ ≤ L p :=
    coeff_sum _ _ (by omega) (width_small b hp)
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_natCast,← em]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ z : ZMod p, ∑ w : ZMod p, ‖hat 0 z‖ * ‖hat l w‖ * (6.0001*Real.sqrt p) := by
      refine sum_le_sum fun z _ => (norm_sum_le ..).trans ?_
      exact sum_le_sum fun w _ => error_point bw l z w hp
    _ = (∑ z : ZMod p, ‖hat 0 z‖) * (∑ w : ZMod p, ‖hat l w‖) *
        (6.0001*Real.sqrt p) := by
      simp only [sum_mul,mul_sum]
      rw [sum_comm]
    _ ≤ _ := by
      rw [mul_comm (6.0001*Real.sqrt p),sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (eh 0) (eh l) (by positivity)
        (Lnonneg (NeZero.pos p))) (by positivity)

theorem lehmer (hw : HasseWeil) (bw : BombieriWeil) : Lehmer := by
  intro p l pr hp
  let _ : Fact p.Prime := ⟨pr⟩
  refine (abs_sub_le _ (main p l) _).trans ?_
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 23) (large_log hp) 2
  have g := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg p)
  linarith only [g,main_error hw l hp,nonzero_error bw l hp,Real.sqrt_nonneg p]

/-! The real-variable prime interval is the statement of Dusart, Proposition 6.8. -/
def Dusart : Prop :=
  ∀ x : ℝ, 396738 < x → ∃ p : ℕ, p.Prime ∧ x < p ∧
    (p:ℝ) ≤ x*(1+1/(25*(Real.log x)^2))

theorem short_prime (d : Dusart) : ShortPrime := by
  intro n hn
  let x := (n:ℝ) ^ ((↑(3:ℕ):ℝ)⁻¹)
  have hx : 0 ≤ x := by unfold x; positivity
  have ec : x^3 = (n:ℝ) := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hn' : (10:ℝ)^31 ≤ n := by exact_mod_cast hn
  have xbig : (20000000000:ℝ) < x := by
    rw [← pow_lt_pow_iff_left₀ (by norm_num) hx (show (3:ℕ) ≠ 0 by decide),ec]
    linarith
  have hlog : 23 ≤ Real.log x := by
    apply (large_log (le_refl 20000000000)).trans
    apply Real.log_le_log (by norm_num)
    norm_num
    exact xbig.le
  have he : 1/(25*(Real.log x)^2) ≤ 1/100 := by
    have hh := pow_le_pow_left₀ (by norm_num) hlog 2
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  obtain ⟨p,hp,hxp,hpx⟩ := d x (by linarith)
  refine ⟨p,hp,?_,?_⟩
  · have h := pow_le_pow_left₀ hx hxp.le 3
    rw [ec] at h
    exact_mod_cast h
  · have h : 100*(p:ℝ) ≤ 101*x := by
      linarith only [hpx,mul_le_mul_of_nonneg_left he hx]
    have h' := pow_le_pow_left₀ (by positivity) h 3
    rw [mul_pow,mul_pow,ec] at h'
    exact_mod_cast h'

theorem by_curves (hw : HasseWeil) (bw : BombieriWeil) (d : Dusart) (n : ℕ) :
    Rep 8 n :=
  alternative (short_prime d) (lehmer hw bw) n

end Pollock.PrimeBox
