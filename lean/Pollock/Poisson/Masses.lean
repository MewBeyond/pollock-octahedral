module

public import Pollock.Poisson.Integral
public import Mathlib.NumberTheory.ZetaValues

/-! The central first moment follows from the Basel sum by subtraction
    at doubled frequency. No numerical quadrature is used. -/
@[expose] public section
noncomputable section
namespace Pollock.Poisson
open Real MeasureTheory Set Filter Topology Side Sharp

variable {l a : ℝ}

theorem central_mass (hl : 0 < l) : Eval 0 (central.mass l) (2*log 2/l) := by
  apply Eval.prim (fun x => -2*log (1+radius l x)/l)
  · intro a _
    have h : 0 < 1 + radius l a := add_pos (by norm_num) (exp_pos _)
    convert (((radius_deriv l a).const_add 1).log h.ne' |>.const_mul (-2) |>.div_const l) using 1
    simp only [mass,sign,one_mul]
    field_simp
  · exact fun a ha => (mass_pos _ hl ha).le
  · have h := ((tendsto_const_nhds (x := (1:ℝ))).add (radius_zero hl)).log (by norm_num)
    simpa using (h.const_mul (-2)).div_const l
  · norm_num [radius]
    ring

def bose (l a : ℝ) := a*radius l a/(1-radius l a)

theorem radius_mul (l a : ℝ) (k : ℕ) : radius (k*l) a = (radius l a)^k := by
  rw [radius,radius,←exp_natCast_mul]
  congr 1
  ring

theorem bose_integral (hl : 0 < l) :
    Eval 0 (bose l) ((π^2/6)/l^2) := by
  let v (j : ℕ) := 1/(((j:ℝ)+1)*l)^2
  apply Eval.infinite (fun j a => a*radius (((j:ℝ)+1)*l) a) v
  · intro i
    exact linear_integral (by positivity)
  · have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.sum_range_one,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,div_zero,sub_zero,Nat.cast_add,Nat.cast_one] at h
    exact (h.div_const (l^2)).congr_fun fun i => by unfold v; field_simp
  · positivity
  · intro i a ha
    exact mul_nonneg ha.le (exp_pos _).le
  · intro a ha
    obtain ⟨h,h'⟩ := radius_bounds hl ha
    have t := (hasSum_geometric_of_lt_one h.le h').mul_left (a*radius l a)
    rw [← div_eq_mul_inv] at t
    refine t.congr_fun fun i => ?_
    rw [← Nat.cast_add_one,radius_mul,pow_succ]
    ring

theorem central_slope (hl : 0 < l) :
    Eval 0 (central.slope l) ((π^2/6)/l^2) := by
  apply (((bose_integral hl).scale 2).sub ((bose_integral
    (show 0 < 2*l by positivity)).scale 4)).change
  · intro a ha
    have h : radius (2*l) a = (radius l a)^2 := by
      simpa using radius_mul l a 2
    obtain ⟨hr,h₁⟩ := radius_bounds hl ha
    have hm : 0 < 1-radius l a := by linarith
    simp only [Side.slope,mass,sign,one_mul,bose,h,
      show 1-radius l a^2 = (1-radius l a)*(1+radius l a) by ring]
    field_simp
    ring
  · field_simp
    ring

def bandwidth := L 1600

theorem bandwidth_lower : 7.37 ≤ bandwidth := by
  have l := lowLog (x := 1600) (y := 1) (k := 737) (n := 100)
    (by decide) (by decide) (by decide +kernel)
  norm_num at l
  unfold bandwidth
  linarith

theorem bandwidth_pos : 0 < bandwidth := by linarith [bandwidth_lower]

theorem initial_radius : radius bandwidth (1/2) = 1/40 := by
  rw [radius,exp_neg,one_div_mul_eq_div,exp_half]
  have h : exp bandwidth = 1600 := by norm_num [bandwidth,L]; exact exp_log (by norm_num)
  rw [h,show √(1600:ℝ) = 40 by rw [sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num]
  norm_num

theorem initial_log : log (1-radius bandwidth (1/2)) = -log (40/39) := by
  rw [initial_radius,show (1:ℝ)-1/40 = (40/39)⁻¹ by norm_num,log_inv]

theorem edge_mass : Eval (1/2) (edge.mass bandwidth) edgeRate := by
  have hl := bandwidth_pos
  apply Eval.prim (fun x => 2*log (1-radius bandwidth x)/bandwidth)
  · intro a ha
    have h := sub_pos.mpr (radius_bounds hl (show 0 < a by
      linarith [show 1/2 ≤ a from ha])).2
    convert (((radius_deriv bandwidth a).const_sub 1).log h.ne' |>.const_mul 2
      |>.div_const bandwidth) using 1
    simp only [mass,sign,neg_one_mul,← sub_eq_add_neg]
    field_simp
  · exact fun a ha => (mass_pos _ hl (lt_trans (by norm_num) ha)).le
  · have h := ((tendsto_const_nhds (x := (1:ℝ))).sub (radius_zero hl)).log (by norm_num)
    simpa using (h.const_mul 2).div_const bandwidth
  · rw [initial_log,bandwidth,edgeRate]
    ring

def edgeMoment := 2/bandwidth * (1/78 + log (40/39)/bandwidth)

theorem edge_slope : Eval (1/2) (edge.slope bandwidth) edgeMoment := by
  have hl := bandwidth_pos
  let l := bandwidth
  apply Eval.prim (fun a => -2*(a*radius l a)/(l*(1-radius l a))+2*log (1-radius l a)/l^2)
  · intro a ha
    have h := sub_pos.mpr (radius_bounds hl (show 0 < a by
      linarith [show 1/2 ≤ a from ha])).2
    have hr := radius_deriv bandwidth a
    have hd := (((hasDerivAt_id' a).mul hr).const_mul (-2)).div
      ((hr.const_sub 1).const_mul bandwidth) (mul_pos hl h).ne'
    convert hd.add ((((hr.const_sub 1).log h.ne').const_mul 2).div_const (bandwidth^2)) using 1
    simp only [Side.slope,Pi.mul_apply]
    field_simp
    ring
  · exact fun a ha => slope_nonneg _ hl (lt_trans (by norm_num) ha)
  · have t := (tendsto_const_nhds (x := (1:ℝ))).sub (radius_zero hl)
    have h := t.log (by norm_num)
    have u := ((linear_zero hl).const_mul (-2)).div (t.const_mul bandwidth) (by simpa using hl.ne')
    simpa [l] using u.add ((h.const_mul 2).div_const (bandwidth^2))
  · unfold l edgeMoment
    rw [initial_log,initial_radius]
    field_simp
    ring

theorem edge_moment_bound : edgeMoment ≤ 2/3 * edgeRate := by
  have hl := bandwidth_pos
  have ht := bandwidth_lower
  have h : 1/40 ≤ log (40/39) := by
    have u := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (40/39)⁻¹)
    rw [log_inv] at u
    linarith
  change 2/bandwidth*(1/78+log (40/39)/bandwidth) ≤ 2/3*(2*log (40/39)/bandwidth)
  have q : log (40/39)/bandwidth ≤ log (40/39)/7.37 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) ht
  rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right hl]
  norm_num at q
  linarith only [q,h]

end Pollock.Poisson
