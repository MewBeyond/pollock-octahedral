module

public import Pollock.JointGrid

/-! Bounds at two and the four odd primes of the lattice. Both
    the local period and the logarithmic estimate use the same roots. -/
@[expose] public section
noncomputable section
namespace Pollock

namespace Chandee

open Finset

abbrev exceptional : Finset ℕ := {3,5,13,19}

/-- The identities needed between the three Euler products. -/
structure Compatible {A D q : ℕ} (B : LocalData A D q) (τ : DyadicType)
    (c : ℕ → ℝ) : Prop where
  lower : ∀ n, -1 ≤ c n
  dyadic : B.twoData.Matches τ c
  unramified : ∀ p, 2 < p → p.Prime → p ∉ removed A →
      (c p = 4*(B.c p 1)^2-1 ∧ (B.ct p 1 = 0 ∨
        B.ct p 1 = B.c p 1 ∨ B.ct p 1 = -B.c p 1))
  ramified : ∀ p ∈ removed A, 4*(B.c p 1)^2 ≤ 1+c p

variable {A D q : ℕ} {B : LocalData A D q} {τ : DyadicType} {c : ℕ → ℝ}

theorem LocalData.compatible (d : LocalData A D q) :
    Compatible d d.twoData.τ d.adj where
  lower := d.lower
  dyadic := d.dyadicMatch
  unramified p hp pr hn := by
    have t := ((d.spherical hp pr hn).traces (by decide : 0 < 1)).2
    rw [pow_one] at t
    refine ⟨t.trans (by ring),?_⟩
    rw [d.twist_all p pr 1 (by decide),pow_one]
    rcases d.signs p with e|e|e <;> simp [e]
  ramified p hm := by
    have h := d.symmetric p (four_primes hm).1 (four_primes hm).2.1 1 (by decide)
    rw [pow_one] at h
    linarith

theorem Compatible.two (h : Compatible B τ c) : DyadicTrace τ B.c c :=
  B.twoData.trace h.dyadic

theorem Compatible.atTwo (h : Compatible B τ c) :
    match τ with
    | .steinberg => c 2 = 1/2
    | .tame => c 4 = 1 ∧ ∀ k, 0 < k → B.c 2 k = 0 := by
  cases τ
  · simpa using h.two.special 1 (by decide)
  · exact ⟨(h.two.tame 2 (by decide)).2,fun k hk => (h.two.tame k hk).1⟩

theorem adjoint_nonneg (h : Compatible B τ c) (n : ℕ) : 0 ≤ Edge.gain c n :=
  mul_nonneg (by linarith only [h.lower n]) (Edge.cost_nonneg n)

theorem dyadic_joint (h : Compatible B τ c) :
    atPrime B.c 30 2 - Edge.gain c 2 - Edge.gain c 4 ≤ 0.5-0.70 := by
  have hv := h.atTwo
  have hw := Edge.at_two.1
  have hl : 0.69 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hj := Edge.J_lower
  cases τ
  · change c 2 = 1/2 at hv
    have e : 0.70 ≤ Edge.gain c 2 := by
      rw [Edge.gain,hv,Edge.prime_cost Nat.prime_two]
      unfold L
      push_cast
      calc
        _ ≤ (1+(1:ℝ)/2)*(0.43*(1+0.235*0.69)) := by norm_num
        _ ≤ _ := by gcongr
    linarith only [e,dyadic B,adjoint_nonneg h 4]
  · change c 4 = 1 ∧ ∀ k, 0 < k → B.c 2 k = 0 at hv
    have e : 0.20 ≤ Edge.gain c 4 := by
      rw [Edge.gain,hv.1,Edge.cost,show (4:ℕ) = 2^2 by decide,
        (Edge.power_two (by decide : 0 < 2)).1,(Edge.power_two (by decide : 0 < 2)).2]
      push_cast
      calc
        _ ≤ (1+1:ℝ)*(0.43^2/2+0.235*(0.69*0.43^2)) := by norm_num
        _ ≤ _ := by gcongr
    have a : atPrime B.c 30 2 = 0 :=
      sum_eq_zero fun _ _ => by simp [hv.2 _ (Nat.succ_pos _)]
    linarith only [e,a,adjoint_nonneg h 2]

def jointCharge (p : ℕ) : ℝ :=
  if p = 3 then 0.38 else if p = 5 then 0.65 else if p = 13 then 0.96 else 1

def localCost (p : ℕ) : ℝ :=
  if p = 3 then 0.336 else if p = 5 then 0.199 else if p = 13 then 0.073 else 0.049

def vmin (p : ℕ) : ℝ :=
  if p = 3 then 0.665 else if p = 5 then 0.371 else if p = 13 then 0.0935 else 0.0399

theorem cost_lower {p : ℕ} (h : p ∈ exceptional) : localCost p ≤ Edge.cost p := by
  have hp : p.Prime := by fin_cases h <;> decide
  have e := quadratic_le hp
  have k : 4*(scale:ℝ)*localCost p ≤ (quadratic p:ℝ) := by
    have e₃ : quadratic 3 = 134663221 := by decide +kernel
    have e₅ : quadratic 5 = 79909427 := by decide +kernel
    have e₁ : quadratic 13 = 29524742 := by decide +kernel
    have e₉ : quadratic 19 = 19766238 := by decide +kernel
    fin_cases h <;> norm_num [e₃,e₅,e₁,e₉,scale,localCost]
  apply le_of_mul_le_mul_left _ (show 0 < 4*(scale:ℝ) by norm_num [scale])
  linarith only [k,e]

theorem v_lower {p : ℕ} (h : p ∈ exceptional) : vmin p ≤ V 30 p 1 := by
  obtain ⟨a,b,c,d⟩ := leading_terms
  fin_cases h <;> norm_num [vmin] <;> linarith

theorem right_end {p : ℕ} (h : p ∈ exceptional) :
    Real.log (2/(1+rho p)) ≤ 0.35 := by
  have e : (0.43:ℝ)*(p+1) ≤ 2*Real.sqrt p := by
    rw [← div_le_iff₀' (by norm_num : (0:ℝ)<2),Real.le_sqrt (by positivity) (by positivity)]
    fin_cases h <;> norm_num
  have hr : 0.43 ≤ rho p := (le_div_iff₀ (by positivity)).mpr e
  have hlog := log_hi (x := 7) (y := 5) (k := 337) (d := 1000)
    (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at hlog
  refine le_trans (Real.log_le_log (by have : 0 < rho p := by linarith
                                       positivity)
    (show 2/(1+rho p) ≤ 7/5 by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith)) (by linarith)

theorem half_chord {r u c : ℝ} (hr : 0 < 1+r) (hl : 0 ≤ u) (hu : u ≤ 1)
    (h : Real.log (2/(1+r)) ≤ c) :
    Real.log (2/(1+r*u)) ≤ u*c + (1-u)*0.694 := by
  have hpos : 0 < 1+r*u := by
    rcases hl.eq_or_lt with e|e
    · rw [← e]; norm_num
    · linarith only [mul_pos hr e,hu]
  have g := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr (show (0:ℝ)<1 by norm_num)) hl
    (sub_nonneg.mpr hu) (by ring)
  simp only [smul_eq_mul,Real.log_one] at g
  rw [show u*(1+r)+(1-u)*1 = 1+r*u by ring] at g
  rw [Real.log_div (by norm_num) hr.ne'] at h
  rw [Real.log_div (by norm_num) hpos.ne']
  have e : Real.log 2 ≤ 0.694 := by linarith only [Real.log_two_lt_d9]
  linarith only [g,mul_le_mul_of_nonneg_left h hl,
    mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hu)]

theorem quadratic_charge {p : ℕ} (hp : p ∈ exceptional) {t : ℝ} (ht : t ≤ 1) :
    t*charge p + (1-t)*(0.694-vmin p) - 4*t^2*localCost p ≤ jointCharge p := by
  fin_cases hp <;> norm_num [vmin,localCost,jointCharge,charge]
  · linarith only [sq_nonneg (t-0.5),ht]
  · linarith only [sq_nonneg (t-0.625),ht]
  · linarith only [sq_nonneg (t-1),ht]
  · linarith only [sq_nonneg (t-1),ht]

theorem conditional_loss {p : ℕ} (hp : p ∈ exceptional) {u b : ℝ}
    (h : OddFactor p u b) :
    Real.log b+(u-1)*V 30 p 1 - 4*u^2*localCost p ≤ jointCharge p := by
  have hp₃ : 3 ≤ p := by fin_cases hp <;> decide
  have h₃ : (3:ℝ) ≤ p := by exact_mod_cast hp₃
  have hpos : (0:ℝ) < p := by linarith only [h₃]
  have vv : 0 ≤ vmin p := by fin_cases hp <;> norm_num [vmin]
  have lc : 0 ≤ localCost p := by fin_cases hp <;> norm_num [localCost]
  rcases h with ⟨hl,hu,rfl⟩ | ⟨ε,hε,rfl,rfl⟩
  · have hr := rho_bounds (by omega : 1 < p)
    rcases le_total u 0 with hneg|hpos'
    · have e := left_end p hp
      have j := half_chord (r := -rho p) (u := -u) (c := charge p+2*V 30 p 1)
        (by linarith [hr.2]) (by linarith) (by linarith)
        (by rw [← sub_eq_add_neg]; linarith only [e])
      rw [neg_mul_neg] at j
      linarith only [j,quadratic_charge hp (by linarith : -u ≤ 1),
        mul_le_mul_of_nonneg_left (v_lower hp) (by linarith : 0 ≤ 1+u)]
    · have e := half_chord (by linarith [hr.1] : 0 < 1+rho p) hpos' hu (right_end hp)
      have eu : (0.35:ℝ) ≤ jointCharge p := by fin_cases hp <;> norm_num [jointCharge]
      have el : 0.694-vmin p ≤ jointCharge p := by fin_cases hp <;> norm_num [vmin,jointCharge]
      linarith only [e,mul_le_mul_of_nonneg_left eu hpos',
        mul_le_mul_of_nonneg_left el (sub_nonneg.mpr hu),
        mul_le_mul_of_nonneg_left (v_lower hp) (sub_nonneg.mpr hu),
        mul_nonneg (sq_nonneg u) lc]
  · have hs : 1.5 ≤ Real.sqrt p := (Real.le_sqrt (by norm_num) (by positivity)).mpr
      (by linarith only [h₃])
    rcases hε with rfl | rfl
    · have a : 1/(2*Real.sqrt p) ≤ 0.34 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have b : Real.log (2*(1-1/p)) ≤ 0.694 := by
        have e : 0 < 1/(p:ℝ) ∧ 1/(p:ℝ) < 1 := ⟨by positivity,by
          rw [div_lt_iff₀ hpos]; linarith⟩
        linarith only [Real.log_le_log (show 0 < 2*(1-1/(p:ℝ)) by linarith [e.2])
          (show 2*(1-1/(p:ℝ)) ≤ 2 by linarith [e.1]), Real.log_two_lt_d9]
      have k : 0.694-0.66*vmin p ≤ jointCharge p := by fin_cases hp <;> norm_num [vmin,jointCharge]
      linarith only [b,k,v_lower hp,mul_le_mul_of_nonneg_right a (vv.trans (v_lower hp)),
        mul_nonneg (sq_nonneg (1/(2*Real.sqrt p))) lc]
    · have a : -1/(2*Real.sqrt p) ≤ 0 := by
        rw [div_le_iff₀ (by positivity)]
        norm_num
      have b : Real.log (2*(1- -1/p)) ≤ 1 := by
        have e : 0 < 2*(1- -1/(p:ℝ)) ∧ 2*(1- -1/(p:ℝ)) ≤ 8/3 := by
          constructor <;> field_simp <;> linarith
        exact (Real.log_le_iff_le_exp e.1).mpr (by linarith only [e.2,Real.exp_one_gt_d9])
      have k : 1-vmin p ≤ jointCharge p := by fin_cases hp <;> norm_num [vmin,jointCharge]
      linarith only [b,k,v_lower hp,mul_le_mul_of_nonneg_right a (vv.trans (v_lower hp)),
        mul_nonneg (sq_nonneg (-1/(2*Real.sqrt p))) lc]

theorem bad_joint (h : Compatible B τ c) {p : ℕ} (hp : p ∈ removed A) :
    Real.log (B.b p)+(B.c p 1-1)*V 30 p 1 - Edge.gain c p ≤ jointCharge p := by
  have e := (mem_filter.mp hp).1
  refine le_trans ?_ (conditional_loss e (B.localFactor p hp))
  exact sub_le_sub_left (mul_le_mul (h.ramified p hp) (cost_lower e)
    (by fin_cases e <;> norm_num [localCost]) (by linarith only [h.lower p])) _

theorem good_joint (h : Compatible B τ c) {p : ℕ} (hp : p ∈ primes) (ha : p ∉ removed A) :
    atPrime B.ct 4000 p - Edge.gain c p ≤ W 4000 p - creditR p := by
  obtain ⟨hx,ho,pr⟩ := mem_primes.mp hp
  have e := leading pr.pos hx (by decide) (B.twist p pr)
  have d : 4*(B.ct p 1)^2 ≤ 1+c p := by
    obtain ⟨a,f⟩ := h.unramified p ho pr ha
    rcases f with f|f|f <;> rw [f,a] <;> nlinarith only [sq_nonneg (B.c p 1)]
  have y := on_prime pr hx (B.twist p pr 1 (by decide)) d
  linarith only [e,y]

end Chandee
end Pollock
