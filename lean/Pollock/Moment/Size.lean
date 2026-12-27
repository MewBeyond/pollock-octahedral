module

public import Pollock.Moment.Tent

/-! A sixth root keeps all inequalities uniform in the size of the
    number being represented. The inequalities below include the left endpoint. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Sharp Pollock.Even

namespace Tent
theorem width : Real.exp (2*h) ≤ 1.017 := by
  have t := Real.exp_bound_div_one_sub_of_interval (by norm_num [h] : 0 ≤ 2*h) (by norm_num [h])
  exact t.trans (by norm_num [h])

structure Size (x t : ℝ) : Prop where
  base : 480000000 ≤ x
  pos : 1 ≤ t
  root : 21900*t^3 ≤ Real.sqrt x
  log : Real.log x ≤ 20*t
  cube : x*Real.exp (2*h) ≤ (790*t^2)^3

theorem exists_size {x : ℝ} (hx : 480000000 ≤ x) : ∃ t : ℝ, Size x t := by
  let t := (x/480000000)^((↑(6:ℕ):ℝ)⁻¹)
  have xl : 0 < x := by linarith
  have ht : 1 ≤ t := Real.one_le_rpow (by linarith) (by positivity)
  have tp : 0 < t := by linarith
  have te : t^6 = x/480000000 :=
    Real.rpow_inv_natCast_pow (by positivity) (by decide)
  refine ⟨t,hx,ht,?_,?_,?_⟩
  · rw [Real.le_sqrt (by positivity) xl.le]
    linarith only [te,xl]
  · have g := congrArg Real.log te
    rw [Real.log_pow,Real.log_div xl.ne' (by norm_num)] at g
    push_cast at g
    have e := highLog (x := 480000000) (y := 1) (k := 20) (n := 1)
      (by decide) (by decide) (by decide +kernel)
    norm_num [L] at e
    linarith only [g,e,ht,Real.log_le_sub_one_of_pos tp]
  · linarith only [mul_le_mul_of_nonneg_left width xl.le,te,xl]

variable {x t : ℝ}
theorem Size.t3 (S : Size x t) : t ≤ t^3 := by
  simpa using pow_le_pow_right₀ S.pos (by decide : 1 ≤ (3:ℕ))

theorem Size.top (S : Size x t) : Real.log (x*Real.exp (2*h)) ≤ 21*t := by
  rw [Real.log_mul (by linarith [S.base]) (by positivity),Real.log_exp]
  unfold h
  linarith only [S.log,S.pos]

theorem disc_bound {n : ℕ} (hx : 480000000 ≤ x) (he : x^3 = (n:ℝ)/50580) :
    L (4*normD n) ≤ 29 + 6*Real.log x := by
  have hn : (n:ℝ) = 50580*x^3 := by linarith
  have hl : 1 ≤ x^6 := one_le_pow₀ (by linarith)
  have g : (↑(4*normD n):ℝ) ≤ 2500000000000*x^6 := by
    unfold normD
    push_cast
    rw [hn]
    linarith only [hl]
  have a := Real.log_le_log (by unfold normD; positivity) g
  have tx : 0 < x := by linarith
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at a
  have b := highLog (x := 2500000000000) (y := 1) (k := 29) (n := 1)
    (by decide) (by decide) (by decide +kernel)
  norm_num [L] at b
  unfold L
  push_cast at a ⊢
  linarith only [a,b]

theorem Size.bound {d : ℕ} (S : Size x t) (hs : L (4*d) ≤ 29 + 6*Real.log x) :
    L (4*d) ≤ 149*t := by linarith only [S.log,S.pos,hs]

theorem Size.large {d : ℕ} (S : Size x t) (hs : L (4*d) ≤ 29 + 6*Real.log x)
    (P : Support d x) (T : Trace P) : 10 < series P := by
  have u := lower P T S.base
  unfold h at u
  linarith only [S.root,S.t3,S.pos,S.bound hs,u]

end Tent

end Pollock.Moment
