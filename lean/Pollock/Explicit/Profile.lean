module

public import Pollock.Explicit.Series

/-! Profiles growing at most exponentially. Translation in the width variable. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

structure Profile where
  f : ℝ → ℝ
  d : ℝ → ℝ
  g : ℝ → ℝ
  a : ℝ
  C : ℝ
  large : 2 ≤ a
  pos : 0 < C
  zero : f 0 = 0
  first : ∀ x, HasDerivAt f (d x) x
  second : ∀ x, HasDerivAt d (g x) x
  smooth : Continuous g
  convex : ∀ x, 0 ≤ x → 0 ≤ g x
  fBound : ∀ x, 0 ≤ x → 0 ≤ f x ∧ f x ≤ C * exp (a*x)
  dBound : ∀ x, 0 ≤ x → 0 ≤ d x ∧ d x ≤ C * exp (a*x)

namespace Profile
variable (H : Profile) {x L t b : ℝ}

def value (x : ℝ) := H.f (max x 0)
def window (L t : ℝ) := H.value (L-t)

theorem raw : Continuous H.f := continuous_iff_continuousAt.mpr
  fun _ => (H.first _).continuousAt

theorem slope : Continuous H.d := continuous_iff_continuousAt.mpr
  fun _ => (H.second _).continuousAt

theorem continuous : Continuous H.value := H.raw.comp (continuous_id.max continuous_const)

theorem right (hx : 0 ≤ x) : H.value x = H.f x := by rw [value,max_eq_left hx]

theorem left (hx : x ≤ 0) : H.value x = 0 := by rw [value,max_eq_right hx,H.zero]

theorem nonneg (x : ℝ) : 0 ≤ H.value x := (H.fBound _ (le_max_right x 0)).1

theorem bound (x : ℝ) : |H.value x| ≤ H.C * exp (H.a*x) := by
  rw [abs_of_nonneg (H.nonneg _)]
  rcases le_total x 0 with h|h
  · rw [H.left h]
    exact mul_nonneg H.pos.le (exp_pos _).le
  rw [H.right h]
  exact (H.fBound _ h).2

theorem difference (hL : 0 ≤ L) (ht : 0 ≤ t) :
    |H.value L-H.value (L-t)| ≤ H.C * exp (H.a*L) * t := by
  have hc := H.pos
  have ha : 0 ≤ H.a := by linarith [H.large]
  let b := max (L-t) 0
  have hb : b ≤ L := max_le (by linarith) hL
  have h₀ : 0 ≤ b := le_max_right _ _
  rw [H.right hL,show H.value (L-t) = H.f b by rfl]
  rcases hb.eq_or_lt with h|h
  · rw [h,sub_self,abs_zero]
    positivity
  obtain ⟨c,hc',e⟩ := exists_hasDerivAt_eq_slope H.f H.d h H.raw.continuousOn
    (fun x _ => H.first x)
  have h₁ : 0 ≤ c := h₀.trans hc'.1.le
  have h₂ := H.dBound c h₁
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp e,abs_of_nonneg
    (mul_nonneg h₂.1 (sub_nonneg.mpr h.le))]
  exact mul_le_mul (h₂.2.trans (by gcongr; exact hc'.2.le))
    (by unfold b;linarith [le_max_left (L-t) 0]) (sub_nonneg.mpr h.le) (by positivity)

def mass (b : ℝ) := ∫ L in Ioi (0:ℝ), weight b H.value L

theorem weighted (hb : H.a < b) : Eval 0 (weight b H.value) (H.mass b) :=
  ⟨integrable_weight H.continuous.continuousOn (fun L _ => H.bound L) hb,rfl⟩

theorem shifted (b : ℝ) (ht : 0 ≤ t) :
    (∫ L in Ioi (0:ℝ), exp (-(b*L))*H.value (L-t)) = H.mass b * exp (-(b*t)) := by
  have e (x : ℝ) (hx : x ∉ Ioi (0:ℝ)) : x ≤ 0 := le_of_not_gt hx
  rw [mass,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [H.left (sub_nonpos.mpr ((e x hx).trans ht)),mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [weight,H.left (e x hx),mul_zero]),
    ← integral_sub_right_eq_self (weight b H.value) t,← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
  change exp (-(b*x))*H.value (x-t) = weight b H.value (x-t) * exp (-(b*t))
  rw [weight,mul_right_comm (exp (-(b*(x-t)))),← exp_add]
  ring_nf

end Profile

end Pollock.Explicit
