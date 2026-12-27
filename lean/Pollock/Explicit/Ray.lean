module

public import Pollock.Explicit.Archimedean
public import Pollock.Explicit.Transforms

/-! Partial fractions on an absolutely convergent real ray and the three summable majorants. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side

variable {I J : Type}

/-- Ordinates, gamma shifts, prime frequencies, signed prime masses,
    the constant term and the pole multiplicity (counting both poles). -/
structure Data (I J : Type) where
  γ : ℕ → ℝ
  r : J → ℝ
  t : I → ℝ
  d : I → ℝ
  c : ℝ
  e : ℝ

namespace Data
variable (D : Data I J)

def gammaRay (b : ℝ) (j : J) := 1/D.r j - 1/(D.r j+b)
def euler (b : ℝ) (i : I) := D.d i * exp (-(b*D.t i))

structure Ray : Prop where
  shifts : ∀ j, 1/2 ≤ D.r j
  times : ∀ i, 0 ≤ D.t i
  identity : ∀ b, 1 < b → ∃ G P : ℝ, HasSum (D.gammaRay b) G ∧ HasSum (D.euler b) P ∧
    HasSum (fun n => base b (D.γ n)) (D.e*residues b + D.c + G - P)

def Z (H : Profile) (n : ℕ) := H.conv (wave (D.γ n))
def A (H : Profile) (j : J) := H.arch (D.r j)
def P (H : Profile) (i : I) (L : ℝ) := D.d i * H.window L (D.t i)

namespace Ray
variable {D} (R : D.Ray) (H : Profile)
include R

theorem pos (j : J) : 0 < D.r j := by linarith [R.shifts j]

theorem zeros : Envelope H.a (D.Z H) (fun n => 3*H.C * base 2 (D.γ n)) := by
  obtain ⟨_,_,_,_,h⟩ := R.identity 2 (by norm_num)
  exact ⟨h.summable.mul_left _,fun n => (H.conv_continuous (mild_wave _)).continuousOn,
    fun _ _ hL => H.decay _ hL⟩

theorem archimedean : Envelope H.a (D.A H) (fun j => H.C * (1/(D.r j)^2)) := by
  obtain ⟨_,_,h,_,_⟩ := R.identity 2 (by norm_num)
  refine ⟨Summable.mul_left _ (Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (h.summable.mul_left 3)),fun j => (H.arch_continuous (R.pos j)).continuousOn,
    fun j _ hL => H.arch_bound (R.pos j) hL⟩
  intro j
  have hp := R.pos j
  rw [gammaRay]
  field_simp
  linarith [R.shifts j]

theorem primes : Envelope (H.a+2) (D.P H) (fun i => |D.euler 2 i| * H.C) := by
  obtain ⟨_,_,_,h,_⟩ := R.identity 2 (by norm_num)
  refine ⟨h.summable.abs.mul_right _,fun i => ?_,fun i L hL => ?_⟩
  · have := H.continuous
    unfold P Profile.window
    fun_prop
  have hc := H.pos
  have ha : 0 ≤ H.a := by linarith [H.large]
  rw [P,Profile.window,euler,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
  rcases le_total L (D.t i) with h|h
  · rw [H.left (sub_nonpos.mpr h),abs_zero,mul_zero]
    positivity
  refine (mul_le_mul_of_nonneg_left (H.bound (L-D.t i)) (abs_nonneg _)).trans ?_
  rw [mul_right_comm |D.d i|,mul_assoc (|D.d i| * H.C),← exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (by nlinarith [R.times i])

theorem prime_eval {b : ℝ} (hb : H.a+2 < b) (i : I) :
    Eval 0 (weight b (D.P H i)) (H.mass b * D.euler b i) := by
  refine ⟨integrable_weight ((R.primes H).cont i) ((R.primes H).bound i) hb,?_⟩
  unfold weight P Profile.window euler
  simp_rw [mul_left_comm (exp _) (D.d i)]
  rw [integral_const_mul,H.shifted b (R.times i)]
  ring

end Ray
end Data

end Pollock.Explicit
