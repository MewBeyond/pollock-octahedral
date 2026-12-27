module

public import Pollock.Explicit.Ray

/-! Recover the compact explicit formula from the real ray by uniqueness in the width variable. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side
namespace Data
variable {I J : Type} (D : Data I J)

/-- The explicit formula on the positive half of an even test function. -/
structure Identity (F : ℝ → ℝ) : Prop where
  products : ∀ f, Mild f → IntegrableOn (fun t => F t*f t) (Ioi 0)
  regular : ∀ j, IntegrableOn (fun t => radius (D.r j) t * (F 0 - F t)) (Ioi 0)
  trace : ∃ G P : ℝ, HasSum (fun j => laplace (D.r j) F) G ∧
    HasSum (fun i => D.d i*F (D.t i)) P ∧
    HasSum (fun n => integrate (wave (D.γ n)) F)
      (D.e*integrate pole F + D.c*F 0 + G - P)

def defect (H : Profile) (L : ℝ) := total (D.Z H) L -
  (D.e*H.conv pole L + D.c*H.value L + total (D.A H) L - total (D.P H) L)

namespace Ray
variable {D} (R : D.Ray) (H : Profile)
include R

theorem continuous_defect : ContinuousOn (D.defect H) (Ici 0) :=
  (R.zeros H).continuous.sub
    (((continuousOn_const.mul (H.conv_continuous mild_pole).continuousOn).add
      (continuousOn_const.mul H.continuous.continuousOn)).add
      (R.archimedean H).continuous |>.sub (R.primes H).continuous)

variable [Countable I] [Countable J]

theorem vanishing (b : ℝ) (hb : H.a+2 < b) : Eval 0 (weight b (D.defect H)) 0 := by
  have ha : H.a < b := by linarith
  have hp : 1 < b := by linarith [H.large]
  obtain ⟨G,P,hG,hP,hZ⟩ := R.identity b hp
  have z := (R.zeros H).transform ha
    (fun n => H.transmute ha (mild_wave _) (wave_eval hp _)) (hZ.mul_left (H.mass b))
  have r := (R.archimedean H).transform ha
    (fun j => H.arch_eval (R.pos j) ha) (hG.mul_left (H.mass b))
  have p := (R.primes H).transform hb (R.prime_eval H hb) (hP.mul_left (H.mass b))
  have e := (H.transmute ha mild_pole (pole_eval hp)).scale D.e
  have c := (H.weighted ha).scale D.c
  refine (z.sub (((e.add c).add r).sub p)).change (fun L _ => ?_) (by ring)
  unfold weight defect
  ring

theorem formula {L : ℝ} (hL : 0 < L) : D.Identity (H.window L) := by
  refine ⟨fun _ hf => H.product_ok hf L, fun j => H.arch_ok (R.pos j) L, ?_⟩
  have h := uniqueness (R.continuous_defect H) (R.vanishing H) L hL
  rw [defect,sub_eq_zero,show H.value L = H.window L 0 by simp [Profile.window]] at h
  refine ⟨total (D.A H) L,total (D.P H) L,((R.archimedean H).summable hL.le).hasSum,
    ((R.primes H).summable hL.le).hasSum,?_⟩
  exact h ▸ (show HasSum (fun n => integrate (wave (D.γ n)) (H.window L))
    (total (D.Z H) L) from ((R.zeros H).summable hL.le).hasSum)

end Ray
end Data

end Pollock.Explicit
