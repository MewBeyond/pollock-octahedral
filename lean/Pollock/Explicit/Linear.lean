module

public import Pollock.Explicit.Identity

/-! Linear combinations of tests preserve the identity, including multiplicities and both poles. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side
namespace Data.Identity
variable {I J : Type} {D : Data I J} {F G : ℝ → ℝ}

theorem congr (R : D.Ray) (A : D.Identity F) (e : ∀ t, 0 ≤ t → F t = G t) :
    D.Identity G := by
  obtain ⟨V,P,hv,hp,hz⟩ := A.trace
  refine ⟨fun f hf => (A.products f hf).congr_fun (fun t ht => ?_) measurableSet_Ioi,
    fun j => (A.regular j).congr_fun (fun t ht => ?_) measurableSet_Ioi,V,P,
    hv.congr_fun (fun j => ?_), hp.congr_fun (fun i => ?_),?_⟩
  · simp only [e t (le_of_lt ht)]
  · simp only [e 0 le_rfl,e t (le_of_lt ht)]
  · exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
      by rw [e 0 le_rfl,e t (le_of_lt ht)]
  · rw [e _ (R.times i)]
  have u (f : ℝ → ℝ) : integrate f F = integrate f G :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [e t (le_of_lt ht)]
  rw [← u,← e 0 le_rfl]
  exact hz.congr_fun fun _ => (u _).symm

theorem scale (A : D.Identity F) (c : ℝ) : D.Identity (fun t => c*F t) := by
  obtain ⟨V,P,hv,hp,hz⟩ := A.trace
  refine ⟨fun f hf => IntegrableOn.congr_fun ((A.products f hf).const_mul c)
    (fun t _ => ?_) measurableSet_Ioi,fun j => IntegrableOn.congr_fun
    ((A.regular j).const_mul c) (fun t _ => ?_) measurableSet_Ioi,c*V,c*P,
    (hv.mul_left c).congr_fun (fun j => ?_), (hp.mul_left c).congr_fun (fun i => ?_),?_⟩
  · ring
  · ring
  · unfold laplace
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  · ring
  have u (f : ℝ → ℝ) : c*integrate f F = integrate f (fun t => c*F t) := by
    unfold integrate
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  rw [← u]
  convert (hz.mul_left c).congr_fun (g := fun n => integrate (wave (D.γ n))
    (fun t => c*F t)) (fun _ => (u _).symm) using 1
  ring

theorem add (A : D.Identity F) (B : D.Identity G) : D.Identity (fun t => F t + G t) := by
  obtain ⟨V,P,hv,hp,hz⟩ := A.trace
  obtain ⟨W,Q,hw,hq,hy⟩ := B.trace
  refine ⟨fun f hf => IntegrableOn.congr_fun ((A.products f hf).add (B.products f hf))
    (fun t _ => ?_) measurableSet_Ioi,fun j => IntegrableOn.congr_fun
    ((A.regular j).add (B.regular j)) (fun t _ => ?_) measurableSet_Ioi,V+W,P+Q,
    (hv.add hw).congr_fun (fun j => ?_), (hp.add hq).congr_fun (fun i => ?_),?_⟩
  · simp only [Pi.add_apply];ring
  · simp only [Pi.add_apply];ring
  · unfold laplace
    rw [← integral_add (A.regular j) (B.regular j)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  · ring
  have u {f : ℝ → ℝ} (hf : Mild f) :
      integrate f F + integrate f G = integrate f (fun t => F t+G t) := by
    unfold integrate
    rw [← integral_add (A.products f hf) (B.products f hf)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  rw [← u mild_pole]
  convert (hz.add hy).congr_fun (g := fun n => integrate (wave (D.γ n))
    (fun t => F t+G t)) (fun _ => (u (mild_wave _)).symm) using 1
  ring

end Data.Identity

end Pollock.Explicit
