module

public import Pollock.Moment.First
public import Pollock.Moment.Walk

/-! The diagonal of the Hecke operator and its square, obtained from
    the orthonormal frame. The input matrix only counts neighbours. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Sharp Pollock.Even

variable {A d p : ℕ} {f X : Fin d → ℝ} {M : Volume A d f}

structure Neighbors (M : Volume A d f) (p : ℕ) (X : Fin d → ℝ) where
  T : Fin (d+1) → Fin (d+1) → ℕ
  degree : ∀ u, ∑ v, T u v = p+1
  eigen : ∀ i u, ∑ v, (T u v:ℝ) * M.frame.U v i.succ =
    Real.sqrt p * X i * M.frame.U u i.succ

namespace Neighbors
variable (N : Neighbors M p X)

theorem apply (w : Fin d → ℝ) (a : ℝ) (u : Fin (d+1)) :
    (∑ v, (N.T u v:ℝ) * (M.μ 0 * (a + ∑ i, w i*M.frame.U v i.succ))) =
      M.μ 0 * (((p:ℝ)+1)*a + ∑ i, (w i*(Real.sqrt p*X i)) * M.frame.U u i.succ) := by
  have deg : ∑ v, (N.T u v:ℝ) = p+1 := by exact_mod_cast N.degree u
  simp_rw [mul_left_comm (↑(N.T u _):ℝ) (M.μ 0),← Finset.mul_sum]
  congr 1
  simp only [mul_add,mul_sum,sum_add_distrib,← Finset.sum_mul,deg]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  simp_rw [mul_left_comm (↑(N.T u _):ℝ) (w i),← Finset.mul_sum,N.eigen]
  ring

theorem column (u : Fin (d+1)) :
    (N.T u 0:ℝ) = M.μ 0 * ((p:ℝ)+1 + ∑ i, (f i*(Real.sqrt p*X i))*M.frame.U u i.succ) := by
  have g := N.apply f 1 u
  simp only [M.frame.inverse,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at g
  exact g

include N in
theorem nonnegative :
    0 ≤ (p:ℝ)+1+Real.sqrt p*∑ i, (f i)^2*X i := by
  have h := N.column 0
  simp only [M.frame.atBase] at h
  have e : 0 ≤ ((p:ℝ)+1+∑ i, (f i*(Real.sqrt p*X i))*f i) := by
    apply nonneg_of_mul_nonneg_right _ (M.positive 0)
    rw [← h]
    positivity
  rw [mul_sum]
  convert e using 2
  exact sum_congr rfl (fun _ _ => by ring)

def loops : ℕ := ∑ u, N.T 0 u * N.T u 0

theorem second :
    (N.loops:ℝ) = M.μ 0 * (((p:ℝ)+1)^2 + p*∑ i, (f i)^2*(X i)^2) := by
  unfold loops
  rw [Nat.cast_sum]
  simp_rw [Nat.cast_mul,N.column]
  rw [N.apply]
  simp only [M.frame.atBase]
  congr 1
  rw [sq ((p:ℝ)+1),mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  linear_combination ((f i)^2*(X i)^2)*Real.sq_sqrt (Nat.cast_nonneg p)

end Neighbors

end Pollock.Moment
