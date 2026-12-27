module

public import Pollock.Gaussian

/-! Quadratic Gauss sums with a possibly degenerate polarization, also
    for even modulus. No diagonalization into one-variable sums is used. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel

open ComplexConjugate
variable {G A : Type} [AddCommGroup G] [Fintype G] [AddCommGroup A]

structure Character (A : Type) [AddCommGroup A] where
  e : A → ℂ
  unit : ∀ t, ‖e t‖ = 1
  plus : ∀ x y, e (x+y) = e x * e y
  minus : ∀ x y, e (x-y) = e x * conj (e y)
  faithful : ∀ x, x ≠ 0 → e x ≠ 1

def correlation (e : Character A) (q : G → A) (w : G) :=
  ∑ x : G, e.e (q (w+x)-q x)

theorem sum_sq (e : Character A) (q : G → A) :
    (∑ x, e.e (q x)) * conj (∑ x, e.e (q x)) = ∑ w, correlation e q w := by
  simp only [map_sum,Fintype.sum_mul_sum,correlation,e.minus]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact (Equiv.sum_comp (Equiv.addRight y) (fun x => e.e (q x) * conj (e.e (q y)))).symm

theorem cancel (e : Character A) (q : G → A) (B : G → G → A)
    (polar : ∀ w x t, q (w+(x+t))-q (x+t) = q (w+x)-q x + B w t)
    (w t : G) (ht : B w t ≠ 0) : correlation e q w = 0 := by
  have a : e.e (B w t) * correlation e q w = 1 * correlation e q w := by
    unfold correlation
    rw [one_mul,Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun x => ?_
    change e.e (B w t) * e.e (q (w+x)-q x) = e.e (q (w+(x+t))-q (x+t))
    rw [polar,e.plus,mul_comm]
  by_contra ne
  exact e.faithful _ ht (mul_right_cancel₀ ne a)

theorem gauss_bound (e : Character A) (q : G → A) (B : G → G → A)
    (polar : ∀ w x t, q (w+(x+t))-q (x+t) = q (w+x)-q x + B w t)
    (ker : Finset G) (hk : ∀ w, w ∉ ker → ∃ t, B w t ≠ 0) :
    ‖∑ x, e.e (q x)‖ ^ 2 ≤ (ker.card:ℝ)*Fintype.card G := by
  have h : (∑ w ∈ ker, correlation e q w) = ∑ w, correlation e q w := by
    refine Finset.sum_subset (Finset.subset_univ ker) fun w _ hw => ?_
    obtain ⟨t,ht⟩ := hk w hw
    exact cancel e q B polar w t ht
  have a (w : G) : ‖correlation e q w‖ ≤ (Fintype.card G:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [e.unit]
  have b := norm_sum_le_of_le ker (n := fun _ => (Fintype.card G:ℝ)) (fun w _ => a w)
  rw [h, ← sum_sq,norm_mul,Complex.norm_conj, ← sq] at b
  simpa using b

theorem multiplier {z : ℂ} {d r c : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h : ‖z‖ ^ 2 ≤ r * c) :
    ‖z‖ / (Real.sqrt c * Real.sqrt d) ≤ Real.sqrt (r/d) := by
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,mul_pow,Real.sq_sqrt hc.le,Real.sq_sqrt hd.le]
  field_simp
  linarith

end Pollock.Waibel
