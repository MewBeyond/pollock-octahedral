module

public import Pollock.Even.Volume
public import Pollock.Even.Shape

/-! Coupling dimension with the mass of the specified class. -/
@[expose] public section
noncomputable section
namespace Pollock.Even

theorem budget (A : ℕ) :
    -4.386 + weighted A 0.30648 1.3942 3.11732 2.46968 - L (gain A) ≤ -0.34832 := by
  have h₃ : (flag A 3 : ℝ) ≤ 1 := by exact_mod_cast flag_le A 3
  have t := lowLog (x := 3) (y := 1) (k := 109) (n := 100)
    (by decide) (by decide) (by decide +kernel)
  have s := lowLog (x := 7) (y := 1) (k := 194) (n := 100)
    (by decide) (by decide) (by decide +kernel)
  have u := lowLog (x := 26) (y := 1) (k := 325) (n := 100)
    (by decide) (by decide) (by decide +kernel)
  norm_num at t s u
  have f : 247 ∣ A ↔ 13 ∣ A ∧ 19 ∣ A := by omega
  have e : flag A 3 = (if 3 ∣ A then 1 else 0) := rfl
  rw [e] at h₃
  by_cases h : 5 ∣ A <;> by_cases i : 13 ∣ A <;> by_cases j : 19 ∣ A <;>
    simp only [weighted,gain,flag,f,h,i,j,ite_true,ite_false,Nat.cast_one,Nat.cast_zero,
      pow_zero,pow_one,L_one,and_self,and_false,false_and] <;>
    linarith only [h₃,t,s,u]

theorem spectral_size {A d : ℕ} {f c : Fin d → ℝ}
    (M : Volume A d f) (ha : A ∣ 3705)
    (h : ∀ i, (H A:ℝ)^2 * (c i)^2 < gain A) : 0 < 1 + ∑ i, f i * c i := by
  by_cases hd : d = 0
  · have : IsEmpty (Fin d) := by rw [hd]; infer_instance
    simp
  have : NeZero d := ⟨hd⟩
  have ht : (∑ i, (H A:ℝ)^2 * (c i)^2) < ∑ _ : Fin d, (gain A:ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul,mul_comm (d:ℝ)] at ht
  have ds := Nat.cast_le (α := ℝ) |>.mpr (M.dimension ha)
  rw [Nat.cast_mul, Nat.cast_mul] at ds
  have hp : 0 < (H A:ℝ) := by unfold H; positivity
  have a : (H A:ℝ) * ∑ i, (c i)^2 < (↑(3^flag A 5:ℕ):ℝ) := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [ht,ds]
  have t := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f c
  have u := mul_le_mul_of_nonneg_right (M.bessel ha) (show 0 ≤ ∑ i, (c i)^2 by positivity)
  have v := mul_le_mul_of_nonneg_left t (show 0 ≤ (↑(3^flag A 5:ℕ):ℝ) by positivity)
  have g : (∑ i, f i * c i)^2 < 1 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (↑(3^flag A 5:ℕ):ℝ) by positivity)
    linarith only [a,u,v]
  nlinarith

end Pollock.Even
