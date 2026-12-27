module

public import Pollock.Cusp.Line

/-! Absolute convergence on triangular lattices. At each step an
    integral translation gives a uniform Gaussian majorant. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel.Jacobi

open Real Complex

def envelope (L : ℝ) (n : ℤ) := rexp L * rexp (-(L/2)*(n:ℝ)^2)

theorem envelope_sum {L : ℝ} (h : 0 < L) : Summable (envelope L) := by
  have e := Real.summable_exp_nat_mul_of_ge (c := -(L/2)) (by linarith)
    (f := fun n => (n:ℝ)^2) (by
      intro n
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n)
  apply Summable.of_nat_of_neg <;> simpa [envelope] using e.mul_left (rexp L)

variable {a : ℂ} {r : ℝ}

theorem majorant (ha : 0 < a.re) (hr : 0 < r) (x : ℝ) (n : ℤ) :
    ‖bell a r (n+x)‖ ≤ envelope (π*a.re*r) (n+⌊x⌋) := by
  rw [norm_bell,envelope,← Real.exp_add,Real.exp_le_exp,Int.cast_add]
  have b : (x-⌊x⌋)^2 ≤ (1:ℝ) := by
    nlinarith [Int.floor_le x,Int.lt_floor_add_one x]
  have u : ((n:ℝ)+⌊x⌋)^2 ≤ 2*(((n:ℝ)+x)^2+1) := by
    nlinarith [sq_nonneg ((n:ℝ)+x+(x-⌊x⌋))]
  linarith [mul_le_mul_of_nonneg_left u (show 0 ≤ π*a.re*r by positivity)]

theorem bell_sum (ha : 0 < a.re) (hr : 0 < r) (x : ℝ) :
    Summable fun n : ℤ => bell a r (n+x) :=
  Summable.of_norm_bounded ((Equiv.addRight ⌊x⌋).summable_iff.mpr
    (envelope_sum (by positivity : 0 < π*a.re*r))) (majorant ha hr x)

variable {β : Type}

def translate (t : β → ℝ) : β × ℤ ≃ β × ℤ where
  toFun p := (p.1,p.2+⌊t p.1⌋)
  invFun p := (p.1,p.2-⌊t p.1⌋)
  left_inv _ := by simp
  right_inv _ := by simp

theorem shear (ha : 0 < a.re) (hr : 0 < r) {g : β → ℂ} (hg : Summable g) (t : β → ℝ)
    {f : β × ℤ → ℂ} (h : ∀ b n, ‖f (b,n)‖ = ‖g b‖ * ‖bell a r (n+t b)‖) :
    Summable f := by
  have m := hg.norm.mul_of_nonneg (envelope_sum (by positivity : 0 < π*a.re*r))
    (fun _ => norm_nonneg _) (fun _ => by unfold envelope; positivity)
  refine Summable.of_norm_bounded ((translate t).summable_iff.mpr m) ?_
  rintro ⟨b,n⟩
  rw [h]
  exact mul_le_mul_of_nonneg_left (majorant ha hr _ _) (norm_nonneg _)

theorem swap {γ : Type} {g : β → ℂ} {h : γ → ℂ} (hg : Summable g) (hh : Summable h)
    {f : β → γ → ℂ} (e : ∀ b c, ‖f b c‖ = ‖g b‖ * ‖h c‖) :
    (∑' c, ∑' b, f b c) = ∑' b, ∑' c, f b c := by
  apply Summable.tsum_comm
  apply Summable.of_norm
  exact (hg.norm.mul_of_nonneg hh.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
    fun p => (e p.1 p.2).symm

end Pollock.Waibel.Jacobi
