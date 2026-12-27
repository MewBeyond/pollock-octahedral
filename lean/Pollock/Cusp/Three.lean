module

public import Pollock.Cusp.Diagonal

/-! Three-dimensional Poisson summation for a single congruence class.
    Both series are absolutely convergent. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel.Jacobi

open Real Complex

def heat (a : ℂ) (x : ℝ) := cexp (-π*a*x)

theorem norm_heat (a : ℂ) (x : ℝ) : ‖heat a x‖ = rexp (-π*a.re*x) := by
  simp [heat,Complex.norm_exp]

def gain (a : ℂ) : ℂ := 1/((a^(1/2:ℂ))^3 * (√7410:ℝ))

theorem gain_norm (a : ℂ) : ‖gain a‖ = 1/((√‖a‖)^3 * √7410) := by
  rw [gain,norm_div,norm_mul,norm_one,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow ‖a‖,← Complex.norm_cpow_real]
  push_cast
  rfl

def direct (q : Integral) (a : ℂ) (v : Triple ℤ) := heat a ((q.eval v:ℤ):ℝ)
def dual (q : Integral) (a : ℂ) (v : Triple ℤ) := heat a (q.frequency v/7410)

def node (c : ℕ) (r v : Triple ℤ) : Triple ℤ := fun i => r i+c*v i
def residue (c : ℕ) (r v : Triple ℤ) := wave ((v ⬝ᵥ r : ℤ) : ℝ) (1/c)

def input : Box3 ≃ Triple ℤ where
  toFun p := ![p.2,p.1.2,p.1.1]
  invFun v := ((v 2,v 1),v 0)
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i <;> rfl

def output : Box3 ≃ Triple ℤ where
  toFun p := ![p.1.1,p.1.2,p.2]
  invFun v := ((v 0,v 1),v 2)
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i <;> rfl

theorem input_apply (p : Box3) : input p = ![p.2,p.1.2,p.1.1] := rfl

theorem output_apply (p : Box3) : output p = ![p.1.1,p.1.2,p.2] := rfl

variable {q : Integral} {P : Pivots} {c : ℕ} [NeZero c]

theorem Pivots.gain_eq (g : Genus q) (f : P.fits q) (a : ℂ) :
    P.scale a = gain a := by
  have h : (√P.r)*(√P.s)*(√P.t) = √7410 := by
    rw [← Real.sqrt_mul P.hr.le,← Real.sqrt_mul (mul_pos P.hr P.hs).le,P.volume g f]
  unfold scale factor gain
  rw [← h]
  push_cast
  ring

theorem Pivots.shifted (g : Genus q) (f : P.fits q) (r v : Triple ℤ) :
    ((q.eval (node c r v) : ℤ) : ℝ) = (c:ℝ)^2 *
      P.primalQ (v 0+r 0/(c:ℝ)) (v 1+r 1/(c:ℝ)) (v 2+r 2/(c:ℝ)) := by
  rw [P.primal g f]
  unfold node primalQ
  push_cast
  have hc : (c:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
  field_simp
  ring

theorem source_eq (g : Genus q) (f : P.fits q) (a : ℂ) (r : Triple ℤ) (p : Box3) :
    P.source (a*c^2) (r 0/(c:ℝ)) (r 1/(c:ℝ)) (r 2/(c:ℝ)) p =
      direct q a (node c r (input p)) := by
  rw [direct,P.shifted g f]
  simp [Pivots.source,Pivots.tail,Pivots.slide,input_apply,bell,heat,← Complex.exp_add,Pivots.primalQ]
  congr 1
  ring

omit [NeZero c] in
theorem target_eq (g : Genus q) (f : P.fits q) (a : ℂ) (r : Triple ℤ) (p : Box3) :
    P.target a (r 0/(c:ℝ)) (r 1/(c:ℝ)) (r 2/(c:ℝ)) p =
      dual q a⁻¹ (output p) * residue c r (output p) := by
  rw [dual,P.dual g f]
  simp [Pivots.target,output_apply,bell,heat,wave,residue,← Complex.exp_add,Pivots.dualQ,
    dotProduct,Fin.sum_univ_three]
  congr 1
  ring

theorem dilated {a : ℂ} (ha : 0 < a.re) (c : ℕ) [NeZero c] : 0 < (a*c^2).re := by
  rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.mul_re]
  have := NeZero.pos c
  simpa only [ofReal_re,ofReal_im,mul_zero,sub_zero] using mul_pos ha (show 0 < (c:ℝ)^2 by positivity)

theorem three (g : Genus q) {a : ℂ} (ha : 0 < a.re) (c : ℕ) [NeZero c] (r : Triple ℤ) :
    Summable (fun v => direct q a (node c r v)) ∧
    Summable (fun v => dual q (a*c^2)⁻¹ v * residue c r v) ∧
    (∑' v, direct q a (node c r v)) =
      gain (a*c^2) * ∑' v, dual q (a*c^2)⁻¹ v * residue c r v := by
  obtain ⟨P,f⟩ := diagonalize g
  have h := dilated ha c
  refine ⟨input.summable_iff.mp ((P.source_sum h _ _ _).congr (source_eq g f a r)),
    output.summable_iff.mp ((P.target_sum h _ _ _).congr (target_eq g f _ r)),?_⟩
  rw [← input.tsum_eq,← output.tsum_eq]
  simp_rw [← source_eq g f,← target_eq g f]
  rw [P.transform h,P.gain_eq g f]

theorem plain (g : Genus q) {a : ℂ} (ha : 0 < a.re) :
    Summable (direct q a) ∧ Summable (dual q a⁻¹) ∧
    (∑' v, direct q a v) = gain a * ∑' v, dual q a⁻¹ v := by
  have e (v : Triple ℤ) : node 1 0 v = v := by funext i; simp [node]
  simpa [e,residue] using three g ha 1 0

end Pollock.Waibel.Jacobi
