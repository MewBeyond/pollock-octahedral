module

public import Pollock.Moment.Kernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-! Pair the gamma shifts of the trivial and odd characters. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment.Tent

def digamma (δ : ℕ) : ℝ :=
  ((Complex.digamma ((1+2*(δ:ℂ))/4)).re - Real.log Real.pi)/2

theorem duplication : digamma 0 + digamma 1 =
    -Real.eulerMascheroniConstant - Real.log (8*Real.pi) := by
  have h := Complex.digamma_two_mul (s := 1/4) (by
    intro m hm
    have v := congrArg Complex.re hm
    norm_num at v
    linarith only [v,Nat.cast_nonneg (α := ℝ) m])
  rw [show 2*((1:ℂ)/4) = 1/2 by ring,Complex.digamma_one_half,
    show (1:ℂ)/4+1/2 = 3/4 by ring] at h
  have eq : (Complex.digamma (1/4)+Complex.digamma (3/4))/2 =
      -3*Complex.log 2 - Real.eulerMascheroniConstant := by linear_combination -h
  have t := congrArg Complex.re eq
  rw [show -(3:ℂ)*Complex.log 2 = -(Complex.log 2+Complex.log 2+Complex.log 2) by ring] at t
  simp only [Complex.div_ofNat_re,Complex.add_re,Complex.sub_re,Complex.ofReal_re,
    Complex.neg_re,Complex.log_re] at t
  norm_num at t
  rw [Real.log_mul (by norm_num) Real.pi_ne_zero,show (8:ℝ)=2^3 by norm_num,Real.log_pow]
  unfold digamma
  norm_num
  linarith only [t]

theorem away_summable {x : ℝ} (hx : 2 ≤ x) : Summable (away x) := by
  have s := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right (h/2)
  apply Summable.of_norm_bounded s.summable
  intro j
  have hh := hpos
  have hj := pos j
  have t := pow_le_pow_left₀ (interval j).1 (interval j).2.2 2
  have a := mul_le_mul (exponential hx j) t (by positivity) (by positivity)
  rw [away,norm_div,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  linarith only [a]

theorem paired {x a b : ℝ} (hx : 2 ≤ x)
    (he : HasSum (fun j => archTerm (transform (-1) x) (2*j)) a)
    (ho : HasSum (fun j => archTerm (transform 1 x) (2*j+1)) b) :
    ∃ c e, HasSum atZero c ∧ HasSum (away x) e ∧ a+b=c+e := by
  have hu : 1 ≤ x := by linarith
  have h : HasSum (fun j => atZero j + away x j) (a+b) :=
    HasSum.even_add_odd (he.congr_fun fun j => (laplace_even j hu).symm)
      (ho.congr_fun fun j => (laplace_odd j hu).symm)
  have f := (away_summable hx).hasSum
  exact ⟨a+b-∑' j, away x j,_,(h.sub f).congr_fun (fun j => (add_sub_cancel_right _ _).symm),
    f,(sub_add_cancel _ _).symm⟩

end Pollock.Moment.Tent
