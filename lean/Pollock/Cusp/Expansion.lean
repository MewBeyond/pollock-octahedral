module

public import Pollock.Cusp.Automorphy

/-! Nonconstant theta series at a cusp. The constant terms agree for
    every genus member. A convex average cannot enlarge the bound. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel

open Real Jacobi

theorem gaussian_le {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 0 < k) :
    gaussian x k ≤ exp (-(speed*x)/2)*gaussian 0 k := by
  unfold gaussian
  rw [← exp_add,exp_le_exp]
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_left h (mul_pos speed_pos hx).le]

def singleBound (d : ℕ) (x : ℝ) :=
  √(radical d:ℝ)*√((50/43:ℝ)^3)*(51/50)*exp (-(speed*x)/2)

theorem singleBound_nonneg (d : ℕ) (x : ℝ) : 0 ≤ singleBound d x := by
  unfold singleBound
  positivity

variable {N d : ℕ} {r : Bottom N d}

def Row.Lift.leading (p : Row.Lift r) (z : ℂ) :=
  mainForm.gauss (p.A 0 0 : ZMod p.c) 0 * p.constant z

theorem nonconstant (p : Row.Lift r) {q : Integral} (g : Genus q)
    {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖p.slash q (coordinate x t) - p.leading (coordinate x t)‖ ≤
      singleBound (p.c.gcd 29640) x := by
  let M := √(radical (p.c.gcd 29640):ℝ)/√59280
  let z := coordinate x t
  have hz : 0 < z.im := by unfold z; rw [height]; linarith
  have w := (p.transformation g hz).sub (hasSum_ite_eq (0 : Triple ℤ) (p.leading z))
  have h := (comparison g).mul_left (M*exp (-(speed*x)/2))
  refine le_trans (w.norm_le_of_bounded h (fun v => ?_)) ?_
  · by_cases hv : v = 0
    · simp only [hv,ite_true,linear_zero,p.coefficient_zero,genus_constant (g.equivalent p.c),
        Row.Lift.leading,sub_self,norm_zero]
      unfold M gaussian
      positivity
    rw [ite_eq_right hv,sub_zero,norm_mul,p.coefficient_norm _ hx,mul_div_left_comm,
      mul_comm (gaussian x _)]
    have h1 := genus_multiplier (g.equivalent p.c) p.unit (linear p.c v)
    rw [Real.sqrt_div (by positivity)] at h1
    have h2 := gaussian_le hx (g.frequency_pos hv)
    rw [mul_assoc]
    exact mul_le_mul h1 h2 (by unfold gaussian; positivity) (by unfold M; positivity)
  · unfold M singleBound
    have e := primal_bound (q.shells g.positive)
    calc
      _ = √(radical (p.c.gcd 29640):ℝ)*√((50/43:ℝ)^3) * primal (q.shells g.positive) *
          exp (-(speed*x)/2) := by field_simp
      _ ≤ _ := by gcongr

structure Average where
  n : ℕ
  w : Fin n → ℝ
  pos : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  Q : Fin n → Integral
  genus : ∀ i, Genus (Q i)

def Average.cusp (a : Average) (z : ℂ) :=
  theta mainForm z - ∑ i, (a.w i:ℂ)*theta (a.Q i) z

def transform (a : Average) (p : Row.Lift r) (z : ℂ) :=
  a.cusp (p.move z) / (p.norming z:ℂ)

theorem average_bound (a : Average) (p : Row.Lift r) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖transform a p (coordinate x t)‖ ≤ 2*singleBound (p.c.gcd 29640) x := by
  let z := coordinate x t
  let v := p.leading z
  let B := singleBound (p.c.gcd 29640) x
  have e : ∑ i, (a.w i:ℂ) = 1 := by exact_mod_cast a.mass
  have h : ‖∑ i, (a.w i:ℂ)*(p.slash (a.Q i) z-v)‖ ≤ B := by
    calc
      _ ≤ ∑ i, a.w i*B := by
        apply norm_sum_le_of_le
        intro i _
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (a.pos i)]
        exact mul_le_mul_of_nonneg_left (nonconstant p (a.genus i) hx t) (a.pos i)
      _ = B := by rw [← Finset.sum_mul,a.mass,one_mul]
  have eq : transform a p z =
      (p.slash mainForm z-v) - ∑ i, (a.w i:ℂ)*(p.slash (a.Q i) z-v) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,e,one_mul]
    simp only [transform,Average.cusp,Row.Lift.slash,sub_div,Finset.sum_div,mul_div_assoc]
    ring
  change ‖transform a p z‖ ≤ _
  rw [eq,two_mul]
  exact le_trans (norm_sub_le _ _) (add_le_add (nonconstant p main_genus hx t) h)

end Pollock.Waibel
