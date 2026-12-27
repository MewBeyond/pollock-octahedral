module

public import Pollock.Moment.Window

/-! Evaluate both prime sums before combining them. The series run over
    all primes and all positive exponents. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment.Tent
open Finset Real

def transform (ε x u : ℝ) := weight u + ε/2*(weight (u-center x)+weight (u+center x))

variable {x u ε : ℝ} {q d : ℕ}

theorem left (h₁ : u ≤ -h) : weight u = 0 := by
  rw [weight,max_eq_left]
  exact sub_nonpos.mpr ((one_le_div hpos).mpr ((by linarith : h ≤ -u).trans (neg_le_abs u)))

theorem right (h₁ : h ≤ u) : weight u = 0 := by
  rw [weight,max_eq_left]
  exact sub_nonpos.mpr ((one_le_div hpos).mpr (h₁.trans (le_abs_self u)))

theorem origin (hx : 1 ≤ x) : transform ε x 0 = 1 := by
  have h₁ : h ≤ center x := le_add_of_nonneg_left (Real.log_nonneg hx)
  rw [transform,left (by linarith : 0-center x ≤ -h),right (by linarith : h ≤ 0+center x)]
  simp [weight]

theorem support_of_transform (hx : 1 ≤ x) (hn : 2 ≤ u) :
    transform ε x (Real.log u) = ε/2 * weight (Real.log u - center x) := by
  have hz : h ≤ Real.log u := by
    rw [← Real.exp_le_exp,Real.exp_log (by linarith)]
    exact (Real.exp_le_exp.mpr (show h ≤ 2*h by linarith [hpos])).trans
      (width.trans (by linarith))
  have hc : h ≤ center x := le_add_of_nonneg_left (Real.log_nonneg hx)
  rw [transform,right hz,right (show h ≤ Real.log u + center x by linarith [hpos]),
    add_zero,zero_add]

theorem transform_zero (hx : 1 ≤ x) (hn : 2 ≤ u)
    (hout : ¬ (x < u ∧ u ≤ x * Real.exp (2*h))) :
    transform ε x (Real.log u) = 0 := by
  rw [support_of_transform hx hn]
  rcases le_or_gt u x with e|e
  · have a := Real.log_le_log (by linarith) e
    rw [left (by unfold center;linarith : Real.log u-center x ≤ -h),mul_zero]
  have a := Real.log_le_log (show 0 < x * Real.exp (2*h) from
    mul_pos (by linarith) (Real.exp_pos _)) (le_of_not_ge (fun k => hout ⟨e,k⟩))
  rw [Real.log_mul (by linarith) (Real.exp_pos _).ne',Real.log_exp] at a
  rw [right (by unfold center;linarith : h ≤ Real.log u-center x),mul_zero]

def primeTerm (χ : DirichletCharacter ℂ q) (F : ℝ → ℝ) (r : ℕ × ℕ) :=
  if r.1.Prime ∧ 0 < r.2 then
    L r.1 * (χ (↑r.1 ^ r.2)).re * F (L (r.1^r.2)) / Real.sqrt ((r.1:ℝ)^r.2)
  else 0

def primeSide (χ : DirichletCharacter ℂ q) (ε x : ℝ) :=
  ∑ r ∈ window x, primeTerm χ (transform ε x) r

theorem power_ge {p k : ℕ} (h : p.Prime ∧ 0 < k) : 2 ≤ (p:ℝ)^k := by
  exact_mod_cast h.1.two_le.trans (Nat.le_self_pow h.2.ne' p)

theorem prime_sum (χ : DirichletCharacter ℂ q) (ε : ℝ) (hx : 1 ≤ x) :
    HasSum (primeTerm χ (transform ε x)) (primeSide χ ε x) := by
  apply hasSum_sum_of_ne_finset_zero
  intro r hr
  unfold primeTerm
  split
  · rename_i he
    have hn : ¬ (x < (r.1:ℝ)^r.2 ∧ (r.1:ℝ)^r.2 ≤ x * Real.exp (2*h)) :=
      fun e => hr (mem_window.mpr ⟨he.1,he.2,e⟩)
    unfold L
    rw [Nat.cast_pow,transform_zero hx (power_ge he) hn,mul_zero,zero_div]
  rfl

def trivial : DirichletCharacter ℂ 1 := 1

theorem trivial_eq (n : ZMod 1) : trivial n = 1 := by
  rw [Subsingleton.elim n 1,map_one]

theorem prime_diff (hd : 0 < d) (hx : 1 ≤ x) {r : ℕ × ℕ} (hr : r ∈ window x) :
    -primeTerm trivial (transform (-1) x) r -
    primeTerm (Kronecker.primitive hd) (transform 1 x) r =
      summand (support hd x) r.1 / 2 := by
  have e := mem_window.mp hr
  have he := And.intro e.1 e.2.1
  have k : exponent x r.1 = r.2 := exp_eq hr
  have ch : (Kronecker.primitive hd ((r.1:ZMod _) ^ r.2)).re = Kronecker.real hd r.1 ^ r.2 := by
    rw [map_pow,← (Kronecker.real_values hd r.1).1,← Complex.ofReal_pow,Complex.ofReal_re]
  rw [primeTerm,primeTerm,ite_eq_left he,ite_eq_left he,trivial_eq,ch,Complex.one_re]
  simp only [summand,support,k,L,Nat.cast_pow,support_of_transform hx (power_ge he)]
  ring

theorem signed (hd : 0 < d) (hx : 1 ≤ x) :
    -primeSide trivial (-1) x - primeSide (Kronecker.primitive hd) 1 x =
      series (support hd x) / 2 := by
  have eq : series (support hd x) = ∑ r ∈ window x, summand (support hd x) r.1 :=
    sum_image (injective x)
  rw [eq,primeSide,primeSide,← sum_neg_distrib,← sum_sub_distrib,sum_div]
  exact sum_congr rfl fun _ hr => prime_diff hd hx hr

end Pollock.Moment.Tent
