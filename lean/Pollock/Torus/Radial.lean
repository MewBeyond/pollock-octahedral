module

public import Pollock.Torus.Distance
public import Pollock.Torus.GoodFactors

/-! Absolute convergence and total mass of the spherical coefficients.
    Factor the recurrence into two first-order differences. This proof
    does not divide by the difference of the Satake parameters. -/
@[expose] public section
noncomputable section
namespace Pollock.Torus.CST
open Chandee Finset Real
open scoped ComplexConjugate

def series (r s : ℂ) (n : ℕ) := ∑ k ∈ range (n+1), r^k*s^(n-k)

theorem series_step (r s : ℂ) (n : ℕ) :
    series r s (n+1) = r*series r s n + s^(n+1) := by
  rw [series,series,sum_range_succ',mul_sum]
  simp only [pow_zero,one_mul,tsub_zero,Nat.succ_sub_succ_eq_sub,pow_succ' r,
    mul_assoc]

theorem absolute {f : ℕ → ℂ} {r s : ℂ} (hr : ‖r‖ < 1) (hs : ‖s‖ < 1) (h : f 0 = 1)
    (e : ∀ n, f (n+2) = (r+s)*f (n+1) - r*s*f n) : Summable f := by
  have d (n : ℕ) : f (n+1) - r*f n = (f 1-r)*s^n := by
    induction n with
    | zero => simp [h]
    | succ n ih =>
      rw [e,pow_succ,← mul_assoc,← ih]
      ring
  have b (n : ℕ) : f (n+1) = r^(n+1) + (f 1-r)*series r s n := by
    induction n with
    | zero => simp [series]
    | succ n ih =>
      have a := d (n+1)
      rw [ih] at a
      rw [series_step,pow_succ' r (n+1)]
      linear_combination a
  have u := summable_geometric_of_norm_lt_one hr
  have v := summable_geometric_of_norm_lt_one hs
  have t : Summable (series r s) :=
    (hasSum_sum_range_mul_of_summable_norm u.norm v.norm).summable
  exact (summable_nat_add_iff 1).mp ((((summable_nat_add_iff 1).mpr u).add
    (t.mul_left (f 1-r))).congr fun n => (b n).symm)

namespace Tree
variable {p : ℕ} [Fact p.Prime] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {w : W} {u : ℝ} (T : Tree p w u)

theorem summable {z : ℂ} (h : ‖z‖ = 1) (e : z.re = u) : Summable T.coeff := by
  have pr : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hs : 1 < √p := (Real.lt_sqrt (by norm_num)).mpr (by simpa using pr)
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have sr : (√p:ℂ)^2 = p := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  have nz : (√p:ℂ) ≠ 0 := by exact_mod_cast (show √p ≠ 0 by linarith)
  apply absolute (r := z/√p) (s := conj z / √p) _ _ T.origin
  · intro n
    rw [← add_div,div_mul_div_comm,Complex.add_conj,e,Complex.mul_conj,
      ← Complex.sq_norm,h,one_pow,Complex.ofReal_one,← sq (√p:ℂ),sr]
    apply mul_left_cancel₀ hp
    rw [T.recurrence]
    push_cast
    rw [← sr]
    field_simp
  all_goals
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
    simp only [RCLike.norm_conj,h]
    rw [div_lt_iff₀ (by positivity)]
    linarith

theorem total {z : ℂ} (h : ‖z‖ = 1) (e : z.re = u) :
    HasSum (fun n : ℤ => T.coeff n.natAbs) (splitVolume p u:ℂ) := by
  let m := ∑' j, T.coeff j
  have a : HasSum T.coeff m := (T.summable h e).hasSum
  have b := (hasSum_nat_add_iff' 1).mpr a
  have c := (hasSum_nat_add_iff' 2).mpr a
  have t := ((c.mul_left (p:ℂ)).congr_fun (fun n => (T.recurrence n).symm)).unique
    ((b.mul_left ((2*√p*u:ℝ):ℂ)).sub a)
  rw [sum_range_succ,sum_range_one,T.origin,T.step_one] at t
  rw [sum_range_one,T.origin] at b
  have ht : -1 ≤ u ∧ u ≤ 1 := abs_le.mp (e ▸ ((Complex.abs_re_le_norm z).trans_eq h))
  have g : (2*√p*u:ℝ) = (p+1:ℝ)*(rho p*u) := by unfold rho;field_simp
  rw [g,Complex.ofReal_mul ((p:ℝ)+1),Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one] at t
  have hp : (p:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
  have hx : 1-((rho p*u:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (pos_minus (Fact.out : p.Prime).one_lt ht.2).ne'
  have eq : m + (m-1) = (splitVolume p u:ℂ) := by
    rw [splitVolume,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_div,
      Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_sub,
      Complex.ofReal_natCast,Complex.ofReal_one]
    field_simp
    linear_combination 2*t
  rw [← eq]
  exact (a.int_rec b).congr_fun fun n => by cases n <;> rfl

end Tree
end Pollock.Torus.CST
