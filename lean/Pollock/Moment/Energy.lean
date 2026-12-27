module

public import Pollock.Moment.Analytic

/-! Average the squared contributions before taking the square root.
    With a charged square factor use a return count. Otherwise retain
    the Euler product discount across the prime band. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Sharp Pollock.Even

variable {F : LFamily} {r b : ℕ} {q : Shape r} [NeZero b] {K : Kernels}
variable (P : Family F b q)

def term (i : Fin P.d) := P.value i * (P.period i * P.hecke i)
def passes : Prop := (69*23)*(∑ i, term P i ^ 2) < 69

theorem reduce (e : Formula K P) (g : SquarefreeGRH F) (ha : q.A = 3705)
    (h : choice b r) (hm : 10^20 ≤ 2*b*r) (R : Fin P.d → ℝ)
    (hp : ∀ i, 0 ≤ R i) (hh : ∀ i, P.hecke i^2 ≤ ratioSq q.s * R i)
    (i : Fin P.d) :
    (69*23)*term P i^2 ≤
      Real.exp (0.29+charge q.s)*(P.value i^2*(Real.exp (-pen P i)*R i)) := by
  have a := mul_le_mul_of_nonneg_left (hh i)
    (show 0 ≤ (69*23)*P.value i^2*P.period i^2 by positivity)
  have u := mul_le_mul_of_nonneg_right (exponential P e g ha h hm i)
    (mul_nonneg (sq_nonneg (P.value i)) (hp i))
  unfold term
  linarith only [a,u]

theorem band_pass (e : Formula K P) (g : SquarefreeGRH F) (ha : q.A = 3705)
    (h : choice b r) (hm : 10^20 ≤ 2*b*r) (data : Geometry P) (hc : charge q.s = 0) :
    passes P := by
  have a := sum_le_sum (s := univ) (fun i _ =>
    reduce P e g ha h hm (fun _ => 1) (fun _ => zero_le_one)
      (fun k => by simpa only [mul_one] using (P.operator k).bound) i)
  simp only [hc,add_zero,mul_one,← Finset.mul_sum] at a
  exact a.trans_lt ((mul_le_mul_of_nonneg_left (avg P data e ha) (Real.exp_pos _).le).trans_lt exp_cost)

theorem prime_pass (e : Formula K P) (g : SquarefreeGRH F) (ha : q.A = 3705)
    (h : choice b r) (hm : 10^20 ≤ 2*b*r)
    (p : ℕ) (hp : p.Prime) (hn : 2 < p)
    (hj : q.s.factorization p = 1 ∨ q.s.factorization p = 2 ∨ q.s.factorization p = 3)
    (hu : Real.exp (0.29+charge q.s) *
      (∑ i, P.value i^2 * shrink (q.s.factorization p) (firstRoot P i p)) < 69) :
    passes P := by
  let R (i : Fin P.d) := shrink (q.s.factorization p) (firstRoot P i p)
  have hmem : p ∈ q.s.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_of_factorization_pos (by omega),q.sp.ne'⟩
  have hR (i : Fin P.d) : 0 ≤ R i := shrink_nonneg _ _
  have v (i : Fin P.d) : P.hecke i^2 ≤ ratioSq q.s * R i :=
    selected (P.operator i) hmem (P.matchRoot i p hmem)
      ((e.roots i).roots.bound p hn hp 1 (by decide)) hj
  have u (i : Fin P.d) : (69*23)*term P i^2 ≤ Real.exp (0.29+charge q.s)*(P.value i^2*R i) := by
    refine (reduce P e g ha h hm R hR v i).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact mul_le_of_le_one_left (hR i) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pen_pos P i)))
  have u' := sum_le_sum (s := univ) (fun i _ => u i)
  rw [← Finset.mul_sum,← Finset.mul_sum] at u'
  exact u'.trans_lt hu

theorem minor_pass (e : Formula K P) (g : SquarefreeGRH F) (ha : q.A = 3705)
    (h : choice b r) (hm : 10^20 ≤ 2*b*r) (data : Geometry P)
    (p : ℕ) (hp : p = 11 ∨ p = 17) (hj : q.s.factorization p = 1) :
    passes P := by
  have hn : p.Prime := by rcases hp with rfl|rfl <;> decide
  apply prime_pass P e g ha h hm p hn (by omega) (Or.inl hj)
  obtain ⟨R⟩ := data.paths ha p (Or.inr hp)
  rw [hj]
  have hb := minor data.target ha R hp
  have hc : 0.29 + charge q.s ≤ 0.89 := by linarith only [coarse q.s]
  have ht := mul_le_mul (Real.exp_le_exp.mpr hc) hb
    (sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (shrink_nonneg _ _))) (Real.exp_pos _).le
  linarith only [ht,exp_minor]

theorem energy (e : Formula K P) (g : SquarefreeGRH F) (ha : q.A = 3705)
    (h : choice b r) (hm : 10^20 ≤ 2*b*r) (data : Geometry P) : passes P := by
  by_cases j : q.s.factorization 11 = 1
  · exact minor_pass P e g ha h hm data 11 (Or.inl rfl) j
  by_cases k : q.s.factorization 17 = 1
  · exact minor_pass P e g ha h hm data 17 (Or.inr rfl) k
  by_cases l : active q.s
  · apply prime_pass P e g ha h hm 7 (by decide) (by decide) l
    obtain ⟨R⟩ := data.paths ha 7 (Or.inl rfl)
    have hb := major data.target ha R (q.s.factorization 7)
    have hc : 0.29 + charge q.s ≤ 0.60 := by norm_num [charge,j,k,l]
    have ht := mul_le_mul (Real.exp_le_exp.mpr hc) hb
      (sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (shrink_nonneg _ _))) (Real.exp_pos _).le
    linarith only [ht,exp_seven]
  · exact band_pass P e g ha h hm data (by simp [charge,j,k,l])

theorem positive_expansion (e : Formula K P) (g : SquarefreeGRH F)
    (h : choice b r) (hm : 10^20 ≤ 2*b*r) (data : Geometry P) :
    0 < 1 + ∑ i, P.value i * (P.period i * P.hecke i) := by
  by_cases ha : q.A = 3705
  · have u := energy P e g ha h hm data
    unfold passes at u
    have v := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin P.d => (1:ℝ)) (term P)
    simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,full_dimension ha P.measure] at v
    push_cast at v
    change 0 < 1 + ∑ i, term P i
    nlinarith only [u,v,sq_nonneg ((∑ i, term P i)+1)]
  · exact outside P data.target e g h hm ha

theorem conditional_form (F : LFamily) (input : Input F) (g : SquarefreeGRH F)
    (m : ℕ) (ha : admissible m) (hm : 10^20 ≤ m) : ByForm m := by
  obtain ⟨b,r,h,he⟩ := Even.choose ha
  subst m
  have : NeZero b := ⟨h.pos.ne'⟩
  obtain ⟨q⟩ := hasShape h.odd
  obtain ⟨Q⟩ := input h q
  have data := geometry Q
  apply witness_form (q := q)
  apply integral
  apply Q.samples.hit (Orbit.even_seed (ramified q h)) (Q.measure.positive 0)
  exact positive_expansion Q (Even.Identities.formula Q) g h hm data

end Pollock.Moment
