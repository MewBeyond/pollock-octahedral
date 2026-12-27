module

public import Pollock.Moment.Mass

/-! The smaller levels use the stabilizer and the old square-part
    estimate. They need no return-path counts. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment
open Finset Sharp Pollock.Even

variable {F : LFamily} {r b : ℕ} {q : Shape r} [NeZero b]

omit [NeZero b] in
theorem floor_log (q : Shape r) (h : choice b r) (hm : 10^20 ≤ 2*b*r) :
    38.52 + 2*L q.A ≤ L (disc b q) + 2*L q.s := by
  have l := lowLog (x := (10^20)*2) (y := 3705) (k := 3852) (n := 100)
    (by decide) (by decide) (by decide +kernel)
  rw [Lmul (by decide) (by decide)] at l
  have ap := q.ap
  have tp := q.tp
  have sp := q.sp
  have bp := h.pos
  have rp : 0 < r := by have := h.odd; omega
  have a := Lmono (by decide) hm
  have he := L_identity q
  unfold Delta at he
  unfold disc
  rw [Lmul (by positivity) tp,Lmul (by positivity) ap,
    show 4*b = 2*(2*b) by ring, Lmul (by decide) (by positivity),Lmul (by decide) bp]
  rw [Lmul (by positivity) tp,Lmul (by decide) ap,show 8 = 2^3 by decide,Lpow] at he
  rw [Lmul (by positivity) rp,Lmul (by decide) bp] at a
  push_cast at he l
  change 3852 ≤ 100*(L (10^20)+L 2-L 3705) at l
  linarith only [l,a,he]

theorem low_budget {A : ℕ} (ha : A ∣ 3705) (hne : A ≠ 3705) :
    -3.09128 + weighted A 0.30648 1.3942 3.11732 2.46968 < L (factor A) := by
  have a := lowLog (x := 2) (y := 1) (k := 69) (n := 100)
    (by decide) (by decide) (by decide +kernel)
  have b := lowLog (x := 6) (y := 1) (k := 179) (n := 100)
    (by decide) (by decide) (by decide +kernel)
  have c := lowLog (x := 40) (y := 1) (k := 368) (n := 100)
    (by decide) (by decide) (by decide +kernel)
  have d := lowLog (x := 55) (y := 1) (k := 400) (n := 100)
    (by decide) (by decide) (by decide +kernel)
  norm_num at a b c d
  rw [← listed] at ha
  fin_cases ha <;> first | contradiction | (norm_num [weighted,flag,factor]; linarith only [a,b,c,d])

variable (P : Family F b q)
theorem light {K : Kernels} (e : Formula K P) (z : SquarefreeGRH F)
    (h : choice b r) (hm : 10^20 ≤ 2*b*r) (hne : q.A ≠ 3705) (i : Fin P.d) :
    (H q.A:ℝ)^2 * (P.period i * P.hecke i)^2 < factor q.A := by
  have hg : 0 < (factor q.A:ℝ) := by unfold factor; split_ifs <;> positivity
  by_cases hp : P.period i = 0
  · simpa [hp] using hg
  by_cases hh : P.hecke i = 0
  · simpa [hh] using hg
  have ha : q.A ∣ 3705 := ⟨q.g, by rw [mul_comm,q.level]⟩
  have hw := e.period z i hp
  have hd := multiplier q.sp hh (P.operator i).bound
  have hi := Sharp.square_inflation q
  have hl := level_floor q
  have hb := mass_ceiling q.A
  have hv := low_budget ha hne
  have hpos : 0 < (H q.A:ℝ) := by unfold H; positivity
  apply (Real.log_lt_log_iff (by positivity) hg).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    mul_pow,Real.log_mul (by positivity) (by positivity)]
  unfold weighted at hw hi hl hb hv
  push_cast
  change 2*L (H q.A) + _ < L (factor q.A)
  linarith only [hw,hd,hi,hl,hb,hv,floor_log q h hm,Lnonneg q.sp]

theorem outside (ht : AtTarget P.measure) {K : Kernels} (e : Formula K P) (z : SquarefreeGRH F)
    (h : choice b r) (hm : 10^20 ≤ 2*b*r) (hne : q.A ≠ 3705) :
    0 < 1 + ∑ i, P.value i * (P.period i * P.hecke i) := by
  by_cases hd : P.d = 0
  · have : IsEmpty (Fin P.d) := by rw [hd]; infer_instance
    simp
  have : NeZero P.d := ⟨hd⟩
  let c := fun i => P.period i * P.hecke i
  have ht' : (∑ i, (H q.A:ℝ)^2 * (c i)^2) < ∑ _ : Fin P.d, (factor q.A:ℝ) :=
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ => light P e z h hm hne i)
  rw [← Finset.mul_sum, sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (P.d:ℝ)] at ht'
  have ha : q.A ∣ 3705 := ⟨q.g, by rw [mul_comm,q.level]⟩
  have g := joint P.measure ht ha hne
  have hp : 0 < (H q.A:ℝ) := by unfold H; positivity
  have w := sum_mul_sq_le_sq_mul_sq univ P.value c
  have hn : 0 ≤ ∑ i, P.value i^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have u : (∑ i, P.value i * c i)^2 < 1 := by
    rcases hn.eq_or_lt with hz|hv
    · rw [← hz,zero_mul] at w
      linarith only [w]
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (H q.A:ℝ))
    linarith only [mul_lt_mul_of_pos_left ht' hv, g,
      mul_le_mul_of_nonneg_left w (sq_nonneg (H q.A:ℝ))]
  change 0 < 1 + ∑ i, P.value i*c i
  nlinarith

end Pollock.Moment
