module

public import Pollock.Sharp.Explicit
public import Pollock.Sharp.Reduction
public import Pollock.Sharp.Imprimitive

/-! A second conditional threshold. The four simultaneous bounds and the
    prime interval theorem have separate, explicit interfaces. -/
@[expose] public section
noncomputable section
namespace Pollock.Sharp

theorem floor_bound {m : ℕ} (q : Shape m) (hm : 3*10^29 ≤ m) :
    61.73 + 2*L q.A ≤ L (Delta q) + 2*L q.s := by
  have h := lowLog (x := (3*10^29)*8) (y := 3705) (k := 6173) (n := 100)
    (by decide) (by decide) (by decide +kernel)
  rw [Lmul (by decide) (by decide)] at h
  have a := Lmono (by decide) hm
  rw [L_identity]
  change (6173:ℝ) ≤ 100*(L (3*10^29)+L 8-L 3705) at h
  linarith

theorem spectral_margin {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q)
    {K : Kernels} (e : ExplicitFormula K P) (z : GRH F) (hm : 3*10^29 ≤ m) (i : Fin P.d)
    (hp : P.period i ≠ 0) (hh : P.hecke i ≠ 0) :
    2*L (H q.A) + Real.log (P.period i ^ 2) + Real.log (P.hecke i ^ 2) ≤ -0.76379 := by
  have hw := e.period z i hp
  have hd := multiplier q.sp hh (P.operator i).bound
  have hi := square_inflation q
  have hl := level_floor q
  have hb := mass_ceiling q.A
  have h₁ : (flag q.A 3 : ℝ) ≤ 1 := by exact_mod_cast flag_le q.A 3
  have h₂ : (flag q.A 5 : ℝ) ≤ 1 := by exact_mod_cast flag_le q.A 5
  have h₃ : (flag q.A 13 : ℝ) ≤ 1 := by exact_mod_cast flag_le q.A 13
  have h₄ : (flag q.A 19 : ℝ) ≤ 1 := by exact_mod_cast flag_le q.A 19
  unfold weighted at hw hi hl hb
  linarith only [hw,hd,hi,hl,hb,h₁,h₂,h₃,h₄,floor_bound q hm,Lnonneg q.sp]

theorem normalized_term {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q)
    {K : Kernels} (e : ExplicitFormula K P) (z : GRH F) (hm : 3*10^29 ≤ m) (i : Fin P.d) :
    (H q.A:ℝ)^2 * (P.period i * P.hecke i)^2 < 1 := by
  by_cases hp : P.period i = 0
  · simp [hp]
  by_cases hh : P.hecke i = 0
  · simp [hh]
  have hs := spectral_margin P e z hm i hp hh
  have hpos : 0 < (H q.A:ℝ) := by unfold H; positivity
  apply (Real.log_lt_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    mul_pow,Real.log_mul (by positivity) (by positivity),Real.log_one]
  unfold L at hs
  push_cast
  linarith

theorem hit {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q)
    {K : Kernels} (e : ExplicitFormula K P) (z : GRH F) (hm : 3*10^29 ≤ m) : ByForm m := by
  apply Lattice.witness_form (q := q)
  apply Orbit.odd
  apply P.samples.hit (Orbit.odd_seed q) (P.measure.positive 0)
  by_cases hd : P.d = 0
  · have : IsEmpty (Fin P.d) := by rw [hd]; infer_instance
    simp
  have : NeZero P.d := ⟨hd⟩
  let c : Fin P.d → ℝ := fun i => P.period i * P.hecke i
  let h : ℝ := H q.A
  have hp : 0 < h := by unfold h H; positivity
  have ht : (∑ i, h^2 * (c i)^2) < ∑ _ : Fin P.d, (1:ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => normalized_term P e z hm i)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul,mul_one] at ht
  have ha : q.A ∣ 3705 := ⟨q.g,by rw [mul_comm,q.level]⟩
  have eh : (P.d : ℝ) ≤ h := by
    unfold h
    exact_mod_cast Nat.le_of_succ_le (P.measure.classes ha)
  have hs : h * (∑ i, (c i)^2) < 1 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [← mul_assoc, ← sq,mul_one]
    exact ht.trans_le eh
  have b := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ P.value c
  have e := b.trans (mul_le_mul_of_nonneg_right (P.measure.bessel ha) (by positivity))
  have e' : (∑ i, P.value i * c i)^2 < 1 := e.trans_lt hs
  change 0 < 1 + ∑ i, P.value i*c i
  nlinarith

theorem conditional_form (F : LFamily) (input : Input F) (z : GRH F)
    (m : ℕ) (ho : m%2 = 1) (hm : 3*10^29 ≤ m) : ByForm m := by
  obtain ⟨q⟩ := hasShape ho
  obtain ⟨P⟩ := input ho q
  exact hit P (Identities.formula P) z hm

def cutoff : ℕ := 10^44-1

theorem positive (F : LFamily) (input : Input F) (gm : GrenieMolteni) (g : GRH F)
    (n : ℕ) (hn : cutoff < n) : ∃ f : Fin 7 → ℕ, (∀ i, 0 < f i) ∧ n = ∑ i, oct (f i) := by
  unfold cutoff at hn
  exact seven_of_form gm g (conditional_form F input g) n (by omega)

theorem seven (F : LFamily) (input : Input F) (gm : GrenieMolteni) (g : GRH F)
    (n : ℕ) (hn : cutoff < n) : ∃ f : Fin 7 → ℕ, n = ∑ i, oct (f i) := by
  obtain ⟨f,_,h⟩ := positive F input gm g n hn
  exact ⟨f,h⟩

end Pollock.Sharp
