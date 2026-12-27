module

public import Pollock.Even.Packet

/-! The small-scale threshold using even residuals. -/
@[expose] public section
noncomputable section
namespace Pollock.Even

variable {F : LFamily} {r b : ℕ} {q : Shape r} [NeZero b]

theorem spectral_margin (P : Family F b q)
    {K : Sharp.Kernels} (e : Formula K P) (z : SquarefreeGRH F)
    (h : choice b r) (hm : 9*10^21 ≤ 2*b*r) (i : Fin P.d)
    (hp : P.period i ≠ 0) (hh : P.hecke i ≠ 0) :
    2*L (H q.A) + Real.log (P.period i ^ 2) + Real.log (P.hecke i ^ 2) - L (gain q.A)
      ≤ -0.34832 := by
  have hw := e.period z i hp
  have hd := multiplier q.sp hh (P.operator i).bound
  have hi := Sharp.square_inflation q
  have hl := level_floor q
  have hb := mass_ceiling q.A
  have hv := budget q.A
  unfold weighted at hw hi hl hb hv
  linarith only [hw,hd,hi,hl,hb,hv,floor_bound q h hm,Lnonneg q.sp]

theorem normalized_term (P : Family F b q)
    {K : Sharp.Kernels} (e : Formula K P) (z : SquarefreeGRH F)
    (h : choice b r) (hm : 9*10^21 ≤ 2*b*r) (i : Fin P.d) :
    (H q.A:ℝ)^2 * (P.period i * P.hecke i)^2 < gain q.A := by
  have hg : 0 < (gain q.A:ℝ) := by exact_mod_cast gain_pos q.A
  by_cases hp : P.period i = 0
  · simpa [hp] using hg
  by_cases hh : P.hecke i = 0
  · simpa [hh] using hg
  have hs := spectral_margin P e z h hm i hp hh
  have hpos : 0 < (H q.A:ℝ) := by unfold H; positivity
  apply (Real.log_lt_log_iff (by positivity) hg).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    mul_pow,Real.log_mul (by positivity) (by positivity)]
  unfold L at hs
  push_cast
  linarith only [hs]

theorem hit (P : Family F b q) {K : Sharp.Kernels} (e : Formula K P)
    (z : SquarefreeGRH F) (h : choice b r) (hm : 9*10^21 ≤ 2*b*r) : ByForm (2*b*r) := by
  apply witness_form (q := q)
  apply integral
  apply P.samples.hit (Orbit.even_seed (ramified q h)) (P.measure.positive 0)
  have a : q.A ∣ 3705 := ⟨q.g,by rw [mul_comm,q.level]⟩
  exact spectral_size (c := fun i => P.period i * P.hecke i) P.measure a
    (normalized_term P e z h hm)

theorem conditional_form (F : LFamily) (input : Input F) (z : SquarefreeGRH F)
    (m : ℕ) (ha : admissible m) (hm : 9*10^21 ≤ m) : ByForm m := by
  obtain ⟨b,r,h,he⟩ := choose ha
  subst m
  have : NeZero b := ⟨h.pos.ne'⟩
  obtain ⟨q⟩ := hasShape h.odd
  obtain ⟨P⟩ := input h q
  exact hit P (Identities.formula P) z h hm

def cutoff : ℕ := 135*10^32-1

theorem positive (F : LFamily) (input : Input F) (gm : PrimeIdeal) (g : SquarefreeGRH F)
    (n : ℕ) (hn : cutoff < n) : ∃ f : Fin 7 → ℕ, (∀ i, 0 < f i) ∧ n = ∑ i, oct (f i) := by
  unfold cutoff at hn
  exact seven_of_form gm g (conditional_form F input g) n (by omega)

theorem seven (F : LFamily) (input : Input F) (gm : PrimeIdeal) (g : SquarefreeGRH F)
    (n : ℕ) (hn : cutoff < n) : ∃ f : Fin 7 → ℕ, n = ∑ i, oct (f i) := by
  obtain ⟨f,_,h⟩ := positive F input gm g n hn
  exact ⟨f,h⟩

end Pollock.Even
