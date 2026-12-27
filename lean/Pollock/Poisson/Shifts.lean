module

public import Pollock.Poisson.Digamma

/-! The archimedean factors in unitary normalization. The parameter z is
    the argument of the ordinary gamma function at the central point. -/
@[expose] public section
noncomputable section
namespace Pollock.Poisson
open Real Finset Side

inductive Arch : Side → Type
  | standard : Arch .central
  | character : Arch .edge
  | adjoint : Arch .edge

namespace Arch

def d : {s : Side} → Arch s → ℕ
  | _, .standard => 2
  | _, .character => 1
  | _, .adjoint => 3

def z : {s : Side} → (A : Arch s) → Fin A.d → ℝ
  | _, .standard, i => if i.val = 0 then 1/2 else 1
  | _, .character, _ => 3/4
  | _, .adjoint, i => if i.val = 2 then 5/4 else 3/4

variable {s : Side} (A : Arch s)

def base := ∑ i, (digam (A.z i) - log π)/2

def b (i : Fin A.d) (j : ℕ) := 2*((j:ℝ)+A.z i)

def moment := ∑ i, (∑' j, tri (A.z i) j)/4

theorem interval (i : Fin A.d) : 1/2 ≤ A.z i ∧ A.z i ≤ 5/4 := by
  cases A <;> norm_num [z] <;> split <;> norm_num

theorem pos (i : Fin A.d) (j : ℕ) : 0 < A.b i j := by
  have e : 0 < A.z i := by linarith [(A.interval i).1]
  unfold b
  positivity

theorem basel : HasSum (fun n : ℕ => 1/((n:ℝ)+1)^2) (π^2/6) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simpa using h

theorem trigamma {x : ℝ} (h : 1/2 ≤ x) : Summable (tri x) := by
  have hx : 0 < x := by linarith
  apply Summable.of_nonneg_of_le _ _ (basel.mul_left 4).summable
  · exact fun _ => by unfold tri; positivity
  intro n
  unfold tri
  have e : ((n:ℝ)+1)^2 ≤ (2*(n+x))^2 := by
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  field_simp
  linarith

theorem moment_series :
    HasSum (fun j => ∑ i, 1/(A.b i j)^2) A.moment := by
  apply hasSum_sum (f := fun i j => 1/(A.b i j)^2)
  intro i _
  exact (((trigamma (A.interval i).1).hasSum).div_const 4).congr_fun fun j => by
    unfold b tri
    rw [mul_pow,div_div,mul_comm (((j:ℝ)+A.z i)^2)]
    norm_num

theorem central_base : standard.base = -Sharp.shift := by
  unfold base
  erw [Fin.sum_univ_two]
  change (digam (1/2) - log π)/2 + (digam 1 - log π)/2 = _
  unfold digam Sharp.shift
  rw [log_mul (by norm_num) pi_ne_zero]
  norm_num [Complex.digamma_one_half,Complex.digamma_one,Complex.log_re]
  ring

theorem central_moment : standard.moment = π^2/6 := by
  unfold moment
  erw [Fin.sum_univ_two]
  change (∑' j, tri (1/2) j)/4 + (∑' j, tri 1 j)/4 = _
  apply HasSum.unique _ basel
  apply HasSum.even_add_odd
  · refine (((trigamma le_rfl).hasSum).div_const 4).congr_fun fun j => ?_
    unfold tri
    push_cast
    rw [div_div,show 2*(j:ℝ)+1 = (j+1/2)*2 by ring,mul_pow]
    norm_num
  · refine (((trigamma (by norm_num : (1:ℝ)/2 ≤ 1)).hasSum).div_const 4).congr_fun fun j => ?_
    unfold tri
    push_cast
    rw [div_div,show 2*(j:ℝ)+1+1 = (j+1)*2 by ring,mul_pow]
    norm_num

theorem centralData (C : Arch .central) : C.base = -Sharp.shift ∧ C.moment = π^2/6 := by
  cases C
  exact ⟨central_base,central_moment⟩

theorem edge_shift (E : Arch .edge) (i : Fin E.d) : 3/4 ≤ E.z i := by
  cases E <;> norm_num [z]
  split <;> norm_num

def edgeData (E : Arch .edge) : EdgeShifts E.base E.moment where
  d := E.d
  z := E.z
  U i := digam (E.z i)+eulerMascheroniConstant
  V i := ∑' j, tri (E.z i) j
  lower := E.edge_shift
  upper i := (E.interval i).2
  psiSum i := psi_expansion (E.interval i).1
  triSum i := (trigamma (E.interval i).1).hasSum
  value := by simp [base]
  moment := rfl

end Arch
end Pollock.Poisson
