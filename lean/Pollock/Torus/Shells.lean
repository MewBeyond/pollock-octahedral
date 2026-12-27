module

public import Pollock.Torus.Measure

/-! The quotient measures for the two unramified quadratic algebras.
    In the split case each valuation fiber is a translate of the unit
    subgroup. We integrate on their countable disjoint union. -/
@[expose] public section
noncomputable section
namespace Pollock.Torus.Haar
open MeasureTheory Set

variable {p : ℕ} [Fact p.Prime]

structure Inert (p : ℕ) where
  base : Order p
  extension : Order (p^2)
  standard : base.ball = 1
  dual : extension.ball^2 = 1
  Ω : Type
  [space : MeasurableSpace Ω]
  ν : Measure Ω
  [finite : IsFiniteMeasure ν]
  quotient : ν.real Set.univ = extension.star / base.star

attribute [instance] Inert.space Inert.finite

theorem Inert.volume (R : Inert p) : R.ν.real Set.univ = 1 := by
  have h : 0 ≤ R.extension.ball := measureReal_nonneg
  have e := (sq_eq_one_iff.mp R.dual).resolve_right (by linarith)
  rw [R.quotient,R.base.normalize,R.standard,
    R.extension.normalize_at (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by decide)),e,div_one]

structure Split (p : ℕ) where
  base : Order p
  standard : base.ball = 1
  Ω : Type
  [space : MeasurableSpace Ω]
  ν : Measure Ω
  index : Ω → ℤ
  measurable : ∀ i, MeasurableSet {x | index x = i}
  quotient : ν.real {x | index x = 0} = base.star * base.star / base.star
  translate : ∀ i, ∃ f : Ω → Ω, MeasurePreserving f ν ν ∧
    f ⁻¹' {x | index x = 0} = {x | index x = i}

attribute [instance] Split.space

namespace Split
variable (R : Split p)

def cell (i : ℤ) := {x | R.index x = i}

theorem volume (i : ℤ) : R.ν.real (R.cell i) = 1 := by
  obtain ⟨f,h,e⟩ := R.translate i
  rw [cell,← e,h.measureReal_preimage (R.measurable 0).nullMeasurableSet,
    R.quotient,R.base.normalize,R.standard,one_mul,div_one]

theorem top (i : ℤ) : R.ν (R.cell i) ≠ ⊤ := by
  intro he
  have e := R.volume i
  rw [measureReal_def,he,ENNReal.toReal_top] at e
  exact zero_ne_one e

theorem integral {f : R.Ω → ℂ} {g : ℤ → ℂ} {v : ℂ}
    (e : ∀ x, f x = g (R.index x)) (h : HasSum g v) :
    Integrable f R.ν ∧ (∫ x, f x ∂R.ν) = v := by
  have bmeas (i : ℤ) : MeasurableSet (R.cell i) := R.measurable i
  have a : Pairwise (Function.onFun Disjoint R.cell) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)
  have u : ⋃ i, R.cell i = Set.univ := by ext;simp [cell]
  have c (i : ℤ) : EqOn f (fun _ => g i) (R.cell i) := fun x hx => by
    rw [e,show R.index x=i from hx]
  have d (i : ℤ) : IntegrableOn f (R.cell i) R.ν :=
    (integrableOn_const (C := g i) (R.top i)).congr_fun (c i).symm (R.measurable i)
  have l (i : ℤ) : (∫ x in R.cell i, ‖f x‖ ∂R.ν) = ‖g i‖ := by
    rw [setIntegral_congr_fun (bmeas i)
      (show EqOn (fun x => ‖f x‖) (fun _ => ‖g i‖) (R.cell i) from
        fun x hx => congrArg norm (c i hx)),setIntegral_const,R.volume,one_smul]
  have t := integrableOn_iUnion_of_summable_integral_norm d
    (by simp_rw [l]; exact h.summable.norm)
  have b := hasSum_integral_iUnion bmeas a t
  rw [u,integrableOn_univ] at t
  rw [u,setIntegral_univ] at b
  refine ⟨t,b.unique (h.congr_fun fun i => ?_)⟩
  rw [setIntegral_congr_fun (bmeas i) (c i),setIntegral_const,R.volume,one_smul]

end Split
end Pollock.Torus.Haar
