module

public import Pollock.Torus.Finite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The quotient volume at a ramified place, including the wild cases
    at two. The input on the additive side is the self-dual measure
    relation for the ring of integers and its trace dual. -/
@[expose] public section
noncomputable section
namespace Pollock.Torus.Haar
open MeasureTheory Set Finset

variable {p D : ℕ}

/-- Residue classes indexed by a set of size p. The label need not
    preserve addition or multiplication. An inert quadratic extension
    uses this definition with cardinality p squared. -/
structure Order (p : ℕ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [finite : IsFiniteMeasure μ]
  residue : Ω → ZMod p
  measurable : ∀ i, MeasurableSet {x | residue x = i}
  translates : ∀ i, ∃ f : Ω → Ω, MeasurePreserving f μ μ ∧
    f ⁻¹' {x | residue x = 0} = {x | residue x = i}

attribute [instance] Order.space Order.finite

namespace Order
variable (R : Order p)

def ball := R.μ.real Set.univ
def units := R.μ.real {x | R.residue x = 0}ᶜ
def star := R.units / (1 - 1/(p:ℝ))

theorem same (i : ZMod p) :
    R.μ.real {x | R.residue x = i} = R.μ.real {x | R.residue x = 0} := by
  obtain ⟨f,h,e⟩ := R.translates i
  rw [← e]
  exact h.measureReal_preimage (R.measurable 0).nullMeasurableSet

theorem partition [NeZero p] : R.ball = p * R.μ.real {x | R.residue x = 0} := by
  let F (i : ZMod p) := {x | R.residue x = i}
  have h : Pairwise (Function.onFun Disjoint F) := by
    intro i j ne
    exact Set.disjoint_left.mpr (fun _ hi hj => ne (Eq.trans (Eq.symm hi) hj))
  have union : ⋃ i, F i = Set.univ := by ext; simp [F]
  rw [ball,← union,measureReal_iUnion_fintype h R.measurable]
  simp [F,R.same,ZMod.card]

theorem normalize_at (h : 1 < p) : R.star = R.ball := by
  have : NeZero p := ⟨by omega⟩
  have hp : (1:ℝ) < p := by exact_mod_cast h
  have e : 0 < 1 - 1/(p:ℝ) := by rw [sub_pos,div_lt_iff₀ (by positivity)]; linarith
  rw [star,units,measureReal_compl (R.measurable 0),← ball,R.partition,
    div_eq_iff e.ne']
  field_simp

variable [pr : Fact p.Prime]
include pr

theorem normalize : R.star = R.ball :=
  R.normalize_at (Fact.out : p.Prime).one_lt

theorem selfdual (e : R.ball^2 * ((p:ℝ)^D.factorization p) = 1) :
    R.ball = part D p := by
  have h : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have t : 0 ≤ R.ball := measureReal_nonneg
  rw [part,← one_div,eq_div_iff (by positivity)]
  have a := Real.sq_sqrt (show 0 ≤ (p:ℝ)^D.factorization p by positivity)
  have b : (R.ball * Real.sqrt ((p:ℝ)^D.factorization p))^2 = 1 := by
    rw [mul_pow,a,e]
  have hn := mul_nonneg t (Real.sqrt_nonneg ((p:ℝ)^D.factorization p))
  exact (sq_eq_one_iff.mp b).resolve_right (by linarith)

end Order

variable [Fact p.Prime]

structure Ramified (p D : ℕ) [Fact p.Prime] where
  base : Order p
  extension : Order p
  standard : base.ball = 1
  dual : extension.ball^2 * ((p:ℝ)^D.factorization p) = 1
  Ω : Type
  [space : MeasurableSpace Ω]
  ν : Measure Ω
  [finite : IsFiniteMeasure ν]
  kernel : Set Ω
  measurable : MeasurableSet kernel
  quotient : ν.real kernel = extension.star / base.star
  uniformizer : Ω → Ω
  preserves : MeasurePreserving uniformizer ν ν
  shift : uniformizer ⁻¹' kernel = kernelᶜ

attribute [instance] Ramified.space Ramified.finite

theorem Ramified.volume (R : Ramified p D) :
    R.ν.real Set.univ = 2 * part D p := by
  rw [← measureReal_add_measureReal_compl R.measurable,← R.shift,
    R.preserves.measureReal_preimage R.measurable.nullMeasurableSet,
    R.quotient,Order.normalize,Order.normalize,R.standard,div_one,R.extension.selfdual R.dual,two_mul]

end Pollock.Torus.Haar
