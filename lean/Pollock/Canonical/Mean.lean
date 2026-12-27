module

public import Pollock.Canonical.Domain
public import Pollock.Torus.Measure

/-! The normalized Haar period equals the uniform finite average.
    Local constancy at the compact open subgroup enters only as
    measurability of the fibers of the explicit projection. -/
@[expose] public section
noncomputable section
namespace Pollock.Toric
open Orbit MeasureTheory Finset
variable {m N : ℕ} (S : Setup m N) (C : Catalogue m)

structure Law [MeasurableSpace (Domain N)] (μ : Measure (Domain N)) : Prop where
  fiber : ∀ z, MeasurableSet {ω | projection S C ω = z}
  invariant : ∀ t : Axis N, MeasurePreserving (fun ω => t • ω) μ μ

def cell (i : Fin (count S C)) := {ω | projection S C ω = numbering S C i}

theorem disjoint : Pairwise (Function.onFun Disjoint (cell S C)) := by
  intro i j h
  exact Set.disjoint_left.mpr fun _ a b =>
    h ((numbering S C).injective (Eq.trans (Eq.symm a) b))

theorem union : ⋃ i, cell S C i = Set.univ := by
  ext ω
  exact iff_of_true (Set.mem_iUnion.mpr
    ⟨(numbering S C).symm (projection S C ω),((numbering S C).apply_symm_apply _).symm⟩)
    (Set.mem_univ _)

variable {S C} [MeasurableSpace (Domain N)] {μ : Measure (Domain N)}
    [IsProbabilityMeasure μ] (P : Law S C μ)

include P in
theorem weight_eq (i : Fin (count S C)) : μ.real (cell S C i) = weight S C := by
  have e (j : Fin (count S C)) : μ.real (cell S C j) = μ.real (cell S C i) := by
    obtain ⟨t,h⟩ := moves S C (numbering S C j) (numbering S C i)
    have a : (fun ω => t • ω) ⁻¹' cell S C i = cell S C j := by
      ext ω
      change projection S C (t • ω) = numbering S C i ↔ _
      rw [equivariant,← h]
      refine ⟨fun e => ?_,congrArg (fun x => t • x)⟩
      have u := congrArg (fun z => t⁻¹ • z) e
      change projection S C ω = numbering S C j
      simpa only [inv_smul_smul] using u
    rw [← a]
    exact (P.invariant t).measureReal_preimage (P.fiber _).nullMeasurableSet
  have a : μ.real (⋃ i, cell S C i) = 1 := by simp [union]
  rw [measureReal_iUnion_fintype (disjoint S C) (fun i => P.fiber _)] at a
  simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  rw [weight,eq_div_iff (Nat.cast_ne_zero.mpr (count_pos S C).ne'),mul_comm,a]

include P in
theorem haar_mean (f : Site S C → ℝ) :
    (∫ ω, f (projection S C ω) ∂μ) = mean S C f := by
  let F := fun ω => f (projection S C ω)
  have b (i : Fin (count S C)) : MeasurableSet (cell S C i) := P.fiber _
  have c (i : Fin (count S C)) : Set.EqOn F (fun _ => f (numbering S C i)) (cell S C i) :=
    fun _ h => congrArg f h
  have d (i : Fin (count S C)) : IntegrableOn F (cell S C i) μ :=
    (integrableOn_const (C := f (numbering S C i)) (measure_ne_top _ _)).congr_fun
      (c i).symm (b i)
  have t := integrableOn_iUnion_of_summable_integral_norm d (hasSum_fintype _).summable
  have a := hasSum_integral_iUnion b (disjoint S C) t
  rw [union,setIntegral_univ] at a
  refine a.unique ((hasSum_fintype _).congr_fun fun i => ?_)
  rw [setIntegral_congr_fun (b i) (c i),setIntegral_const,weight_eq P,smul_eq_mul]

end Pollock.Toric
