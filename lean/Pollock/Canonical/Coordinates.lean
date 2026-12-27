module

public import Pollock.Canonical.Denominators

/-! Choose a single chart of exact determinant for a tuple of vertices. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit.Split Hurwitz Edges Matrix

def reflects (D : Base) (x : Ad) (v : Place) (Y : M ℤ_[v.p]) :=
  Columns.red v Y ≠ 0 ∧ ∃ k : Y.det ≠ 0, ((D v).send Y k)⁻¹ * evalAt v.p x ∈ integralGroup v.p

theorem local_choice (D : Base) (x : Ad) (v : Place) (k : ℤ_[v.p])
    {Y : M ℤ_[v.p]} (a : Y.det ≠ 0) (b : Columns.red v Y ≠ 0)
    (c : (D v).send _ a = evalAt v.p x)
    (h : (∃ u : ℤ_[v.p], IsUnit u ∧ k = u*(v.p:ℤ_[v.p])^Y.det.valuation) ∨
      (IsUnit k ∧ evalAt v.p x ∈ integralGroup v.p)) :
    ∃ Z : M ℤ_[v.p], Z.det = k ∧ reflects D x v Z := by
  rcases h with ⟨u,hu,he⟩|⟨d,e⟩
  · obtain ⟨B,hB,f⟩ := adjust (v := v) a hu he
    have n : (Y*B).det ≠ 0 := by rw [det_mul];exact mul_ne_zero a hB.ne_zero
    refine ⟨_,f,regular_right b hB,n,?_⟩
    rw [Data.times _ a hB.ne_zero,c,_root_.mul_inv_rev,_root_.mul_assoc,inv_mul_cancel,mul_one]
    exact (integralGroup _).inv_mem (sent_unit _ hB)
  let Z : M ℤ_[v.p] := !![k,0;0,1]
  have r : Z.det = k := by simp [Z,det_fin_two]
  have hz : IsUnit Z.det := r.symm ▸ d
  exact ⟨Z,r,unit_red hz,hz.ne_zero,(integralGroup _).mul_mem
    ((integralGroup _).inv_mem (sent_unit _ hz)) e⟩

theorem choose_chart (D : Base) (x : Ad) :
    ∃ c : Hurwitz.Chart, ∀ v, reflects D x v (c.A v) := by
  classical
  obtain ⟨S,h⟩ := exceptions x
  choose Y a b e using fun w => local_matrix x w (D w)
  let d (v : Place) := (Y v).det.valuation
  have loc (w : Place) :
      ∃ Z : M ℤ_[w.p], Z.det = (common S d:ℤ_[w.p]) ∧ reflects D x w Z := by
    refine local_choice D x w _ (a w) (b w) (e w) ?_
    by_cases j : w ∈ S
    · exact Or.inl (at_prime S d j)
    exact Or.inr ⟨unit_else S d j,h w j⟩
  choose Z hn ht using loc
  exact ⟨⟨_,common_pos S d,common_odd S d,Z,hn⟩,ht⟩

theorem identity_chart (D : Base) (v : Place) : reflects D 1 v (origin.A v) := by
  refine ⟨red_one,by simp [origin],?_⟩
  simp only [origin,Data.neutral,map_one,inv_one,mul_one]
  exact (integralGroup _).one_mem

end Pollock.Canonical
