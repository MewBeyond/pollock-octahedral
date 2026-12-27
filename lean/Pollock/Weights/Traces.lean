module

public import Pollock.Weights.Movement
public import Pollock.Edges.Loops

/-! The three noncentral trace possibilities and their local
    exclusions at two, five and nineteen. -/
@[expose] public section
noncomputable section
namespace Pollock.Weights
open Hurwitz Edges Pollock.Dyadic Pollock.Lattice
open scoped Quaternion

variable {A : ℕ} {q : Element} {D : Base} {t : Tuples A}

theorem projective_one (h : Edges.trivial q) : proj q = 1 := by
  have hx := (primitive_of_squarefree (show Squarefree (size q) by rw [h.1];exact squarefree_one)).1
  obtain ⟨a,b,c⟩ := vector_zero _ (zero_of_trivial h)
  simp [vec] at a b c
  have hb : q.b = 0 := by omega
  have hc : q.c = 0 := by omega
  have e : rat q = (q.a:ℚ) • (1:ℍ[ℚ]) := by
    apply Quaternion.ext <;> simp [rat,eval,hb,hc,c]
  have ne : (q.a:ℚ) ≠ 0 := by intro hz;rw [e,hz,zero_smul] at hx;exact hx rfl
  rw [proj,dite_eq_right hx,← map_one homothety.mk']
  exact (homothety.eq (a := Units.mk0 _ hx) (b := 1)).mpr ⟨_,ne,e⟩

theorem avoids_five (ha : A ∣ 3705) (h : admissible A q) (hd : directions D q t)
    (n : proj q ≠ 1) (hp : 5 ∣ A) : 2 ∣ (tr q).natAbs := by
  have w := fixedLabels D ha h (mt projective_one n) ⟨t,hd⟩
  have j : (Even.Based.roots (size q) (tr q).natAbs 5).Nonempty :=
    ⟨_,(w.2.1 ⟨0,by simp [flag,hp]⟩).property⟩
  by_cases ht : tr q = 0
  · simp [ht]
  rcases trace_cases ha h ht with ⟨k,t'|t'⟩|⟨k,t'⟩|⟨k,t'⟩
  · have e : Even.Based.roots 1 1 5 = ∅ := by decide +kernel
    revert j
    rw [k,t',e]
    simp
  · rw [t']
  · rw [t']
  · have e : Even.Based.roots 3 3 5 = ∅ := by decide +kernel
    revert j
    rw [k,t',e]
    simp

theorem avoids_nineteen (ha : A ∣ 3705) (h : admissible A q) (hd : directions D q t)
    (n : proj q ≠ 1) (hp : 19 ∣ A) (hk : size q = 2) (he : (tr q).natAbs = 2) : False := by
  have w := fixedLabels D ha h (mt projective_one n) ⟨t,hd⟩
  have j : (Even.Based.roots (size q) (tr q).natAbs 19).Nonempty :=
    ⟨_,(w.2.2.2 ⟨0,by simp [flag,hp]⟩).property⟩
  have e : Even.Based.roots 2 2 19 = ∅ := by decide +kernel
  revert j
  rw [hk,he,e]
  simp

end Pollock.Weights
