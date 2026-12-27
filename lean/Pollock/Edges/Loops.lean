module

public import Pollock.Edges.Markers
public import Pollock.Edges.Endpoints
public import Pollock.Even.TraceBridge

/-! The based stabilizers as actual projective rotations. The data
    about the local spaces specify how the group acts, point by point. -/
@[expose] public section
noncomputable section
namespace Pollock.Edges
open Hurwitz Stabilizer

variable {A d : ℕ} {s : Fin (d+1) → ℕ} {μ : Fin (d+1) → ℝ}

section
variable {r : ℕ} (T : Transport A r d s μ)

abbrev Object (u : Directions A r) := T.diagram.forget (T.diagram.obj u)
abbrev Fix (u : Directions A r) := {g : G // g • Object T u = Object T u}
abbrev Loops := Σ u : Directions A r, Fix T u

def conjugate (u : Directions A r) : Fix T u ≃ Fin (s (T.target u)) := by
  have e := (T.diagram.classify (Object T u) (T.target u)).mp rfl
  let k := e.choose
  let w := T.diagram.rep (T.target u)
  have hk : k • w = Object T u := e.choose_spec
  refine Equiv.trans ?_ (T.diagram.stab (T.target u))
  refine { toFun := fun g => ⟨k⁻¹*g.val*k,?_⟩
           invFun := fun g => ⟨k*g.val*k⁻¹,?_⟩
           left_inv := ?_
           right_inv := ?_ }
  · change (k⁻¹*g.val*k) • w = w
    rw [mul_smul,mul_smul,hk,g.property,← hk,inv_smul_smul]
  · rw [mul_smul,← hk,inv_smul_smul,mul_smul]
    exact congrArg (fun x => k • x) g.property
  · intro g
    apply Subtype.ext
    simp [mul_assoc]
  · intro g
    apply Subtype.ext
    simp [mul_assoc]

end

variable (T : Transport A 1 d s μ)

def loopLabels : Loops T ≃ Even.Based.Loops T := Equiv.sigmaCongrRight (conjugate T)

/-- Test the unordered pair of column lattices at the marked primes,
    up to homothety. The test is stated before choosing primitive lifts. -/
def lattices (D : Base) (q : Element) (t : Tuples A) :=
  (∀ v : Place, ¬v.p ∣ A → Columns.related (mat D q v) 1) ∧
    allLines t (fun v => Columns.pair (mat D q v))

theorem lattices_iff (D : Base) (q : Element) (t : Tuples A) (h : primitive q) :
    lattices D q t ↔ test D q t := by
  simp only [lattices,test,allLines,Columns.iff_fixes D h,Columns.at_base (Columns.nonzero D h _)]

/-- Coordinates of a tuple and the local action on column lattices. -/
structure Scene where
  labels : Tuples A ≃ Directions A 1
  action : ∀ t x, rat x ≠ 0 →
    (proj x • Object T (labels t) = Object T (labels t) ↔ lattices T.diagram.space.D x t)

open scoped Classical in
def bit (x : Element) : Fin 2 := if Hurwitz.positive x then 0 else 1

theorem different (x : Element) (h : rat x ≠ 0) : bit (opposite x) ≠ bit x := by
  have hp : 0 < size x := Nat.pos_of_ne_zero (mt (size_zero _).mp h)
  unfold bit
  by_cases ht : Hurwitz.positive x <;> simp [sign x hp,ht]

theorem choose_sign (g : G) (i : Fin 2) : ∃ x, primitive x ∧ proj x = g ∧ bit x = i := by
  obtain ⟨x,px,e⟩ := has_primitive g
  by_cases h : bit x = i
  · exact ⟨x,px,e,h⟩
  have op : primitive (opposite x) := by
    refine ⟨mt (size_zero _).mpr (by rw [size_opposite]; exact mt (size_zero _).mp px.1),?_⟩
    intro p pr w
    apply px.2 _ pr
    simpa [Common,opposite,sub,Hurwitz.scalar] using w
  have := different x px.1
  exact ⟨opposite x,op,(proj_opposite x px.1).trans e,by omega⟩

namespace Scene
variable {T} (c : Scene T)

include c in
theorem local_action (t : Tuples A) (q : Element) (h : primitive q) :
    (proj q • Object T (c.labels t) = Object T (c.labels t) ↔ test T.diagram.space.D q t) :=
  (c.action t q h.1).trans (lattices_iff _ _ _ h)

include c in
def record (ha : A ∣ 3705) (u : Sheet T.diagram.space.D A) : Fin 2 × Loops T := by
  have a := u.1.property
  have p := primitive_of_squarefree (sf ha a.1)
  have h := (criteria _ _ _ ha p).mpr ⟨a,u.2.property⟩
  exact ⟨bit u.1.val,⟨c.labels u.2.val,proj u.1.val,(c.local_action _ _ p).mpr h⟩⟩

theorem injective (ha : A ∣ 3705) : Function.Injective (c.record ha) := by
  rintro ⟨⟨x,hx⟩,u⟩ ⟨⟨y,hy⟩,v⟩ h
  have b : bit x = bit y := congrArg Prod.fst h
  have w : c.labels u.val = c.labels v.val := congrArg (fun z => z.2.1) h
  have e : proj x = proj y := congrArg (fun z => z.2.2.val) h
  rcases same (sf ha hx.1) (sf ha hy.1) e with f|f
  · exact Sigma.subtype_ext (Subtype.ext f) (c.labels.injective w)
  rw [f] at b
  exact (different y (primitive_of_squarefree (sf ha hy.1)).1 b).elim

theorem surjective (ha : A ∣ 3705) : Function.Surjective (c.record ha) := by
  rintro ⟨i,t,g,hg⟩
  obtain ⟨u,rfl⟩ := c.labels.surjective t
  obtain ⟨x,hx,rfl,e⟩ := choose_sign g i
  obtain ⟨a,w⟩ := (criteria _ _ _ ha hx).mp ((c.local_action u x hx).mp hg)
  exact ⟨⟨⟨x,a⟩,u,w⟩,Prod.ext e rfl⟩

include c in
def atlas (ha : A ∣ 3705) : Fin 2 × Even.Based.Loops T ≃ Even.Based.Markers A :=
  ((Equiv.refl (Fin 2)).prodCongr (loopLabels T).symm).trans <|
    (Equiv.ofBijective (c.record ha) ⟨c.injective ha,c.surjective ha⟩).symm.trans <|
      markers _ ha c.labels

include c in
theorem labeling (ha : A ∣ 3705) : Even.Based.Labeling T := ⟨c.atlas ha⟩

end Scene
end Pollock.Edges
