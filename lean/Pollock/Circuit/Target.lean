module

public import Pollock.Circuit.Reps
public import Pollock.Moment.Fibers

/-! The class of the specified axes. The signed stabilizer marking
    is derived from the ordinary local action. -/
@[expose] public section
noncomputable section
namespace Pollock.Circuit
open Hurwitz Edges Pollock.Even Moment.Paths

variable {A d P : ℕ} {f : Fin d → ℝ} {M : Volume A d f}

theorem nz (ha : A ∣ 3705) (pp : 0 < P) {q : Element} (h : correctSize A P q) :
    rat q ≠ 0 := by
  obtain ⟨k,hd,e⟩ := h
  have w := Squarefree.squarefree_of_dvd hd (squarefree_level ha)
  exact mt (size_zero _).mpr (by rw [e]; exact mul_ne_zero w.ne_zero (by positivity))

theorem one_iff (q : Element) : correctSize A 1 q ↔ size q ∣ 2*A := by
  simp [correctSize]

theorem unit_outside {q : Element} (h : size q ∣ 2*A) (v : Place) (e : ¬v.p ∣ A) :
    ¬v.p ∣ size q := by
  intro d
  have a := (v.prime.dvd_mul.mp (d.trans h)).resolve_right e
  have b := (Nat.prime_dvd_prime_iff_eq v.prime Nat.prime_two).mp a
  have := v.odd
  omega

theorem bit_inj (ha : A ∣ 3705) (pp : 0 < P) {x y : Element}
    (hx : correctSize A P x) (hy : correctSize A P y)
    (h : proj x = proj y) (e : bit x = bit y) : x = y := by
  rcases signed_unique ha pp hx hy h with t|t
  · exact t
  rw [t] at e
  exact (different _ (nz ha pp hy) e).elim

structure Target (M : Volume A d f) where
  tuple : Tuples A
  atEdge : allLines tuple (aligned M.transport.diagram.space.D)
  origin : M.transport.target (M.edges.labels tuple) = 0

namespace Target
variable (u : Target M)

abbrev obj := Object M.transport (M.edges.labels u.tuple)

abbrev GroupAt := {g : G // g • u.obj = u.obj}

abbrev Source (P : ℕ) := Candidates M.transport.diagram.space.D u.tuple P

def labels : u.GroupAt ≃ Fin (M.stab 0) := by
  have e := conjugate M.transport (M.edges.labels u.tuple)
  rw [u.origin] at e
  exact e

theorem fixed (ha : A ∣ 3705) (x : u.Source 1) : proj x.val • u.obj = u.obj := by
  have d := (one_iff _).mp x.property.2
  have h := primitive_of_squarefree (sf ha d)
  apply (M.edges.action _ _ h.1).mpr
  refine ⟨fun v hv => ?_,x.property.1⟩
  rw [Columns.at_base (Columns.nonzero _ h v),Edges.unit]
  exact unit_outside d _ hv

theorem represents (ha : A ∣ 3705) (g : u.GroupAt) (i : Fin 2) :
    ∃ x : u.Source 1, proj x.val = g.val ∧ bit x.val = i := by
  obtain ⟨x,hx,e,hi⟩ := choose_sign g.val i
  have f : proj x • u.obj = u.obj := by rw [e];exact g.property
  have h := (M.edges.action _ _ hx.1).mp f
  have a := Edges.restrict _ _ _ ha hx ((lattices_iff _ _ _ hx).mp h)
  exact ⟨⟨x,h.2,(one_iff _).mpr a.1⟩,e,hi⟩

def home (ha : A ∣ 3705) : u.Source 1 ≃ Fin 2 × u.GroupAt := by
  let w : u.Source 1 → Fin 2 × u.GroupAt :=
    fun x => (bit x.val,⟨proj x.val,u.fixed ha x⟩)
  apply Equiv.ofBijective w
  constructor
  · intro x y h
    exact Subtype.ext (bit_inj ha (by decide : 0 < 1) x.property.2 y.property.2
      (congrArg (fun z => z.2.val) h) (congrArg Prod.fst h))
  · rintro ⟨i,g⟩
    obtain ⟨x,e,f⟩ := u.represents ha g i
    exact ⟨x,Prod.ext f (Subtype.ext e)⟩

include u in
def marking (ha : A ∣ 3705) : Marking M :=
  (enumerate ha (Nat.coprime_one_left _) (by decide : 0 < 1) u.atEdge).symm.trans <|
    (u.home ha).trans ((Equiv.refl _).prodCongr u.labels)

end Target
end Pollock.Circuit
