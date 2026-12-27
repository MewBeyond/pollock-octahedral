module

public import Pollock.Hurwitz.Content

/-! Consequences for any realization of the space of odd local vertices
    with its usual test by integral column lattices. -/
@[expose] public section
noncomputable section
namespace Pollock.Hurwitz
open Quaternion
open scoped Quaternion

theorem no_square (a : ℚ) : a^2 ≠ 2 := by
  intro h
  have e : IsSquare ((2:ℕ):ℚ) := ⟨a,by rw [← sq,h];norm_num⟩
  obtain ⟨n,hn⟩ := Rat.isSquare_natCast_iff.mp e
  by_cases h₁ : n ≤ 1
  · nlinarith
  · nlinarith [show 2 ≤ n by omega]

theorem ratio {a : ℚ} {m n : ℕ} (hm : m = 1 ∨ m = 2) (hn : n = 1 ∨ n = 2)
    (h : (m:ℚ) = a^2*n) : a = 1 ∨ a = -1 := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rcases hm with rfl|rfl <;> rcases hn with rfl|rfl <;> norm_num at h ⊢
  · exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← h,one_pow])
  · exact (no_square (2*a) (by linarith)).elim
  · exact (no_square a (by linarith)).elim
  · exact h

theorem unique_min {x y : H} (hx : size x = 1 ∨ size x = 2)
    (hy : size y = 1 ∨ size y = 2) (hp : positive x) (hr : positive y)
    (h : proj x = proj y) : x = y := by
  obtain ⟨a,_,ha⟩ := (proj_eq (mt (size_zero x).mpr (by omega))
    (mt (size_zero y).mpr (by omega))).mp h
  have eq : (size x:ℚ) = a^2*size y := by rw [rat_size,rat_size,ha,normSq_smul]
  rcases ratio hx hy eq with rfl|e
  · rw [one_smul] at ha;exact rat_injective ha
  rw [e,neg_one_smul] at ha
  have t : x = opposite y := rat_injective (by
    rw [opposite,rat_sub,rat_scalar,Int.cast_zero,zero_sub,ha])
  exact ((sign y (by omega)).mp (t ▸ hp) hr).elim

theorem unit_at (D : Base) (x : H) (hx : size x = 1 ∨ size x = 2) : At D x origin := by
  intro v
  refine ⟨1,image (D v) x,?_,by simp [origin]⟩
  rw [image_det]
  rcases hx with h|h
  · simp [h]
  apply Lattice.unit_of_residue
  rw [h,Nat.cast_ofNat,map_ofNat]
  exact Lattice.odd_unit v.odd

/-- An integral chart for every tuple of vertices. Matrices act on columns.
    The base is the tuple of the standard lattices. -/
structure Model (V : Type) [MulAction G V] where
  base : V
  D : Base
  chart : V → Chart
  initial : chart base = origin
  test : ∀ (v : V) (x : H), rat x ≠ 0 → (proj x • base = v ↔ At D x (chart v))

namespace Model
variable {V : Type} [MulAction G V] (a : Model V)

theorem transitive (v : V) : ∃ g : G, g • a.base = v := by
  obtain ⟨x,h,e⟩ := (a.chart v).class_one a.D
  have hx : rat x ≠ 0 := mt (size_zero x).mpr (e.trans_ne (a.chart v).pos.ne')
  exact ⟨_,(a.test v x hx).mpr h⟩

abbrev home := origin.system a.D

theorem at_home (x : H) : a.home.ideal x := by
  refine ⟨1,?_⟩
  have : Subsingleton (ZMod (a.home.k^2)) := by
    change Subsingleton (ZMod 1)
    infer_instance
  exact Subsingleton.elim _ _

theorem norms (q : a.home.Rotation) : size q.val.val = 1 ∨ size q.val.val = 2 := by
  have h := q.val.property.2
  exact h

abbrev Fix := {g : G // g • a.base = a.base}

def turn (q : a.home.Rotation) : a.Fix := by
  have h := a.norms q
  have hx : rat q.val.val ≠ 0 := mt (size_zero _).mpr (by omega)
  refine ⟨proj q.val.val,(a.test a.base _ hx).mpr ?_⟩
  rw [a.initial]
  exact unit_at a.D _ h

theorem faithful : Function.Injective a.turn := by
  intro x y h
  exact Subtype.ext (Subtype.ext (unique_min (a.norms x) (a.norms y) x.property y.property
    (congrArg Subtype.val h)))

theorem all_rotations : Function.Surjective a.turn := by
  rintro ⟨g,hg⟩
  have h (x : H) (hx : rat x ≠ 0) (he : proj x = g) : At a.D x origin := by
    rw [← a.initial]
    exact (a.test _ _ hx).mp (by rw [he];exact hg)
  obtain ⟨x,e,p,q⟩ := normalized h
  exact ⟨⟨⟨x,a.at_home x,p⟩,q⟩,Subtype.ext e⟩

def rotations : a.Fix ≃ Fin 24 :=
  (Equiv.ofBijective a.turn ⟨a.faithful,a.all_rotations⟩).symm.trans a.home.label

/-- Isometries bringing a specified vertex tuple to the base. -/
def movers (v : V) : {g : G // g • v = a.base} ≃ Fin 24 := by
  let k := (a.transitive v).choose
  have h : k • a.base = v := (a.transitive v).choose_spec
  refine Equiv.trans ?_ a.rotations
  refine { toFun := fun g => ⟨g.val*k,by rw [mul_smul,h,g.property]⟩
           invFun := fun g => ⟨g.val*k⁻¹,by rw [mul_smul,← h,inv_smul_smul,g.property]⟩
           left_inv := fun g => Subtype.ext (mul_inv_cancel_right _ _)
           right_inv := fun g => Subtype.ext (inv_mul_cancel_right _ _) }

end Model
end Pollock.Hurwitz
