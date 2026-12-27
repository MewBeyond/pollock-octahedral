module

public import Pollock.Canonical.Adeles
public import Pollock.Weights.Images

/-! Integral representatives for the diagonal rational action, including
    the half-integral coset of the Hurwitz order. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Orbit.Alignment Pollock.Lattice Spin Quaternion Hurwitz Edges
open scoped Quaternion

variable {p : ℕ} [Fact p.Prime]

def tuple (g : Representative) (p : ℕ) [Fact p.Prime] : Turn p :=
  ⟨g.a,over g.w,by rw [← int_norm];exact Int.cast_ne_zero.mpr g.nonzero⟩

theorem tuple_eq (g : Representative) (p : ℕ) [Fact p.Prime] :
    g.motion.run p = (tuple g p).act := by
  apply Equiv.ext
  intro x
  apply Function.LeftInverse.injective (point_arr (R := ℚ_[p]))
  rw [Representative.formula,Turn.formula]
  simp [tuple,Representative.quat,Turn.lifted,fromLocal,raise_over]

def diagonal (g : Representative) : Ad := by
  refine ⟨g.motion,fun p _ => ⟨_,tuple_eq g p⟩,(nrd g.a g.w).natAbs,fun p _ h =>
    ⟨_,tuple_eq g p,?_⟩⟩
  simp only [tuple,← int_norm]
  apply unit_of_residue
  rw [map_intCast,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro e
  have d := Int.natAbs_dvd_natAbs.mpr e
  rw [Int.natAbs_natCast] at d
  exact h.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr g.nonzero) d)

def gridPoint (g : Representative) := grid g.a g.w.x g.w.y g.w.z

theorem grid_eq (g : Representative) :
    rat (gridPoint g) = pack (g.a:ℚ) (over g.w) := rat_grid _ _ _ _

theorem live_grid (g : Representative) : rat (gridPoint g) ≠ 0 := by
  have h : normSq (rat (gridPoint g)) ≠ 0 := by
    rw [grid_eq,pack_norm,← int_norm]
    exact Int.cast_ne_zero.mpr g.nonzero
  exact fun e => h (by rw [e,map_zero])

theorem grid_product (g h : Representative) :
    gridPoint (g.compose h) = prod (gridPoint g) (gridPoint h) := by
  apply rat_injective
  rw [rat_prod,grid_eq,grid_eq,grid_eq]
  apply Quaternion.ext <;>
    simp [Representative.compose,pack,Representative.rPart,Representative.iPart,dot,over] <;> ring

def lift (x : Hurwitz.H) (h : rat x ≠ 0) : Representative :=
  ⟨tr x,⟨(vec x).1,(vec x).2.1,(vec x).2.2⟩,by
    change tr x ^2 + sq3 (vec x) ≠ 0
    rw [← Edges.norm]
    exact mul_ne_zero (by norm_num) (Int.natCast_ne_zero.mpr (mt (size_zero _).mp h))⟩

theorem lift_grid (x : Hurwitz.H) (h : rat x ≠ 0) :
    rat (gridPoint (lift x h)) = (2:ℚ) • rat x := by
  rw [grid_eq]
  apply Quaternion.ext <;> simp [pack,lift,tr,vec,over,rat,eval] <;> ring

theorem lift_proj (x : Hurwitz.H) (h : rat x ≠ 0) : proj (gridPoint (lift x h)) = proj x :=
  (proj_eq (live_grid _) h).mpr ⟨2,by norm_num,lift_grid _ _⟩

theorem reaches (g : G) : ∃ r : Representative, proj (gridPoint r) = g := by
  obtain ⟨x,h,rfl⟩ := integral g
  exact ⟨_,lift_proj x h⟩

end Pollock.Canonical
