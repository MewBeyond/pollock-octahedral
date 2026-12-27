module

public import Pollock.Canonical.Rational
public import Pollock.Edges.Local

/-! The rational projective rotations embedded diagonally. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Orbit.Alignment Pollock.Lattice Spin Quaternion Hurwitz Edges
open scoped Quaternion

def cast (p : ℕ) [Fact p.Prime] (q : ℍ[ℚ]) : ℍ[ℚ_[p]] :=
  ⟨q.re,q.imI,q.imJ,q.imK⟩

theorem cast_grid (p : ℕ) [Fact p.Prime] (g : Representative) :
    cast p (rat (gridPoint g)) = g.quat p := by
  rw [grid_eq]
  apply Quaternion.ext <;> simp [cast,Representative.quat,pack,over]

theorem cast_scale (p : ℕ) [Fact p.Prime] (q : ℍ[ℚ]) (a : ℚ) :
    cast p (a • q) = (a:ℚ_[p]) • cast p q := by
  apply Quaternion.ext <;> simp [cast]

theorem factors {g h : Representative} (e : proj (gridPoint g) = proj (gridPoint h)) :
    diagonal g = diagonal h := by
  obtain ⟨a,ha,t⟩ := (proj_eq (live_grid _) (live_grid _)).mp e
  apply Subtype.ext
  apply Action.ext
  intro p _
  change g.motion.run p = h.motion.run p
  apply Equiv.ext
  intro x
  apply Function.LeftInverse.injective (point_arr (R := ℚ_[p]))
  rw [Representative.formula,Representative.formula,← cast_grid,t,cast_scale,cast_grid,
    rot_smul (Rat.cast_ne_zero.mpr ha)]

theorem diagonal_mul (g h : Representative) :
    diagonal (g.compose h) = diagonal g * diagonal h :=
  Subtype.ext (Action.ext fun p _ => Representative.act_compose g h p)

def select (x : G) : Ad := diagonal (reaches x).choose

theorem select_grid (g : Representative) : select (proj (gridPoint g)) = diagonal g :=
  factors (reaches _).choose_spec

theorem select_mul (x y : G) : select (x*y) = select x * select y := by
  obtain ⟨g,rfl⟩ := reaches x
  obtain ⟨h,rfl⟩ := reaches y
  rw [← Weights.product_eq (live_grid g) (live_grid h),← grid_product,
    select_grid,select_grid,select_grid,diagonal_mul]

def embed : G →* Ad where
  toFun := select
  map_mul' := select_mul
  map_one' := mul_right_cancel ((select_mul 1 1).symm.trans (by rw [mul_one,one_mul]))

theorem embed_grid (g : Representative) :
    embed (proj (gridPoint g)) = diagonal g := select_grid _

theorem embed_proj {x : Hurwitz.H} (h : rat x ≠ 0) :
    embed (proj x) = diagonal (lift x h) := by
  rw [← embed_grid,lift_proj]

theorem all_rational (x : G) : ∃ g : Representative, embed x = diagonal g :=
  ⟨_, (congrArg embed (reaches x).choose_spec.symm).trans (embed_grid _)⟩

theorem odd_projection (D : Base) (v : Place) (x : Hurwitz.H) (h : rat x ≠ 0) :
    (mat D x v).det ≠ 0 := by
  rw [mat,image_det]
  exact Nat.cast_ne_zero.mpr (mt (size_zero _).mp h)

theorem double_matrix (D : Base) (v : Place) (x : Hurwitz.H) (h : rat x ≠ 0) :
    (D v).block (tuple (lift x h) v.p).a (tuple (lift x h) v.p).w =
      (2:ℤ_[v.p]) • mat D x v := by
  have scale_block (a : ℤ_[v.p]) (w : V ℤ_[v.p]) :
      (2:ℤ_[v.p]) • (D v).block a w = (D v).block (2*a) (scale 2 w) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Orbit.Split.Data.block,scale] <;> ring
  rw [mat,image,block,scale_block]
  congr 1
  · simp [tuple,lift,tr,eval]
    linear_combination -(x.d:ℤ_[v.p])*(D v).half
  apply extV <;> simp [tuple,lift,vec,over,eval,scale] <;>
    linear_combination -(x.d:ℤ_[v.p])*(D v).half

theorem at_odd (D : Base) (v : Place) (x : Hurwitz.H) (h : rat x ≠ 0) :
    evalAt v.p (embed (proj x)) = (D v).send _ (odd_projection D v x h) := by
  rw [embed_proj h]
  change (lift x h).motion.run v.p = _
  have e : ((2:ℤ_[v.p]) • (1:Orbit.Split.M ℤ_[v.p])).det ≠ 0 := by
    rw [Matrix.det_smul,Matrix.det_one,mul_one]
    exact pow_ne_zero _ (by norm_num)
  have nz := odd_projection D v x h
  have c : (((2:ℤ_[v.p]) • (1:Orbit.Split.M ℤ_[v.p])) * mat D x v).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero e nz
  have eq := (D v).times e nz c
  rw [Orbit.Split.Data.central,one_mul] at eq
  have b := double_matrix D v x h
  rw [tuple_eq,← eq,Orbit.Split.Data.send,(D v).from_block c (by
    rw [Matrix.smul_mul,one_mul];exact b)]

theorem dyad_projection {x : Hurwitz.H} (h : rat x ≠ 0) (z : Dyadic.W) :
    evalAt 2 (embed (proj x)) (raiseV z) = raiseV ((Weights.spin x h).val z) := by
  rw [embed_proj h]
  change (lift x h).motion.run 2 _ = _
  rw [tuple_eq]
  apply Alignment.Turn.apply
  exact Weights.spin_spec _ _ _

end Pollock.Canonical
