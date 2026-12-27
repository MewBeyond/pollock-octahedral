module

public import Pollock.Orbit.Insert

/-! From the finite eigenfunction equations to all the local identities,
    with the value on a singular tuple set equal to zero. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Pollock.Lattice Alignment Action Split
variable {s m : ℕ}

attribute [local instance] pr

namespace Chart
open Bundle Function
variable {d : ℕ} {v : Valid m s} (X : Chart v d) (f : Fin (d+1) → ℂ)
  (x : Action)

open scoped Classical in
def evaluate (Y : Matrices s) :=
  if Live Y then f (X.label (x*Bundle.assemble v Y)) else 0

theorem reads {Y : Matrices s} (h : Live Y) :
    X.evaluate f x Y = f (X.label (x*Bundle.assemble v Y)) := by
  rw [evaluate,ite_eq_left h]

theorem singular {Y : Matrices s} (h : ¬Live Y) : X.evaluate f x Y = 0 := by
  rw [evaluate,ite_eq_right h]

theorem at_one : X.evaluate f x 1 = f (X.label x) := by
  rw [X.reads f x (one_live _),empty,mul_one]

theorem at_step (i : Translations s) :
    X.evaluate f x (asMatrices i) = f (X.label (x*move v i)) := by
  rw [X.reads f x (as_live i),translations]

variable (p : ↥s.primeFactors) (Y : Matrices s)

theorem central (A : LocalMatrix p) :
    X.evaluate f x (update Y p ((p.val:ℤ_[p.val]) • A)) =
      X.evaluate f x (update Y p A) := by
  have hn : (p.val:ℤ_[p.val]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.val.Prime).ne_zero
  have nz : ((p.val:ℤ_[p.val]) • (1 : M ℤ_[p.val])).det ≠ 0 := by
    rw [Matrix.det_smul,Matrix.det_one,mul_one]
    exact pow_ne_zero _ hn
  have eq := live_mul p Y A _ nz
  rw [Matrix.mul_smul,Matrix.mul_one] at eq
  by_cases h : Live (update Y p A)
  · rw [X.reads f x (eq.mpr h),X.reads f x h,center_unit p Y A v h hn]
  rw [X.singular f x (mt eq.mp h),X.singular f x h]

theorem invariant (hx : Restricted x) (A B : LocalMatrix p) (hb : IsUnit B.det) :
    X.evaluate f x (update Y p (A*B)) = X.evaluate f x (update Y p A) := by
  have eq := live_mul p Y A _ hb.ne_zero
  by_cases h : Live (update Y p A)
  · rw [X.reads f x (eq.mpr h),X.reads f x h,X.congruent (hx.mul (restricted _ _))
      (hx.mul (restricted _ _)) (right_equiv p Y A B v X.subgroups x h hb)]
  rw [X.singular f x (mt eq.mp h),X.singular f x h]

theorem first (hx : Restricted x) {z : ℂ} (e : X.Equation (data v p) f z)
    (A : LocalMatrix p) :
    ∑ i : Index p.val, X.evaluate f x (update Y p (A*i.matrix ℤ_[p.val])) =
      z * X.evaluate f x (update Y p A) := by
  by_cases h : Live (update Y p A)
  · rw [X.reads f x h,← X.extend _ _ _ (Bundle.odd v p) (Bundle.away v p) e (hx.mul (restricted v _))]
    apply Finset.sum_congr rfl
    intro i _
    rw [X.reads f x ((live_mul p Y A _ (Reindex.live i)).mpr h),
      Bundle.insert p Y A _ v h (Reindex.live i),← mul_assoc]
    rfl
  rw [X.singular f x h,mul_zero]
  exact Finset.sum_eq_zero fun i _ =>
    X.singular f x (mt (live_mul p Y A _ (Reindex.live i)).mp h)

def eigen (hx : Restricted x) (z : ℕ → ℂ)
    (h : ∀ p : ↥s.primeFactors, X.Equation (data v p) f (z p.val)) :
    Eigen s z (f (X.label x)) (fun i => f (X.label (x*move v i))) where
  val := X.evaluate f x
  initial := X.at_one f x
  given := X.at_step f x
  equations p Y := ⟨X.central f x p Y,X.invariant f x p Y hx,X.first f x p Y hx (h p)⟩

end Chart

end Pollock.Orbit
