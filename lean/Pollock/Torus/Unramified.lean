module

public import Pollock.Torus.Shells
public import Pollock.Torus.Radial

/-! Integral models off the discriminant. In the inert case choose a
    unit representative. In the split case use the two diagonal entries
    up to common scalar, writing a unit ratio and an integer valuation. -/
@[expose] public section
noncomputable section
namespace Pollock.Torus.CST
open Chandee MeasureTheory Orbit Orbit.Split Matrix

variable {p A D q : ℕ} [Fact p.Prime] {u : ℝ}

structure Inert (p : ℕ) [Fact p.Prime] (u : ℝ) where
  R : Haar.Inert p
  W : Type
  [add : NormedAddCommGroup W]
  [space : InnerProductSpace ℂ W]
  vector : W
  ne : vector ≠ 0
  action : Neighbor p vector u
  repr : R.Ω → M ℤ_[p]
  det : ∀ x, IsUnit (repr x).det

attribute [instance] Inert.add Inert.space

namespace Inert
variable (T : Inert p u)

def integral := ‖∫ x, T.action.val (T.repr x) ∂T.R.ν‖

theorem value : T.integral = 1 := by
  have t : (fun x => T.action.val (T.repr x)) = fun _ => 1 := by
    funext x
    rw [Neighbor.val,T.action.fixed _ (T.det x),div_self (inner_self_ne_zero.mpr T.ne)]
  rw [integral,t,MeasureTheory.integral_const,T.R.volume,one_smul,norm_one]

end Inert

structure Diagonal (p : ℕ) [Fact p.Prime] (u : ℝ) where
  R : Haar.Split p
  W : Type
  [add : NormedAddCommGroup W]
  [space : InnerProductSpace ℂ W]
  vector : W
  action : Tree p vector u
  unit : R.Ω → ℤ_[p]ˣ

attribute [instance] Diagonal.add Diagonal.space

namespace Diagonal
variable (T : Diagonal p u)

def diag (x : T.R.Ω) : M ℤ_[p] :=
  if 0 ≤ T.R.index x then Tree.leftRay p (T.R.index x).natAbs
  else Tree.rightRay p (T.R.index x).natAbs

def units (x : T.R.Ω) : M ℤ_[p] := !![(T.unit x:ℤ_[p]),0;0,1]

def coefficient (x : T.R.Ω) := T.action.val (T.diag x * T.units x)

def integral := ‖∫ x, T.coefficient x ∂T.R.ν‖

theorem cell (x : T.R.Ω) : T.coefficient x = T.action.coeff (T.R.index x).natAbs := by
  have h : IsUnit (T.units x).det := by simp [units,det_fin_two]
  rw [coefficient,T.action.right _ _ h,diag]
  split
  · rfl
  exact T.action.opposite _

theorem compute {z : ℂ} (hz : ‖z‖ = 1) (e : z.re = u) :
    Integrable T.coefficient T.R.ν ∧ T.integral = splitVolume p u := by
  have h := T.R.integral T.cell (T.action.total hz e)
  have hu : |u| ≤ 1 := e ▸ ((Complex.abs_re_le_norm z).trans_eq hz)
  exact ⟨h.1,by rw [integral,h.2,Complex.norm_real,Real.norm_of_nonneg
    (split_pos (Fact.out : p.Prime).one_lt hu).le]⟩

end Diagonal

def Outside (B : LocalData A D q) (p : ℕ) [Fact p.Prime] (v : ℝ) : Prop :=
  if B.value p = 1 then ∃ T : Diagonal p (B.c p 1), v = Factors.raw B p T.integral
  else ∃ T : Inert p (B.c p 1), v = Factors.raw B p T.integral

theorem Outside.evaluate {B : LocalData A D q} {v : ℝ} (T : Outside B p v)
    (hd : ¬p ∣ D) : v = 1 := by
  have pr := (Fact.out : p.Prime)
  have ho : 2 < p := lt_of_le_of_ne pr.two_le (by
    rintro rfl
    exact hd (dvd_trans (dvd_mul_right 2 A) B.support))
  have hm : p ∉ removed A := fun h =>
    hd (dvd_trans (dvd_mul_of_dvd_right (Finset.mem_filter.mp h).2 2) B.support)
  unfold Outside at T
  split at T
  · rename_i he
    obtain ⟨R,rfl⟩ := T
    obtain ⟨z,hz,k,_⟩ := B.spherical ho pr hm
    have e := (k 1 (by decide)).1
    rw [pow_one] at e
    rw [(R.compute hz e.symm).2,Factors.split B pr hd ho hm he]
  rename_i he
  obtain ⟨R,rfl⟩ := T
  rw [R.value,Factors.inert B pr hd ho hm ((Factors.values B pr hd).1.resolve_left he)]

end Pollock.Torus.CST
