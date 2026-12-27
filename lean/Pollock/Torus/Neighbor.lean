module

public import Pollock.Orbit.Hermite
public import Pollock.OddFactor
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! A spherical matrix coefficient at distance one. The local input
    is a unitary action with the ordinary degree-p Hecke equation.
    Singular integral matrices may act by zero. -/
@[expose] public section
noncomputable section
namespace Pollock.Torus.CST

open Chandee Orbit Orbit.Split Matrix Finset Real

variable {p : ℕ} [Fact p.Prime]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {w : W} {u : ℝ}

structure Neighbor (p : ℕ) [Fact p.Prime] (w : W) (u : ℝ) where
  act : M ℤ_[p] → W → W
  law : ∀ A B v, act (A*B) v = act A (act B v)
  unitary : ∀ A, IsUnit A.det → ∀ x y, inner ℂ (act A x) (act A y) = inner ℂ x y
  fixed : ∀ A, IsUnit A.det → act A w = w
  hecke : ∑ i : Index p, act (i.matrix ℤ_[p]) w = ((2*√p*u:ℝ):ℂ) • w

namespace Neighbor
variable (T : Neighbor p w u)

def val (A : M ℤ_[p]) := inner ℂ (T.act A w) w / inner ℂ w w

def base (p : ℕ) [Fact p.Prime] : M ℤ_[p] := !![p,0;0,1]

theorem right (A B : M ℤ_[p]) (h : IsUnit B.det) : T.val (A*B) = T.val A := by
  rw [val,T.law,T.fixed _ h,val]

theorem left (A B : M ℤ_[p]) (h : IsUnit B.det) : T.val (B*A) = T.val A := by
  have e := T.unitary B h (T.act A w) w
  rw [T.fixed _ h] at e
  rw [val,T.law,e,val]

theorem index_val (i : Index p) : T.val (i.matrix ℤ_[p]) = T.val (base p) := by
  have pr := (Fact.out : p.Prime)
  rcases (Nat.dvd_prime pr).mp i.divides with h|h
  · let B : M ℤ_[p] := !![0,1;1,0]
    have hu : IsUnit B.det := by simp [B,det_fin_two]
    have ho := i.off_lt
    rw [h] at ho
    have e : i.matrix ℤ_[p] = B * base p * B := by
      ext k l
      fin_cases k <;> fin_cases l <;>
        simp [Index.matrix,Index.other,h,show i.off=0 by omega,B,base,
          Matrix.mul_apply,Fin.sum_univ_two]
    rw [e,T.right _ _ hu,T.left _ _ hu]
  · let B : M ℤ_[p] := !![1,i.off;0,1]
    have hu : IsUnit B.det := by simp [B,det_fin_two]
    have e : i.matrix ℤ_[p] = B * base p := by
      ext k l
      fin_cases k <;> fin_cases l <;>
        simp [Index.matrix,Index.other,h,B,base,Matrix.mul_apply,Fin.sum_univ_two,pr.ne_zero]
    rw [e,T.left _ _ hu]

theorem neighbors (p : ℕ) [Fact p.Prime] : Fintype.card (Index p) = p+1 := by
  have pr := (Fact.out : p.Prime)
  rw [Index.count,pr.divisors,sum_insert (by simpa using pr.ne_one.symm),sum_singleton,add_comm]

theorem radial (hn : w ≠ 0) : T.val (base p) = (rho p*u:ℝ) := by
  have e : ∑ i : Index p, T.val (i.matrix ℤ_[p]) = ((2*√p*u:ℝ):ℂ) := by
    unfold val
    rw [← Finset.sum_div,← sum_inner,T.hecke,inner_smul_left,Complex.conj_ofReal,
      mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr hn)]
  simp_rw [T.index_val] at e
  rw [Finset.sum_const,Finset.card_univ,neighbors,nsmul_eq_mul] at e
  have h : ((p+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero p)
  apply mul_left_cancel₀ h
  rw [e,rho]
  push_cast
  have a : (p:ℂ)+1 ≠ 0 := by simpa using h
  field_simp

theorem first (hn : w ≠ 0) {A : M ℤ_[p]} (h : ∃ z, IsUnit z ∧ A.det = p*z) :
    T.val A = (rho p*u:ℝ) := by
  obtain ⟨z,⟨v,rfl⟩,d⟩ := h
  let B : M ℤ_[p] := !![(↑(v⁻¹):ℤ_[p]),0;0,1]
  have hb : B.det = ↑(v⁻¹) := by simp [B,det_fin_two]
  have e : (A*B).det = (p:ℤ_[p])^1 := by rw [det_mul,d,hb,mul_assoc];simp
  have normal := Hermite.exists_rep _ e
  rw [pow_one] at normal
  obtain ⟨i,C,hc,k⟩ := normal
  have ub : IsUnit B.det := hb.symm ▸ (v⁻¹).isUnit
  have uc : IsUnit C.det := hc.symm ▸ isUnit_one
  rw [← T.right A _ ub,← T.right _ _ uc,k,T.index_val,T.radial hn]

end Neighbor
end Pollock.Torus.CST
