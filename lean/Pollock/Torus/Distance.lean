module

public import Pollock.Torus.Neighbor

/-! The radial recurrence along the split torus. Multiplying a primitive
    diagonal matrix by the p+1 Hermite representatives gives one step
    inward, with central scalar p, and p steps outward. -/
@[expose] public section
noncomputable section
namespace Pollock.Torus.CST
open Chandee Orbit Orbit.Split Matrix Finset Real

variable {p : ℕ} [Fact p.Prime] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {w : W} {u : ℝ}

structure Tree (p : ℕ) [Fact p.Prime] (w : W) (u : ℝ) extends Neighbor p w u where
  ne : w ≠ 0
  linear : ∀ A, ∃ f : W →ₗ[ℂ] W, act A = f
  scalar : ∀ A, act ((p:ℤ_[p]) • A) w = act A w

namespace Tree
variable (T : Tree p w u)

def leftRay (p : ℕ) [Fact p.Prime] (n : ℕ) : M ℤ_[p] := !![(p:ℤ_[p])^n,0;0,1]
def rightRay (p : ℕ) [Fact p.Prime] (n : ℕ) : M ℤ_[p] := !![1,0;0,(p:ℤ_[p])^n]

def coeff (n : ℕ) := T.val (leftRay p n)

theorem origin : T.coeff 0 = 1 := by
  have h : IsUnit (leftRay p 0).det := by simp [leftRay,det_fin_two]
  rw [coeff,Neighbor.val,T.fixed _ h,div_self (inner_self_ne_zero.mpr T.ne)]

theorem step_one : T.coeff 1 = (rho p*u:ℝ) := by
  rw [coeff,show leftRay p 1 = Neighbor.base p by simp [leftRay,Neighbor.base],
    T.radial T.ne]

theorem opposite (n : ℕ) : T.val (rightRay p n) = T.coeff n := by
  let B : M ℤ_[p] := !![0,1;1,0]
  have hu : IsUnit B.det := by simp [B,det_fin_two]
  have e : rightRay p n = B * leftRay p n * B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B,leftRay,rightRay,Matrix.mul_apply,Fin.sum_univ_two]
  rw [e,T.right _ _ hu,T.left _ _ hu,coeff]

def tip (p : ℕ) [Fact p.Prime] : Index p :=
  ⟨⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,(Fact.out : p.Prime).ne_zero⟩⟩,⟨0,Nat.zero_lt_one⟩⟩

theorem inward (n : ℕ) :
    T.val (leftRay p (n+1) * (tip p).matrix ℤ_[p]) = T.coeff n := by
  have e : leftRay p (n+1) * (tip p).matrix ℤ_[p] = (p:ℤ_[p]) • leftRay p n := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tip,Index.matrix,Index.diag,Index.other,Index.off,leftRay,
        Matrix.mul_apply,Fin.sum_univ_two,pow_succ']
  rw [e,Neighbor.val,T.scalar,coeff,Neighbor.val]

theorem outward (n : ℕ) (i : Index p) (h : i ≠ tip p) :
    T.val (leftRay p (n+1) * i.matrix ℤ_[p]) = T.coeff (n+2) := by
  have e : i.diag = p := by
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp i.divides with f|f
    · have a := i.off_lt
      exact False.elim (h (Index.equal f (show i.off = 0 by omega)))
    exact f
  let B : M ℤ_[p] := !![1,(p:ℤ_[p])^(n+1)*i.off;0,1]
  have hb : IsUnit B.det := by simp [B,det_fin_two]
  have t : leftRay p (n+1) * i.matrix ℤ_[p] = B * leftRay p (n+2) := by
    ext k j
    fin_cases k <;> fin_cases j <;>
      simp [B,leftRay,Index.matrix,Index.other,e,Matrix.mul_apply,Fin.sum_univ_two,
        (Fact.out : p.Prime).ne_zero,pow_succ]
  rw [t,T.left _ _ hb,coeff]

theorem radial_sum (n : ℕ) :
    ∑ i : Index p, T.val (leftRay p (n+1) * i.matrix ℤ_[p]) =
      T.coeff n + p*T.coeff (n+2) := by
  classical
  have e (i : Index p) :
      T.val (leftRay p (n+1) * i.matrix ℤ_[p]) =
       (if tip p = i then T.coeff n - T.coeff (n+2) else 0) + T.coeff (n+2) := by
    split
    · rename_i h
      rw [← h,T.inward,sub_add_cancel]
    rename_i h
    rw [T.outward n i (Ne.symm h),zero_add]
  simp_rw [e]
  rw [sum_add_distrib,Finset.sum_ite_eq,ite_eq_left (mem_univ _),Finset.sum_const,
    card_univ,Neighbor.neighbors,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem shifted (A : M ℤ_[p]) :
    ∑ i : Index p, T.val (A * i.matrix ℤ_[p]) = ((2*√p*u:ℝ):ℂ)*T.val A := by
  obtain ⟨f,h⟩ := T.linear A
  simp only [Neighbor.val,T.law,h,← Finset.sum_div,← sum_inner,← map_sum,T.hecke,
    map_smul,inner_smul_left,Complex.conj_ofReal]
  ring

theorem recurrence (n : ℕ) :
    (p:ℂ)*T.coeff (n+2) = ((2*√p*u:ℝ):ℂ)*T.coeff (n+1) - T.coeff n := by
  have e := T.radial_sum n
  rw [T.shifted] at e
  change _ = _ * T.val (leftRay p (n+1)) - _
  rw [e]
  ring

end Tree
end Pollock.Torus.CST
