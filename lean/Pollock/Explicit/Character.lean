module

public import Pollock.Explicit.Dirichlet

/-! The primitive Dirichlet ray. The pole term is retained exactly at conductor one. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side
namespace Character

def arg (δ : ℕ) := (1+2*(δ:ℝ))/4
def corr (δ : ℕ) (b : ℝ) := (digam (arg δ + b/2) - log π)/2
def poleCount (q : ℕ) : ℝ := if q = 1 then 2 else 0
def shift (δ j : ℕ) : ℝ := 2*((j:ℝ)+arg δ)

theorem step (δ j : ℕ) : 1/2 ≤ shift δ j := by
  unfold shift arg
  linarith [Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) δ]

/-- The shift of both gamma arguments by one covers the zeta factor
    with initial argument one fourth. -/
theorem gamma (δ : ℕ) {b : ℝ} (hb : 0 < b) :
    HasSum (fun j => 1/shift δ j - 1/(shift δ j+b)) (corr δ b - corr δ 0) := by
  have hp : 0 < arg δ := by unfold arg; positivity
  have hh : 0 < arg δ+b/2 := by positivity
  have h := ((psi_expansion (show 1/2 ≤ arg δ+b/2+1 by linarith)).sub
      (psi_expansion (show 1/2 ≤ arg δ+1 by linarith))).div_const 2
  apply (hasSum_nat_add_iff' 1).mp
  convert h.congr_fun (g := fun j => 1/shift δ (j+1) - 1/(shift δ (j+1)+b))
    (fun j => ?_) using 1
  · simp only [Finset.sum_range_one,shift,Nat.cast_zero,zero_add,corr,zero_div,add_zero,
      digam_step hp,digam_step hh]
    field_simp
    ring
  unfold shift psi
  push_cast
  have u := Nat.cast_nonneg (α := ℝ) j
  field_simp
  ring

variable {q : ℕ} [NeZero q]

/-- Partial fractions for a completed primitive character. At conductor
    one remove both poles before taking the logarithmic derivative. -/
structure Zeros (χ : DirichletCharacter ℂ q) (δ : ℕ) where
  z : ℕ → ℂ
  strip : ∀ j, 0 < (z j).re ∧ (z j).re < 1
  zero : ∀ j, χ.LFunction (z j) = 0
  logarithmic : ∀ b, 0 < b → (q = 1 → b ≠ 1/2) → along χ.LFunction b ≠ 0 →
    HasSum (fun n => ((1/2+(b:ℂ)-z n)⁻¹).re)
      (poleCount q * residues b + (L q/2+corr δ b) + realSlope χ.LFunction b)

def Hadamard : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ.IsQuadratic →
    ∀ δ : ℕ, δ ≤ 1 → χ (-1) = (-1)^δ → Nonempty (Zeros χ δ)

variable {χ : DirichletCharacter ℂ q} {δ : ℕ}

def data (Z : Zeros χ δ) : Data Power ℕ where
  γ n := (Z.z n).im
  r := shift δ
  t := freq
  d := amplitude (fun p k => (χ (↑(p^k:ℕ))).re)
  c := L q/2+corr δ 0
  e := poleCount q

theorem Zeros.ray (Z : Zeros χ δ) (g : CriticalLine χ.LFunction) : (data Z).Ray := by
  refine ⟨step δ,time_pos,fun b hb => ?_⟩
  have hu : 0 < b := by linarith
  have he : along χ.LFunction b ≠ 0 := by
    apply χ.LFunction_ne_zero_of_one_le_re
    · exact Or.inr (by intro h;apply_fun Complex.re at h;norm_num at h;linarith)
    norm_num;linarith
  refine ⟨_,_,gamma δ hu,(dirichlet χ).euler b (by linarith),?_⟩
  have h := Z.logarithmic b hu (fun _ => by linarith) he
  convert h.congr_fun (g := fun n => base b (Z.z n).im) (fun n =>
    (hadamard_term (g (Z.z n) (Z.strip n).1 (Z.strip n).2 (Z.zero n)) b).symm) using 1
  all_goals simp only [data]
  ring

def Zeros.odd (Z : Zeros χ 1) (hq : q ≠ 1) :
    Spectrum .character (L q/2) χ.LFunction where
  z := Z.z
  strip := Z.strip
  zeros := Z.zero
  hadamard b hb he := by
    have h := Z.logarithmic b hb (fun e => (hq e).elim) he
    have w : Arch.character.atRay b = corr 1 b := by
      norm_num [Arch.atRay,Arch.d,Arch.z,corr,arg]
    rw [w]
    simpa [poleCount,hq] using h

end Character

end Pollock.Explicit
