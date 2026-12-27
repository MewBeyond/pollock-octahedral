module

public import Pollock.Explicit.Windows
public import Pollock.Poisson.Identity

/-! From a completed partial fraction expansion to the real ray. No compact test is an input. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side

abbrev Power := ℕ × ℕ
def freq (i : Power) := L (i.1^(i.2+1))
def amplitude (c : ℕ → ℕ → ℝ) (i : Power) :=
  if i.1.Prime then L i.1 * c i.1 (i.2+1) / sqrt (i.1^(i.2+1):ℕ) else 0

theorem prime_eq (c : ℕ → ℕ → ℝ) (f : ℝ → ℝ) (i : Power) :
    primeTerm c f i = amplitude c i * f (freq i) := by
  by_cases h : i.1.Prime <;> simp [primeTerm,amplitude,freq,h]

/-- The ordinary logarithmic derivative in the open half-plane of
    absolute convergence, restricted to the real axis. -/
def Euler (F : ℂ → ℂ) (c : ℕ → ℕ → ℝ) : Prop :=
  ∀ b : ℝ, 1/2 < b → HasSum (fun i => amplitude c i * exp (-(b*freq i))) (-realSlope F b)

structure Source {s : Side} (A : Arch s) (C : ℝ) (F : ℂ → ℂ) (c : ℕ → ℕ → ℝ) where
  spectrum : Spectrum A C F
  regular : Regular F
  derivative : Euler F c

variable {s : Side} {A : Arch s} {C : ℝ} {F : ℂ → ℂ} {c : ℕ → ℕ → ℝ}

def terms (S : Spectrum A C F) (c : ℕ → ℕ → ℝ) : Data Power (ℕ × Fin A.d) where
  γ j := (S.z j).im
  r j := A.b j.2 j.1
  t := freq
  d := amplitude c
  c := C+A.base
  e := 0

theorem shifts (A : Arch s) (i : Fin A.d) (j : ℕ) : 1/2 ≤ A.b i j := by
  unfold Arch.b
  linarith [(A.interval i).1,Nat.cast_nonneg (α := ℝ) j]

theorem time_pos (i : Power) : 0 ≤ freq i := log_natCast_nonneg _

theorem gamma_sum (S : Spectrum A C F) (c : ℕ → ℕ → ℝ) {b : ℝ} (hb : 0 < b) :
    HasSum ((terms S c).gammaRay b) (A.atRay b-A.base) := by
  let f := (terms S c).gammaRay b
  have hn : 0 ≤ f := by
    intro j
    change 0 ≤ 1/A.b j.2 j.1-1/(A.b j.2 j.1+b)
    have := A.pos j.2 j.1
    exact sub_nonneg.mpr (by gcongr;linarith)
  have hf (j : ℕ) : HasSum (fun i => f (j,i)) (A.term (radial b) j) := by
    refine (hasSum_fintype _).congr_fun (fun i => ?_)
    exact (radial_eval (A.pos i j) hb).value.symm
  have h : Summable f := (summable_prod_of_nonneg hn).mpr
    ⟨fun j => (hf j).summable,((A.ray_series hb).congr_fun (fun j => (hf j).tsum_eq)).summable⟩
  exact ((h.hasSum.prod_fiberwise hf).unique (A.ray_series hb)) ▸ h.hasSum

theorem Source.ray (T : Source A C F c) (g : CriticalLine F) : (terms T.spectrum c).Ray := by
  refine ⟨fun j => shifts A _ _,time_pos,fun b hb => ?_⟩
  have h : 0 < b := by linarith
  refine ⟨_,_,gamma_sum T.spectrum c h,T.derivative b (by linarith),?_⟩
  convert T.spectrum.real_sum g h (to_right g T.regular.boundary h) using 1
  all_goals simp only [terms]
  ring

end Pollock.Explicit
