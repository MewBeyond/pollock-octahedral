module

public import Pollock.Euler.Gamma
public import Pollock.Euler.Dirichlet
public import Pollock.Euler.Data

/-! Use the same conductor and zeros for the short real interval
    estimate and for the Poisson-kernel refinement. -/
@[expose] public section
noncomputable section
namespace Pollock.Edge
open Set

variable {F : ℂ → ℂ} {A : Poisson.Arch .edge} {C x : ℝ}

theorem translate (F : ℂ → ℂ) (x : ℝ) :
    (1:ℂ)/2 + ((x-1/2:ℝ):ℂ) = x ∧ Poisson.along F (x-1/2) = F x ∧
    Poisson.realSlope F (x-1/2) = slope F x := by
  have e : (1:ℂ)/2 + ((x-1/2:ℝ):ℂ) = x := by push_cast;ring
  simp only [Poisson.along,Poisson.realSlope,e,slope,and_self]

theorem derivative_at (h : Poisson.Regular F) (hx : 1 ≤ x) :
    HasDerivAt (logAbs F) (slope F x) x := by
  have e := translate F x
  have a := Poisson.logarithmic (a := x-1/2) h.entire (by rw [e.2.1]; exact h.boundary x hx)
  have d := a.comp x ((hasDerivAt_id' x).sub_const (1/2))
  rw [mul_one,e.2.2] at d
  have u : (Poisson.logAbs F ∘ fun x : ℝ => x-1/2) = logAbs F := by
    funext t
    rw [Function.comp_apply,Poisson.logAbs,(translate F t).2.1]
    rfl
  rwa [u] at d

def fromSpectrum (T : Poisson.Spectrum A C F) (h : Poisson.Regular F)
    (g : CriticalLine F) : Trace F C A.d where
  G := gamma A
  r := slope F
  ordinate j := (T.z j).im
  logDerivative _ hx := derivative_at h hx.1
  gammaNonpos := gamma_nonpos A
  gammaBound := gamma_cost A
  zeros x hx := by
    have e := translate F x
    have t := T.real_sum g (a := x-1/2) (by linarith [hx.1]) (by
      rw [e.2.1]
      exact h.boundary x hx.1)
    rw [e.2.2] at t
    exact t

theorem dirichlet {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D} (ho : χ.Odd)
    (hq : χ.IsQuadratic) (hd : 2 ∣ D)
    (T : Poisson.Spectrum .character (L D/2) χ.LFunction)
    (g : CriticalLine χ.LFunction) : Character χ.LFunction D := by
  have E := Dirichlet.euler χ hq hd
  exact ⟨fromSpectrum T (Poisson.odd_regular ho) g,⟨E⟩⟩

theorem automorphic {A D q : ℕ} (B : Chandee.LocalData A D q)
    (h : Poisson.Regular F) (T : Poisson.Spectrum .adjoint (L B.qa/2) F)
    (e : Expansions F B.adj) (g : CriticalLine F) : Adjoint F B.adj := by
  have hu : B.qa ≤ 7410^2 := Nat.le_of_dvd (by decide) B.qa_small
  exact ⟨B.qa,B.artin.apos,hu,fromSpectrum T h g,e.euler B.lower,rfl⟩

end Pollock.Edge
