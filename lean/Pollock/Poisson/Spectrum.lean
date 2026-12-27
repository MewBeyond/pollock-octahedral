module

public import Pollock.Poisson.Fourier
public import Pollock.Poisson.Ray
public import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! Common analytic data for the two uses of the Hadamard identity.
    No zero-location assertion beyond the open critical strip is assumed. -/
@[expose] public section
noncomputable section
namespace Pollock.Poisson
open Real Set Filter Topology Side

structure Regular (F : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ F
  boundary : ∀ t : ℝ, 1 ≤ t → F t ≠ 0
  limit : Tendsto (along F) atTop (𝓝 1)

theorem Regular.at_one {F : ℂ → ℂ} (h : Regular F) : F 1 ≠ 0 := by
  simpa using h.boundary 1 le_rfl

variable {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D}

theorem tends_one (χ : DirichletCharacter ℂ D) : Tendsto (along χ.LFunction) atTop (𝓝 1) := by
  have e := LSeries.tendsto_atTop (f := fun n : ℕ => χ n) (by
    rw [χ.abscissaOfAbsConv_eq_one (NeZero.ne D)]
    exact EReal.coe_lt_top 1)
  rw [Nat.cast_one,map_one] at e
  apply (e.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1:ℝ)/2)))).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have h : 1 < (1/2+(x:ℂ)).re := by norm_num;linarith
  simp only [Function.comp_apply,id,along,χ.LFunction_eq_LSeries h,Complex.ofReal_add,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,add_comm (x:ℂ)]

theorem odd_regular (ho : χ.Odd) : Regular χ.LFunction := by
  have t : χ ≠ 1 := by
    intro e
    have y : χ (-1) = -1 := ho
    rw [e,MulChar.one_apply isUnit_neg_one] at y
    norm_num at y
  exact ⟨DirichletCharacter.differentiable_LFunction t,fun x hx =>
    χ.LFunction_ne_zero_of_one_le_re (Or.inl t) (by simpa),tends_one χ⟩

/-- Partial fractions for the completed logarithmic derivative.
    Include both signs of the imaginary part and all multiplicities. -/
structure Spectrum {s : Side} (A : Arch s) (conductor : ℝ) (F : ℂ → ℂ) where
  z : ℕ → ℂ
  strip : ∀ j, 0 < (z j).re ∧ (z j).re < 1
  zeros : ∀ j, F (z j) = 0
  hadamard : ∀ a, 0 < a → along F a ≠ 0 →
    HasSum (fun j => ((1/2+(a:ℂ)-z j)⁻¹).re)
      (conductor + A.atRay a + realSlope F a)

variable {F : ℂ → ℂ} {s : Side} {A : Arch s} {C : ℝ} (S : Spectrum A C F)

theorem Spectrum.critical (g : CriticalLine F) (j : ℕ) : (S.z j).re = 1/2 :=
  g (S.z j) (S.strip j).1 (S.strip j).2 (S.zeros j)

theorem Spectrum.real_sum (g : CriticalLine F) {a : ℝ} (ha : 0 < a) (he : along F a ≠ 0) :
    HasSum (fun j => base a (S.z j).im) (C + A.atRay a + realSlope F a) :=
  (S.hadamard a ha he).congr_fun fun j => (hadamard_term (S.critical g j) a).symm

end Pollock.Poisson
