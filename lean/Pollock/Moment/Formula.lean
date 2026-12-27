module

public import Pollock.Moment.Duplication

/-! A one-character Guinand–Weil input, with complex zeros before
    GRH. Apply it independently at the trivial character and at the
    primitive character constructed from the Jacobi symbol. -/
@[expose] public section
noncomputable section
namespace Pollock.Moment.Tent
open MeasureTheory

def entire (F : ℝ → ℝ) (v : ℂ) :=
  (∫ t : ℝ, (F t:ℂ) * Complex.cos ((t:ℂ)*v)) / 2

theorem restrict_real (F : ℝ → ℝ) (t : ℝ) :
    entire F t = (kernel F t:ℂ) := by
  rw [entire,kernel,inverse,Complex.ofReal_div,Complex.ofReal_ofNat,← integral_complex_ofReal]
  simp only [Complex.ofReal_mul,Complex.ofReal_cos]

theorem ordinate {z : ℂ} (h : z.re = 1/2) :
    (z-1/2)/Complex.I = (z.im:ℂ) := by
  rw [Complex.div_I]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,h]

variable {q δ d : ℕ} {x ε : ℝ}

/-- Zeros are counted with multiplicity. Neither an assertion about
    the critical line nor a conductor bound is part of this input. -/
structure Formula [NeZero q] (χ : DirichletCharacter ℂ q) (δ : ℕ) (F : ℝ → ℝ) where
  z : ℕ → ℂ
  strip : ∀ j, 0 < (z j).re ∧ (z j).re < 1
  zero : ∀ j, χ.LFunction (z j) = 0
  A : ℝ
  P : ℝ
  prime : HasSum (primeTerm χ F) P
  gamma : HasSum (fun j => archTerm F (2*j+δ)) A
  trace : HasSum (fun j => (entire F ((z j - 1/2)/Complex.I)).re)
    ((if q = 1 then 2*atPole F else 0) + (L q/2+digamma δ)*F 0 + A - P)

/-- The classical explicit formula for a single primitive real
    character and one of the two triangle transforms. -/
def GuinandWeil : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ.IsQuadratic →
  ∀ δ : ℕ, δ ≤ 1 → χ (-1) = (-1)^δ → ∀ x : ℝ, 2 ≤ x → ∀ ε : ℝ, |ε|=1 →
    Nonempty (Formula χ δ (transform ε x))

theorem on_line [NeZero q] {χ : DirichletCharacter ℂ q} (g : CriticalLine χ.LFunction)
    (hx : 1 ≤ x) (E : Formula χ δ (transform ε x)) :
    HasSum (fun j => light (E.z j).im * (1+ε*Real.cos (center x * (E.z j).im)))
    ((if q = 1 then 2*(pole*(1+ε*Real.cosh (center x/2))) else 0) +
      (L q/2+digamma δ) + E.A - primeSide χ ε x) := by
  have e := E.trace
  rw [pole_test,origin hx,mul_one,E.prime.unique (prime_sum χ ε hx)] at e
  apply e.congr_fun
  intro j
  rw [ordinate (g (E.z j) (E.strip j).1 (E.strip j).2 (E.zero j)),restrict_real,
    Complex.ofReal_re,real_test]

def weave {α : Type*} (a b : ℕ → α) (j : ℕ) :=
  if j%2=0 then a (j/2) else b (j/2)

theorem weave_even {α : Type*} (a b : ℕ → α) (j : ℕ) : weave a b (2*j) = a j := by
  rw [weave,ite_eq_left (by omega),show 2*j/2=j by omega]

theorem weave_odd {α : Type*} (a b : ℕ → α) (j : ℕ) : weave a b (2*j+1) = b j := by
  rw [weave,ite_eq_right (by omega),show (2*j+1)/2=j by omega]

theorem derive (W : GuinandWeil) : Weil := by
  intro g d hd x hx
  let _ : NeZero (Kronecker.modulus hd) := ⟨(Kronecker.modulus_pos hd).ne'⟩
  have ht : trivial.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr (one_pow _)
  have hl : 2 ≤ x := by linarith
  have hu : 1 ≤ x := by linarith
  obtain ⟨Z⟩ := W trivial DirichletCharacter.isPrimitive_one_level_one ht 0 (by decide)
    (by rw [trivial_eq,pow_zero]) x hl (-1) (by norm_num)
  obtain ⟨C⟩ := W (Kronecker.primitive hd) (Kronecker.is_primitive hd) (Kronecker.is_quad hd)
    1 le_rfl (by rw [pow_one];exact Kronecker.is_odd hd) x hl 1 (by norm_num)
  have hn : Kronecker.modulus hd ≠ 1 :=
    fun h => Kronecker.nontriv hd (DirichletCharacter.level_one' _ h)
  have a := on_line (g trivial) hu Z
  have b := on_line (g (Kronecker.primitive hd)) hu C
  rw [ite_eq_left rfl,show L 1 = 0 by simp [L]] at a
  rw [ite_eq_right hn] at b
  obtain ⟨e,f,he,hf,eq⟩ := paired hl Z.gamma C.gamma
  refine ⟨support hd x,⟨⟨e,f,weave (fun j => (Z.z j).im) (fun j => (C.z j).im),
    weave (fun _ => -1) (fun _ => 1),?_,he,hf,?_⟩⟩⟩
  · intro j; unfold weave;split <;> norm_num
  have ha := signed hd hu
  change HasSum _ (2*pole*(1-Real.cosh (center x/2))+L (Kronecker.modulus hd)/2 -
    Real.eulerMascheroniConstant - Real.log (8*Real.pi) + e + f + series (support hd x)/2)
  have hh := HasSum.even_add_odd (f := fun j =>
    light (weave (fun k => (Z.z k).im) (fun k => (C.z k).im) j) *
      (1+weave (fun _ => (-1:ℝ)) (fun _ => 1) j *
        Real.cos (center x * weave (fun k => (Z.z k).im) (fun k => (C.z k).im) j)))
    (a.congr_fun (fun j => by rw [weave_even,weave_even]))
    (b.congr_fun (fun j => by rw [weave_odd,weave_odd]))
  convert hh using 1
  linarith only [ha,duplication,eq]

end Pollock.Moment.Tent
