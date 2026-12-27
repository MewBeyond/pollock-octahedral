module

public import Pollock.Explicit.Triangles
public import Pollock.Explicit.Character

/-! The prime test, including the trivial character, from raw Hadamard partial fractions. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Moment
namespace Character
variable {q δ : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem base_corr (δ : ℕ) : corr δ 0 = Tent.digamma δ := by
  simp [corr,arg,digam,Tent.digamma]

theorem prime_terms (Z : Zeros χ δ) {P : ℝ} {F : ℝ → ℝ}
    (h : HasSum (fun i => (data Z).d i*F ((data Z).t i)) P) :
    HasSum (Tent.primeTerm χ F) P := by
  let τ : Power → Power := fun i => (i.1,i.2+1)
  have hi : Function.Injective τ :=
    by rintro ⟨p,k⟩ ⟨r,l⟩ he;simpa [τ] using he
  apply (hi.hasSum_iff ?_).mp
  · refine h.congr_fun ?_
    rintro ⟨p,k⟩
    by_cases hp : p.Prime <;> simp [Tent.primeTerm,τ,data,amplitude,freq,hp]
    ring
  · rintro ⟨p,k⟩ hk
    cases k with
    | zero => simp [Tent.primeTerm]
    | succ k => exact (hk ⟨(p,k),rfl⟩).elim

theorem Zeros.formula (Z : Zeros χ δ) (g : CriticalLine χ.LFunction)
    {x : ℝ} (hx : 2 ≤ x) (ε : ℝ) : Nonempty (Tent.Formula χ δ (Tent.transform ε x)) := by
  obtain ⟨G,P,hG,hP,hZ⟩ := (Triangle.tent (Z.ray g) hx ε).trace
  refine ⟨⟨Z.z,Z.strip,Z.zero,G,P,prime_terms Z hP,hG.congr_fun (fun j => ?_),?_⟩⟩
  · have e : Tent.shift (2*j+δ) = (data Z).r j := by
      simp only [Tent.shift,data,shift,arg]
      push_cast
      ring
    unfold Tent.archTerm laplace
    rw [e]
    simp only [Side.radius,mul_comm ((data Z).r j)]
  have e : Tent.atPole (Tent.transform ε x) = integrate pole (Tent.transform ε x) :=
    Triangle.fold x ε (f := pole) mild_pole.cont (fun t => by simp [pole,neg_div])
  have u : (if q = 1 then 2*Tent.atPole (Tent.transform ε x) else 0) =
      (data Z).e * integrate pole (Tent.transform ε x) := by
    simp only [data,poleCount,e];split <;> ring
  simp only [data,base_corr] at hZ
  rw [u]
  refine hZ.congr_fun fun j => ?_
  rw [Tent.ordinate (g _ (Z.strip j).1 (Z.strip j).2 (Z.zero j)),Tent.restrict_real,
    Complex.ofReal_re]
  exact Triangle.fold x ε (f := wave (Z.z j).im) (mild_wave _).cont
    (fun t => by simp [wave,neg_mul])

theorem Hadamard.tents (W : Hadamard)
    (g : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), CriticalLine χ.LFunction) :
    Tent.GuinandWeil := by
  intro q _ χ hp hr δ hd he x hx ε _
  obtain ⟨Z⟩ := W χ hp hr δ hd he
  exact Z.formula (g χ) hx ε

end Character

end Pollock.Explicit
