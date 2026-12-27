module

public import Pollock.Cusp.Automorphy

/-! Integral identities for the support of the Gauss transform. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel

open Matrix
open scoped Matrix

theorem Integral.half_symm (q : Integral) : q.halfᵀ = q.half := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem Integral.add (q : Integral) (x y : Triple ℤ) :
    q.eval (x+y) = q.eval x+q.eval y+(q.gram *ᵥ y) ⬝ᵥ x := by
  simp [Integral.eval,Integral.gram,mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem Integral.rescale (q : Integral) (x : Triple ℤ) (d : ℤ) :
    q.eval (d • x) = d^2*q.eval x := q.square x d

theorem Integral.reciprocity (q : Integral) (v x : Triple ℤ) :
    v ⬝ᵥ q.half.adjugate *ᵥ x = (q.half.adjugate *ᵥ v) ⬝ᵥ x := by
  rw [dotProduct_mulVec,← mulVec_transpose,adjugate_transpose,q.half_symm]

variable {q : Integral}

theorem Genus.scaled_left (g : Genus q) (v : Triple ℤ) :
    q.half.adjugate *ᵥ (q.gram *ᵥ v) = (14820:ℤ) • v := by
  rw [← g.twice,smul_mulVec,mulVec_smul,mulVec_mulVec,adjugate_mul,smul_mulVec,
    one_mulVec,g.det,smul_smul]
  rfl

theorem Genus.injective (g : Genus q) : Function.Injective q.gram.mulVec := by
  intro u v h
  have e := congrArg q.half.adjugate.mulVec h
  rw [g.scaled_left,g.scaled_left] at e
  funext i
  exact mul_left_cancel₀ (by decide : (14820:ℤ) ≠ 0) (congrFun e i)

theorem Genus.frequency_image (g : Genus q) (v : Triple ℤ) :
    (q.frequency (q.gram *ᵥ v):ℤ) = 29640*q.eval v := by
  rw [g.frequency_eq,g.scaled_left,dotProduct_smul,smul_eq_mul,dotProduct_comm,
    ← g.twice,smul_mulVec,dotProduct_smul,smul_eq_mul,g.quadratic]
  ring

theorem Genus.in_range (g : Genus q) {v : Triple ℤ}
    (h : ∀ i, (14820:ℤ) ∣ (q.half.adjugate *ᵥ v) i) : v ∈ Set.range q.gram.mulVec := by
  choose u hu using h
  have e : q.half.adjugate *ᵥ v = (14820:ℤ) • u := funext hu
  have w := g.scaled_inverse v
  rw [e,mulVec_smul] at w
  exact ⟨u,funext fun i => mul_left_cancel₀ (by decide : (14820:ℤ) ≠ 0) (congrFun w i)⟩

theorem Genus.probe (g : Genus q) (c : ℕ) (hc : 29640 ∣ c) (i : Fin 3) :
    ∃ t : Triple ℤ, q.gram *ᵥ t = (c:ℤ) • Pi.single i 1 ∧
      (c:ℤ) ∣ q.eval t ∧ ∀ v : Triple ℤ,
        14820*(v ⬝ᵥ t) = c*(q.half.adjugate *ᵥ v) i := by
  obtain ⟨b,rfl⟩ := hc
  let e : Triple ℤ := Pi.single i 1
  refine ⟨(2*(b:ℤ)) • (q.half.adjugate *ᵥ e),?_,?_,?_⟩
  · rw [mulVec_smul,g.scaled_inverse,smul_smul]
    push_cast
    rw [show 2*(b:ℤ)*14820 = 29640*b by ring]
  · rw [q.rescale,g.inverse,g.det]
    exact ⟨(b:ℤ)*q.dualZ e,by push_cast; ring⟩
  · intro v
    rw [dotProduct_smul,smul_eq_mul,q.reciprocity,dotProduct_single_one]
    push_cast
    ring

end Pollock.Waibel
