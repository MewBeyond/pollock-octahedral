module

public import Pollock.Cusp.Triangular

/-! Positive pivots and the two quadratic forms in the summation formula.
    The same determinant occurs in the scale and the dual exponent. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel.Jacobi

open Matrix
open scoped Matrix

def matrix (r s t u v w : ℝ) : Three ℝ :=
  !![r,r*u,r*v; r*u,r*u^2+s,r*u*v+s*w; r*v,r*u*v+s*w,r*v^2+s*w^2+t]

theorem matrix_det (r s t u v w : ℝ) :
    (matrix r s t u v w).det = r*s*t := by
  simp [matrix,Matrix.det_fin_three]
  ring

variable {q : Integral}

theorem leading (g : Genus q) : 0 < q.a ∧ 0 < q.a*q.b-(q.ab/2)^2 := by
  have ha : 0 < q.a := by
    simpa [Integral.eval] using g.positive ![1,0,0] (by simp)
  have y := g.positive ![-(q.ab/2),q.a,0] (by
    intro h
    exact ha.ne' (congrFun h 1))
  have h : q.ab = 2*(q.ab/2) := (Int.mul_ediv_cancel' (g.even 0 1)).symm
  have e : q.eval ![-(q.ab/2),q.a,0] = q.a*(q.a*q.b-(q.ab/2)^2) := by
    simp [Integral.eval]
    linear_combination -(q.a*(q.ab/2))*h
  rw [e] at y
  exact ⟨ha,pos_of_mul_pos_right y ha.le⟩

def Pivots.fits (P : Pivots) (q : Integral) : Prop :=
  (Int.castRingHom ℝ).mapMatrix q.half = matrix P.r P.s P.t P.u P.v P.w

theorem real_det (g : Genus q) : ((Int.castRingHom ℝ).mapMatrix q.half).det = 7410 := by
  rw [← RingHom.map_det,g.det]
  norm_num

theorem diagonalize (g : Genus q) : ∃ P : Pivots, P.fits q := by
  let r : ℝ := q.a
  let u : ℝ := ((q.ab/2 : ℤ) : ℝ)/r
  let v : ℝ := ((q.ca/2 : ℤ) : ℝ)/r
  let s : ℝ := q.b-r*u^2
  let w : ℝ := (((q.bc/2 : ℤ) : ℝ)-r*u*v)/s
  let t : ℝ := q.c-r*v^2-s*w^2
  have hr : 0 < r := by unfold r; exact_mod_cast (leading g).1
  have h1 : r*u = ((q.ab/2 : ℤ) : ℝ) := mul_div_cancel₀ _ hr.ne'
  have h2 : r*v = ((q.ca/2 : ℤ) : ℝ) := mul_div_cancel₀ _ hr.ne'
  have hs : 0 < s := by
    have h : 0 < r*(q.b:ℝ)-((q.ab/2 : ℤ) : ℝ)^2 := by unfold r; exact_mod_cast (leading g).2
    rw [← h1] at h
    exact pos_of_mul_pos_right (by unfold s; nlinarith : 0 < r*s) hr.le
  have h3 : r*u*v+s*w = ((q.bc/2 : ℤ) : ℝ) := by
    rw [show s*w = ((q.bc/2 : ℤ) : ℝ)-r*u*v from mul_div_cancel₀ _ hs.ne']
    ring
  have h4 : r*u^2+s = (q.b:ℝ) := by unfold s;ring
  have h5 : r*v^2+s*w^2+t = (q.c:ℝ) := by unfold t;ring
  have e : (Int.castRingHom ℝ).mapMatrix q.half = matrix r s t u v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [matrix,Integral.half,RingHom.mapMatrix_apply,
      map_apply, Int.coe_castRingHom,of_apply] <;>
      first | rfl | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm | exact h5.symm
  have hd := real_det g
  rw [e,matrix_det] at hd
  have ht := pos_of_mul_pos_right (show 0 < r*s*t by linarith) (mul_pos hr hs).le
  exact ⟨⟨r,s,t,u,v,w,hr,hs,ht⟩,e⟩

theorem cast_dot (M : Three ℤ) (v : Triple ℤ) :
    ((v ⬝ᵥ M *ᵥ v:ℤ) : ℝ) = (fun i => (v i:ℝ)) ⬝ᵥ
      ((Int.castRingHom ℝ).mapMatrix M) *ᵥ (fun i => (v i:ℝ)) := by
  simp [dotProduct,mulVec]

namespace Pivots

def primalQ (P : Pivots) (x y z : ℝ) :=
  P.r*(x+(P.u*y+P.v*z))^2 + P.s*(y+P.w*z)^2 + P.t*z^2

def dualQ (P : Pivots) (k l m : ℝ) :=
  P.r⁻¹*k^2 + P.s⁻¹*(l-P.u*k)^2 + P.t⁻¹*(m-P.shift k l)^2

variable {P : Pivots}

theorem volume (g : Genus q) (f : P.fits q) : P.r*P.s*P.t = 7410 := by
  rw [← matrix_det _ _ _ P.u P.v P.w,← f]
  exact real_det g

theorem primal (g : Genus q) (f : P.fits q) (v : Triple ℤ) :
    ((q.eval v:ℤ):ℝ) = P.primalQ (v 0) (v 1) (v 2) := by
  rw [g.quadratic,cast_dot,f]
  simp [primalQ,matrix,dotProduct,mulVec,Fin.sum_univ_three]
  ring

theorem dual (g : Genus q) (f : P.fits q) (v : Triple ℤ) :
    (q.frequency v:ℝ)/7410 = P.dualQ (v 0) (v 1) (v 2) := by
  have hh : (q.frequency v:ℝ) =
      ((v ⬝ᵥ q.half.adjugate *ᵥ v:ℤ) : ℝ) := by exact_mod_cast g.frequency_eq v
  rw [hh,cast_dot,RingHom.map_adjugate,f,← volume g f]
  simp [dualQ,shift,matrix,adjugate_fin_three,dotProduct,mulVec,Fin.sum_univ_three]
  have := P.hr
  have := P.hs
  have := P.ht
  field_simp
  ring

end Pivots
end Pollock.Waibel.Jacobi
