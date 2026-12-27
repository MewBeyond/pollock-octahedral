module

public import Pollock.Explicit.Evaluations

/-! Pair the two convergent lists before differentiating the logarithmic derivative. -/
@[expose] public section
noncomputable section
namespace Pollock.Explicit
open MeasureTheory Set Real Filter Topology Poisson

open Poisson.Side Chandee.Contour Finset
namespace Resolvent

variable {X q : ℕ} {l u : ℝ} {F : ℂ → ℂ}

theorem prime (c : Chandee.Coeff) (hx : 1 < X) (u : ℝ) (i : Power) :
    amplitude (fun p k => 2*c p k) i * test (L X) u (freq i) =
      L X * cut c X u i := by
  rcases i with ⟨p,k⟩
  by_cases hp : p.Prime
  · have hl := Chandee.Lpos hx
    have hn := pow_pos hp.pos (k+1)
    by_cases h : p^(k+1) ≤ X
    · have e := Lmono hn h
      simp only [amplitude,hp,ite_true,test,freq,max_eq_left (sub_nonneg.mpr e),cut,h,
        and_self,factor,radius]
      field_simp
    have e := Lmono (Nat.zero_lt_of_lt hx) (le_of_not_ge h)
    simp [amplitude,hp,test,freq,max_eq_right (sub_nonpos.mpr e),cut,h]
  simp [amplitude,hp,cut]

theorem shifts_sum (hl : 0 < l) (hu : 0 < u) (j : ℕ) :
    Arch.standard.term (test l u) j =
    l*(∑ i, (1/Arch.standard.b i j - K (-(Arch.standard.b i j:ℂ)) u)) -
      (∑ i, dK (-(Arch.standard.b i j:ℂ)) u) - trivial l u j := by
  rw [Arch.term,Chandee.Contour.trivial,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => eval_shift hl hu (Arch.standard.pos i j))

variable (S : Spectrum .standard (L q/2) F) (R : Regular F) (g : CriticalLine F)
include g

theorem pair (hl : 0 < l) (hu : 0 < u) (j : ℕ) :
    integrate (wave (S.z j).im) (test l u) - Arch.standard.term (test l u) j =
      l*kernel S j u + changeRate S j u + ordinary S l u j + trivial l u j := by
  rw [← imag S j,eval_complex hl hu (axis S g j),shifts_sum hl hu,kernel,changeRate,
    ordinary,loc]
  ring

include R in
theorem sum (hx : 1 < X) (hu : 0 < u) :
    HasSum (fun j => integrate (wave (S.z j).im) (test (L X) u) -
      Arch.standard.term (test (L X) u) j)
      (L X*(L q/2+Arch.standard.base+realSlope F u) + deriv (realSlope F) u +
        (∑' j, ordinary S (L X) u j) + (∑' j, trivial (L X) u j)) := by
  have h := ((value S R g hu).mul_left (L X)).add (derivative_sum S R g hu)
  exact ((h.add (ordinary_sum S R g hu le_rfl (L X)).1.hasSum).add
    (trivial_sum hx hu).1.hasSum).congr_fun (fun j => pair S g (Chandee.Lpos hx) hu j)

end Resolvent

end Pollock.Explicit
