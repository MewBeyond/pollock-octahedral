module

public import Pollock.Switch.Eigen
public import Pollock.Switch.Auxiliary
public import Pollock.Switch.Rotation

/-! A prime rotation, including the non-vanishing checks needed for the lattice index. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
theorem take_turn {L x y z n : ℤ} (rep : x^2+y^2+L*z^2=n)
    (v : ((L=1 ∨ L=2) ∧ n%8=1) ∨ (L=3 ∧ n%4=1 ∧ n%3=1))
    (ns : ¬ IsSquare n) (nz : x ≠ 0) :
    ∃ t : Turn L x y z n, Target L t.p := by
  have lo : 1 ≤ L := by omega
  have hi : L ≤ 3 := by omega
  have xy : 0 < x^2+y^2 := by positivity
  have pos : 0 < n := by nlinarith [show 0 ≤ L*z^2 by positivity]
  lift n to ℕ using pos.le
  have ns' : ¬ IsSquare n := by
    rintro ⟨w,e⟩;apply ns;exact ⟨w,by exact_mod_cast e⟩
  obtain ⟨p,pr,b,t,u,a⟩ := choose_prime (L:=L) (n:=n) (by omega) ns'
  let : Fact p.Prime := ⟨pr⟩
  have unit {w : ℤ} (h : 0 < w) (k : w < p) : (w:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun d => k.not_ge (Int.le_of_dvd h d)
  have l : (L:ZMod p) ≠ 0 := unit (by omega) (by omega)
  have g := unit xy (by have : 0 ≤ L*z^2 := (by positivity);omega)
  have h : (n:ZMod p) ≠ 0 := by simpa using unit pos (by omega)
  let H := vec (L:ZMod p) x y z u
  push_cast at a g
  have wt : H.wt (L:ZMod p) = 0 := by
    have r := congrArg (Int.cast (R:=ZMod p)) rep
    push_cast at r
    simp only [H,vec,W.wt]
    linear_combination a + (L:ZMod p)*r
  have det : H.a^2+H.b^2 ≠ 0 := by
    intro e
    unfold W.wt at wt
    rw [e,zero_add] at wt
    exact mul_ne_zero l g wt
  have un : H.a ≠ 0 := by
    change -u ≠ 0
    intro e
    rw [neg_eq_zero.mp e,zero_pow (by decide)] at a
    exact mul_ne_zero (neg_ne_zero.mpr l) h a.symm
  obtain ⟨q,w,e⟩ := eigen pr t.bounds.2.2 (by omega) lo hi H un det wt
  obtain ⟨r,er⟩ := rotate pr l u e w
  rw [← rep]
  exact ⟨r,by rw [er];exact t⟩

end Pollock.Switch
