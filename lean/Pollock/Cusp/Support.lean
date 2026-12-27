module

public import Pollock.Cusp.Polar

/-! At the level subgroup, only integral primal frequencies survive.
    Probes in the kernel detect every other frequency, even at two. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel.Jacobi

open Matrix ZMod
open scoped Matrix

variable {c : ℕ} {q : Integral}

def castVec (c : ℕ) (x : Triple ℤ) : Residues c := fun i => x i

theorem cast_eval (q : Integral) (x : Triple ℤ) :
    q.eval (castVec c x) = ((q.eval x:ℤ):ZMod c) := by
  simp [Integral.eval,castVec]

theorem cast_linear (v x : Triple ℤ) :
    linear c v (castVec c x) = ((v ⬝ᵥ x:ℤ):ZMod c) := by
  simp [linear,castVec,dotProduct]

variable [NeZero c]

theorem shift_sum (f g : Residues c → ZMod c) (t : Triple ℤ) (b : ZMod c)
    (h : ∀ x, f (castVec c (x+t)) = b+g (castVec c x)) :
    (∑ y, stdAddChar (f y)) = stdAddChar b * ∑ y, stdAddChar (g y) := by
  rw [← Equiv.sum_comp (Equiv.addRight (castVec c t)) (fun y => stdAddChar (f y)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : castVec c (lift y) = y := by funext i; simp [castVec,lift]
  have w : castVec c (lift y+t) = y+castVec c t := by
    funext i
    simp [castVec,lift]
  have u := h (lift y)
  rw [e,w] at u
  change stdAddChar (f (y+castVec c t)) = _
  rw [u,AddChar.map_add_eq_mul]

theorem annihilate (a : ZMod c) {v : Triple ℤ} (hne : q.gauss a (linear c v) ≠ 0)
    {t w : Triple ℤ} (h : q.gram *ᵥ t = (c:ℤ) • w) (h' : (c:ℤ) ∣ q.eval t) :
    (c:ℤ) ∣ v ⬝ᵥ t := by
  let f (y : Residues c) := a*q.eval y + linear c v y
  have e : (stdAddChar ((v ⬝ᵥ t:ℤ):ZMod c)) * q.gauss a (linear c v) = 1*q.gauss a (linear c v) := by
    rw [one_mul]
    symm
    apply shift_sum f f t
    intro x
    unfold f
    rw [cast_eval,cast_eval,cast_linear,cast_linear,q.add,h,smul_dotProduct,smul_eq_mul,
      dotProduct_add]
    push_cast
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h',ZMod.natCast_self]
    ring
  have hz := injective_stdAddChar ((mul_right_cancel₀ hne e).trans
    (AddChar.map_zero_eq_one _).symm)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz

theorem support (g : Genus q) (hc : 29640 ∣ c) (a : ZMod c) {v : Triple ℤ}
    (hne : q.gauss a (linear c v) ≠ 0) : v ∈ Set.range q.gram.mulVec := by
  apply g.in_range
  intro i
  obtain ⟨t,h,h',k⟩ := g.probe c hc i
  obtain ⟨b,hb⟩ := annihilate a hne h h'
  have e := k v
  rw [hb] at e
  have cp : (c:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne c
  exact ⟨b,mul_left_cancel₀ cp (by rw [← e];ring)⟩

theorem complete_square (q : Integral) (a : ZMod c) (d : ℤ) (hd : a*d = 1)
    (v : Triple ℤ) :
    q.gauss a 0 = stdAddChar ((d*q.eval v:ℤ):ZMod c) * q.gauss a (linear c (q.gram *ᵥ v)) := by
  apply shift_sum (fun y => a*q.eval y+(0 : Residues c →+ ZMod c) y)
    (fun y => a*q.eval y+linear c (q.gram *ᵥ v) y) (d • v)
  intro x
  rw [cast_eval,cast_eval,cast_linear,q.add,q.rescale,mulVec_smul,smul_dotProduct,smul_eq_mul]
  simp only [AddMonoidHom.zero_apply,add_zero,Int.cast_add,Int.cast_mul,Int.cast_pow]
  linear_combination ((d:ZMod c)*((q.eval v:ℤ):ZMod c)+
    (((q.gram *ᵥ v) ⬝ᵥ x:ℤ):ZMod c))*hd

end Pollock.Waibel.Jacobi
