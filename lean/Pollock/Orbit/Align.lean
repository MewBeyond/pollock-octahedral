module

public import Pollock.Orbit.Targets

/-! Construct the finite change of basis used for an embedded torus.
    It is the identity away from the marked places. The sign of the
    target vector can be chosen to avoid an isotropic bisector. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit.Alignment
open Pollock.Lattice

section
variable {R : Type*} [CommRing R]

def plus (u v : V R) : V R := ⟨u.x+v.x,u.y+v.y,u.z+v.z⟩

theorem opposite_norm (u : V R) : sqn (scale (-1) u) = sqn u := by
  simp [sqn,scale]

theorem bisect {u v : V R} (h : sqn u = sqn v) :
    turn 0 (plus u v) u = scale (nrd 0 (plus u v)) v := by
  simp only [sqn] at h
  apply extV <;> simp only [turn,scale,nrd,plus,sqn,dot]
  · linear_combination (u.x+v.x)*h
  · linear_combination (u.y+v.y)*h
  · linear_combination (u.z+v.z)*h

theorem choose_sign [IsDomain R] [CharZero R] {u v : V R}
    (h : sqn u = sqn v) (hn : sqn v ≠ 0) :
    nrd 0 (plus u v) ≠ 0 ∨ nrd 0 (plus (scale (-1) u) v) ≠ 0 := by
  have e : nrd 0 (plus u v) + nrd 0 (plus (scale (-1) u) v) = 4*sqn v := by
    simp only [nrd,plus,scale,sqn] at *
    linear_combination 2*h
  by_contra! hh
  rw [hh.1,hh.2,zero_add] at e
  exact mul_ne_zero (by norm_num) hn e.symm

end

variable {p m N : ℕ} [Fact p.Prime]

theorem signed {u v : V ℤ_[p]} (h : sqn u = sqn v) (hn : sqn v ≠ 0) (hl : Local m u) :
    ∃ y : V ℤ_[p], sqn y = sqn v ∧ Local m y ∧ nrd 0 (plus y v) ≠ 0 := by
  rcases choose_sign h hn with a|a
  · exact ⟨u,h,hl,a⟩
  refine ⟨scale (-1) u,(opposite_norm _).trans h,?_,a⟩
  intro hd
  obtain ⟨c,hc⟩ := hl hd
  refine ⟨-c,?_⟩
  have e : modp (scale (-1) u) = scale (-1) (modp u) := by
    apply extV <;> simp [modp,scale]
  rw [e,hc,scales,neg_one_mul]

structure Turn (p : ℕ) [Fact p.Prime] where
  a : ℤ_[p]
  w : V ℤ_[p]
  nz : nrd a w ≠ 0

def Turn.act (r : Turn p) : Equiv.Perm (V ℚ_[p]) :=
  rotation (r.a:ℚ_[p]) (raiseV r.w) (by rw [← raise_norm,PadicInt.coe_ne_zero]; exact r.nz)

theorem send {y v : V ℤ_[p]} (h : sqn y = sqn v) (nz : nrd 0 (plus y v) ≠ 0) :
    (Turn.act ⟨0,plus y v,nz⟩) (raiseV y) = raiseV v := by
  change scale _ (turn _ _ _) = _
  rw [← raise_turn,← raise_norm,bisect h,raise_scale,scales,
    inv_mul_cancel₀ (PadicInt.coe_ne_zero.mpr nz),scaling_one]

theorem exists_turn (hm : m ∣ 7410) (hp : p ∣ m) (hd : m ∣ N) (hn : 0 < N)
    {ξ : V ℤ} (hξ : sqn ξ = N) :
    ∃ (r : Turn p) (y : V ℤ_[p]), Local m y ∧ r.act (raiseV y) = over ξ := by
  let v : V ℤ_[p] := over ξ
  have e : sqn v = N := by
    simpa [v,sqn,over] using congrArg (Int.cast (R := ℤ_[p])) hξ
  have hf : PadicInt.toZMod (sqn v) = 0 := by
    rw [e,map_natCast,ZMod.natCast_eq_zero_iff]
    exact hp.trans hd
  obtain ⟨u,h,hl⟩ := target hm hp v hf
  obtain ⟨y,hy,yL,nz⟩ := signed h (by rw [e];exact Nat.cast_ne_zero.mpr hn.ne') hl
  exact ⟨⟨0,plus y v,nz⟩,y,yL,(send hy nz).trans (raise_over ξ)⟩

def Possible (ξ : V ℤ) (m p : ℕ) [Fact p.Prime] :=
  ∃ (r : Turn p) (y : V ℤ_[p]), Local m y ∧ r.act (raiseV y) = over ξ

def align (ξ : V ℤ) (m : ℕ) : Action := by
  classical
  exact ⟨fun p => if h : p ∣ m ∧ Possible ξ m p then h.2.choose.act else 1⟩

theorem away (ξ : V ℤ) (h : ¬ p ∣ m) : (align ξ m).run p = 1 := by
  simp [align,h]

theorem aligned (hm : m ∣ 7410) (hd : m ∣ N) (hn : 0 < N)
    {ξ : V ℤ} (hξ : sqn ξ = N) : Aligned (align ξ m) ξ m := by
  intro p _
  by_cases hp : p ∣ m
  · have h : p ∣ m ∧ Possible ξ m p := ⟨hp,exists_turn hm hp hd hn hξ⟩
    simpa only [align,dite_eq_left h] using h.2.choose_spec
  exact ⟨over ξ,fun ht => False.elim (hp ht),by rw [away ξ hp,Equiv.Perm.one_apply,raise_over]⟩

end Pollock.Orbit.Alignment
