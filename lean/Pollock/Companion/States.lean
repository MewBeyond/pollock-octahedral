module

public import Pollock.Companion.Packets

/-! The finite residue space at five, and the three initial prefixes. -/
@[expose] public section
namespace Pollock.Companion

structure Five where
  L : ZMod 5
  H : ZMod 5
  σ : ZMod 5
  square : σ = 1 ∨ σ = 4

def Five.test (F : Five) (f : Triple) (v q j c : ℕ) : Prop :=
  normalized (A:=ZMod 5) f.U f.C v (v:ZMod 5)⁻¹ q j F.L F.H F.σ = 12*q*c

theorem unit_scale {p s : ℕ} [Fact p.Prime] (hp : p ∣ 15) (hs : s.Coprime 15) :
    ∃ u : ℤ_[p], (↑(R*s:ℕ):ℤ_[p])*u = 1 := by
  have hS := (((by decide : R.Coprime 15).mul_left hs).of_dvd_right hp).symm
  have h : IsUnit (↑(R*s:ℕ):ℤ_[p]) := by
    apply Lattice.unit_of_residue
    rw [map_natCast,Ne,ZMod.natCast_eq_zero_iff]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp hS
  exact h.exists_right_inv

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem five_choice {s : ℕ} (hs : s.Coprime 15) (X e : ℕ) :
    ∃ F : Five, ∀ (f : Triple) (v w q j c : ℕ), v*w = R → F.test f v q j c →
      left j w s X ≡ right f v w q j s X e + 12*q*((R*s)^2*c) [MOD 5] := by
  obtain ⟨u,hu⟩ := unit_scale (p:=5) (by decide) hs
  let x := PadicInt.toZMod u
  have unit : IsUnit u := isUnit_of_dvd_one ⟨↑(R*s:ℕ),by rw [mul_comm,hu]⟩
  have state : x^2 = 1 ∨ x^2 = 4 := by
    have check : ∀ t : ZMod 5, t ≠ 0 → t^2 = 1 ∨ t^2 = 4 := by decide
    exact check x (unit.map PadicInt.toZMod).ne_zero
  refine ⟨⟨-8*e*x^2,X*x,x^2,state⟩,?_⟩
  intro f v w q j c hv ht
  apply normalized_digit (p:=5) (k:=1) (by decide) u hu
  have i : (v:ZMod 5)*(↑(w*s:ℕ)*x) = 1 := by
    have vi : (v:ℤ_[5])*(↑(w*s:ℕ)*u) = 1 := by
      rw [← mul_assoc,← Nat.cast_mul,← mul_assoc,hv,hu]
    simpa only [map_mul,map_natCast,map_one,x] using congrArg PadicInt.toZMod vi
  have inv := (mul_eq_one_iff_inv_eq₀ (left_ne_zero_of_mul_eq_one i)).mp i
  rw [← PadicInt.norm_lt_one_iff_dvd,← mod_iff_five,map_sub,sub_eq_zero]
  unfold Five.test normalized at ht
  rw [inv] at ht
  unfold normalized
  simp only [map_add,map_sub,map_pow,map_mul,map_neg,map_natCast,map_ofNat]
  exact ht
where
  mod_iff_five (x : ℤ_[5]) : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
    rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton,PadicInt.norm_lt_one_iff_dvd]

theorem agree_first {a : ℤ_[3]} {t : ℕ} (h : PadicInt.toZMod a = t) :
    Agree 1 a t := by
  unfold Agree
  rw [pow_one,← show (↑(3:ℕ):ℤ_[3]) = 3 by norm_num,
    ← PadicInt.norm_lt_one_iff_dvd,← mod_iff,map_sub,h,map_natCast,sub_self]

theorem three_choice {s : ℕ} (hs : s.Coprime 15) (X e : ℕ) :
    ∃ u x y z : ℤ_[3], (↑(R*s:ℕ):ℤ_[3])*u = 1 ∧
      RootData (-8*e*u^2) (X*u) (u^2) x y z ∧
      Agree 1 x 0 ∧ Agree 1 y 1 ∧ Agree 1 z 2 := by
  obtain ⟨u,hu⟩ := unit_scale (p:=3) (by decide) hs
  have unit : IsUnit u := isUnit_of_dvd_one ⟨↑(R*s:ℕ),by rw [mul_comm,hu]⟩
  obtain ⟨x,y,z,hx,hy,hz,a,b,c⟩ :=
    distinct_roots (-8*e*u^2) (X*u) (u^2) (unit.pow 2) ⟨u,rfl⟩
  have xy : x ≠ y := fun h => (by decide : (0:ZMod 3) ≠ 1)
    (a.symm.trans ((congrArg _ h).trans b))
  have xz : x ≠ z := fun h => (by decide : (0:ZMod 3) ≠ 2)
    (a.symm.trans ((congrArg _ h).trans c))
  have yz : y ≠ z := fun h => (by decide : (1:ZMod 3) ≠ 2)
    (b.symm.trans ((congrArg _ h).trans c))
  obtain ⟨r,p,t⟩ := recover hx hy hz xy xz yz
  refine ⟨u,x,y,z,hu,⟨r,p,t⟩,?_,?_,?_⟩
  · simpa only [Nat.cast_zero] using agree_first (t:=0) (by simpa using a : PadicInt.toZMod x = ↑(0:ℕ))
  · simpa only [Nat.cast_one] using agree_first (t:=1) (by simpa using b : PadicInt.toZMod y = ↑(1:ℕ))
  · simpa only [Nat.cast_ofNat] using agree_first (t:=2) (by simpa using c : PadicInt.toZMod z = ↑(2:ℕ))

theorem next_digit {x : ℤ_[3]} {a k : ℕ} (h : Agree k x a) :
    ∃ i : Fin 3, Agree (k+1) x (↑(a+3^k*i.val:ℕ)) := by
  obtain ⟨d,hd⟩ := h
  let u := PadicInt.toZMod d
  refine ⟨⟨u.val,u.val_lt⟩,?_⟩
  have e : Agree 1 d (u.val:ℤ_[3]) := agree_first (ZMod.natCast_zmod_val u).symm
  unfold Agree at *
  rw [pow_one] at e
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_succ,← sub_sub,hd,← mul_sub]
  exact mul_dvd_mul dvd_rfl e

end Pollock.Companion
