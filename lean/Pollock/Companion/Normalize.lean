module

public import Pollock.Companion.Roots

/-! Unit-square normalization and exact expansion at a simple root.
    This is the algebra behind the three-branch computation. -/
@[expose] public section
namespace Pollock.Companion

variable {A : Type*} [CommRing A]

def direct (U C v W q j X e : A) :=
  -24*v*e+j*(6*X^2+1)-2*U*q-6*X*j^2*W+(2*j^3-4*C*q^3)*W^2

def normalized (U C v i q j L H σ : A) :=
  3*v*L+j*(σ+6*H^2)-6*H*j^2*i+2*j^3*i^2-2*U*q*σ-4*C*q^3*i^2

def atRoot (U C i q w ρ H σ : A) :=
  (w-2*U)*σ + 6*w*(ρ-H)^2 + 6*(q*i)*w^2*(ρ-H) + 2*(q*i)^2*(w^3-2*C)

theorem normalize (U C v W q j X e u : A) :
    u^2*direct U C v W q j X e =
      normalized U C v (W*u) q j (-8*e*u^2) (X*u) (u^2) := by
  unfold direct normalized
  ring

theorem expand_root (U C v i q w L H σ ρ : A) (hv : v*i = 1) (hr : phi L H σ ρ = 0) :
    normalized U C v i q (v*ρ+q*w) L H σ = q*atRoot U C i q w ρ H σ := by
  unfold normalized atRoot
  unfold phi at hr
  linear_combination v*hr +
    (-6*H*v*ρ^2-12*H*q*w*ρ+2*v*ρ^3*(v*i+1)+6*ρ^2*q*w*(v*i+1)+6*ρ*q^2*w^2*i)*hv

theorem division (U C i q w ρ H σ t d : A)
    (ht : w-2*U = 3*t) (hd : w^3-2*C = 3*d) :
    atRoot U C i q w ρ H σ =
      3*(t*σ+2*w*(ρ-H)^2+2*(q*i)*w^2*(ρ-H)+2*(q*i)^2*d) := by
  unfold atRoot
  rw [ht,hd]
  ring

theorem three_division {w U C : ℤ_[3]} (ht : 3 ∣ w-2*U) (hc : 3 ∣ C-U) :
    3 ∣ w^3-2*C := by
  have red (z : ℤ_[3]) : (3:ℤ_[3]) ∣ z ↔ PadicInt.toZMod z = 0 := by
    rw [mod_iff,PadicInt.norm_lt_one_iff_dvd,Nat.cast_ofNat]
  rw [red,map_sub,map_mul,map_ofNat,sub_eq_zero] at ht
  rw [red,map_sub,sub_eq_zero] at hc
  rw [red,map_sub,map_pow,map_mul,map_ofNat,ht,hc,sub_eq_zero]
  exact (by decide : ∀ a : ZMod 3, a^3 = a) _

variable {f : Triple} {v w q j s X e d r p k : ℕ} [Fact p.Prime]

theorem padic_digit {a b : ℕ} (hd : d = p^k)
    (h : (d:ℤ_[p]) ∣ (a:ℤ_[p])-(b:ℤ_[p])) : a ≡ b [MOD d] := by
  subst d
  have w := map_dvd (PadicInt.toZModPow k) h
  rw [map_sub,map_natCast,map_natCast,map_natCast,ZMod.natCast_self,zero_dvd_iff,
    sub_eq_zero] at w
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp w

theorem normalized_digit (hd : d = p^k) (u : ℤ_[p]) (hu : (↑(R*s:ℕ):ℤ_[p])*u = 1)
    (h : (d:ℤ_[p]) ∣ normalized (A:=ℤ_[p]) f.U f.C v (↑(w*s:ℕ)*u) q j
       (-8*e*u^2) (X*u) (u^2) - 12*q*r) :
    left j w s X ≡ right f v w q j s X e + 12*q*((R*s)^2*r) [MOD d] := by
  apply padic_digit hd
  have un : IsUnit u := isUnit_iff_exists_inv'.mpr ⟨_,hu⟩
  apply (un.pow 2).dvd_mul_left.mp
  rw [← normalize] at h
  convert h using 1
  unfold left right direct
  push_cast at hu ⊢
  linear_combination -12*q*r*((R:ℤ_[p])*s*u+1)*hu

theorem root_digit (hq : q = 3^d) (u : ℤ_[3]) (hu : (↑(R*s:ℕ):ℤ_[3])*u = 1)
    (hv : v*w = R) (ρ t : ℤ_[3])
    (hr : phi (-8*e*u^2) (X*u) (u^2) ρ = 0)
    (hj : (j:ℤ_[3]) = v*ρ+q*t)
    (h : (3:ℤ_[3])^(k+1) ∣ atRoot (A:=ℤ_[3]) f.U f.C (↑(w*s:ℕ)*u) q t ρ (X*u) (u^2) - 12*r) :
    left j w s X ≡ right f v w q j s X e + 12*q*((R*s)^2*r) [MOD 3*q*3^k] := by
  apply normalized_digit (p:=3) (k:=d+k+1) (by rw [hq,pow_succ,pow_add];ring) u hu
  have e : (v:ℤ_[3])*(↑(w*s:ℕ)*u) = 1 := by
    rw [← mul_assoc,← Nat.cast_mul,← mul_assoc,hv,hu]
  rw [hj,expand_root _ _ _ _ _ _ _ _ _ _ e hr,mul_comm 12 (q:ℤ_[3]),mul_assoc (q:ℤ_[3]) 12,← mul_sub]
  rw [show (3*q*3^k:ℕ) = q*3^(k+1) by ring,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_dvd_mul dvd_rfl h

end Pollock.Companion
