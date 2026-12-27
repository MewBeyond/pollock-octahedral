module

public import Pollock.Companion.Product

/-! From finite root prefixes to a congruence at three.
    This test uses a signed integer numerator without division. -/
@[expose] public section
namespace Pollock.Companion

section Algebra

variable {A : Type*} [CommRing A]

def symParameter (x y z H : A) := 2*(x*y+y*z+z*x)-6*H^2

def packet (U C v q j x y z σ r : A) :=
  2*(j-v*x)*(j-v*y)*(j-v*z)-2*U*q*σ*v^2-4*C*q^3-12*q*r*v^2

theorem packet_id (U C v i q j x y z σ H L r : A)
    (hv : v*i = 1) (hs : x+y+z = 3*H) (he : σ = symParameter x y z H)
    (ht : 3*L = -2*x*y*z) :
    packet U C v q j x y z σ r =
      v^2*(normalized U C v i q j L H σ - 12*q*r) := by
  unfold packet normalized
  unfold symParameter at he
  linear_combination -2*j^2*v*hs-j*v^2*he-v^3*ht+
    (6*H*j^2*v-2*j^3*(v*i+1)+4*C*q^3*(v*i+1))*hv

end Algebra

namespace Agree

theorem scaled {m : ℕ} {q a b c d : ℤ_[3]} (h : Agree m a b)
    (g : q*3^m ∣ c-d) (hc : q ∣ c) :
    q*3^m ∣ c*a-d*b := by
  rw [show c*a-d*b = c*(a-b)+(c-d)*b by ring]
  exact dvd_add (mul_dvd_mul hc h) (dvd_mul_of_dvd_left g _)

end Agree

section
variable {k b : ℕ} {x y z x' y' z' σ σ' : ℤ_[3]}

theorem packet_agree (U C v j r : ℤ_[3]) (hx : Agree (b+(k+1)) x x')
    (hy : Agree (k+1) y y') (hz : Agree (k+1) z z') (hs : Agree (k+1) σ σ')
    (hj : 3^b ∣ j-v*x') :
    3^b*3^(k+1) ∣ packet U C v (3^b) j x y z σ r -
        packet U C v (3^b) j x' y' z' σ' r := by
  have base : (3:ℤ_[3])^b*3^(k+1) ∣ (j-v*x')-(j-v*x) := by
    rw [← pow_add,show j-v*x'-(j-v*x) = v*(x-x') by ring]
    exact dvd_mul_of_dvd_right hx _
  have yz := ((Agree.refl _ j).sub ((Agree.refl _ v).mul hy)).mul
    ((Agree.refl _ j).sub ((Agree.refl _ v).mul hz))
  have ya : Agree (k+1) ((j-v*y')*(j-v*z')) ((j-v*y)*(j-v*z)) := by
    unfold Agree at yz ⊢
    rw [← neg_sub]
    exact dvd_neg.mpr yz
  have a := ya.scaled (q:=(3:ℤ_[3])^b) (c:=j-v*x') (d:=j-v*x) base hj
  have b' := mul_dvd_mul (dvd_refl ((3:ℤ_[3])^b)) (show (3:ℤ_[3])^(k+1) ∣ σ-σ' from hs)
  unfold packet
  convert dvd_sub (dvd_mul_of_dvd_right a (-2))
    (dvd_mul_of_dvd_right b' (2*U*v^2)) using 1
  ring

end
/-- One division-free test at a ternary leaf. The first root may have
    a longer prefix than the other two. -/
structure Packet (f : Triple) (v q j k r x y z n m l : ℕ) : Prop where
  witness : ∃ b H : ℕ, q = 3^b ∧ b+(k+1) ≤ n ∧ k+1 ≤ m ∧ k+1 ≤ l ∧
    x+y+z = 3*H ∧ (q:ℤ) ∣ (j:ℤ)-v*x ∧
    (q:ℤ)*3^(k+1) ∣
      packet (A:=ℤ) f.U f.C v q j x y z (symParameter (A:=ℤ) x y z H) r

section Roots

structure RootData (L H σ x y z : ℤ_[3]) : Prop where
  sum : x+y+z = 3*H
  coeff : σ = symParameter x y z H
  prod : 3*L = -2*x*y*z

theorem RootData.turn {L H σ x y z : ℤ_[3]} (h : RootData L H σ x y z) :
    RootData L H σ y z x := by
  obtain ⟨a,b,c⟩ := h
  unfold symParameter at b
  constructor
  · linear_combination a
  · unfold symParameter
    linear_combination b
  · linear_combination c

theorem Packet.value {f : Triple} {v q j k r a c d n m l : ℕ}
    {L H σ x y z i : ℤ_[3]} (test : Packet f v q j k r a c d n m l)
    (roots : RootData L H σ x y z) (hv : (v:ℤ_[3])*i = 1)
    (hx : Agree n x a) (hy : Agree m y c) (hz : Agree l z d) :
    (q:ℤ_[3])*3^(k+1) ∣
      normalized (A:=ℤ_[3]) f.U f.C v i q j L H σ - 12*q*r := by
  obtain ⟨⟨b,T,hq,hn,hm,hl,ht,hj,h⟩⟩ := test
  have div := map_dvd (Int.castRingHom ℤ_[3]) h
  have dif := map_dvd (Int.castRingHom ℤ_[3]) hj
  unfold packet symParameter at div
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_natCast] at div dif
  have sum : (a:ℤ_[3])+c+d = 3*T := by exact_mod_cast ht
  have hs := sigma_extra (hx.lower (show k+1 ≤ n by omega)) (hy.lower hm) (hz.lower hl)
    roots.sum sum roots.coeff (show symParameter (A:=ℤ_[3]) a c d T =
      2*((a:ℤ_[3])*c+c*d+d*a)-6*(T:ℤ_[3])^2 from rfl)
  have eq : (q:ℤ_[3]) = 3^b := by rw [hq,Nat.cast_pow,Nat.cast_ofNat]
  rw [eq] at dif
  have tr := packet_agree f.U f.C v j r (hx.lower hn) (hy.lower hm) (hz.lower hl) hs dif
  rw [← eq] at tr
  have val := dvd_add tr (show (q:ℤ_[3])*3^(k+1) ∣
      packet (A:=ℤ_[3]) f.U f.C v q j a c d (symParameter (A:=ℤ_[3]) a c d T) r from div)
  rw [sub_add_cancel] at val
  rw [packet_id _ _ _ _ _ _ _ _ _ _ _ _ _ hv roots.sum roots.coeff roots.prod] at val
  have uv : IsUnit (v:ℤ_[3]) := ⟨⟨_,i,hv,by rw [mul_comm,hv]⟩,rfl⟩
  exact (uv.pow 2).dvd_mul_left.mp val

theorem Packet.digit {f : Triple} {v w q j k r a c d n m l s X e : ℕ}
    {x y z : ℤ_[3]} (test : Packet f v q j k r a c d n m l)
    (u : ℤ_[3]) (hu : (↑(R*s:ℕ):ℤ_[3])*u = 1)
    (hv : v*w = R) (roots : RootData (-8*e*u^2) (X*u) (u^2) x y z)
    (hx : Agree n x a) (hy : Agree m y c) (hz : Agree l z d) :
    left j w s X ≡ right f v w q j s X e + 12*q*((R*s)^2*r) [MOD 3*q*3^k] := by
  have vi : (v:ℤ_[3])*(↑(w*s:ℕ)*u) = 1 := by
    rw [← mul_assoc,← Nat.cast_mul,← mul_assoc,hv,hu]
  obtain ⟨b,T,hq,_⟩ := test.witness
  apply normalized_digit (p:=3) (k:=b+k+1) (by rw [hq,pow_succ,pow_add];ring) u hu
  rw [show (3*q*3^k:ℕ) = q*3^(k+1) by ring,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact test.value roots vi hx hy hz

end Roots

end Pollock.Companion
