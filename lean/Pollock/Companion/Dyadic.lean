module

public import Pollock.Companion.Normalize

/-! Effective precision of the dyadic calculation. -/
@[expose] public section
namespace Pollock.Companion

variable {f : Triple} {v w q j s X e l a A d : ℕ}

theorem precision (hd : d ≤ 31) (hv : v = 2^d) (hw : w = 2^(32-d))
    (hl : l ≤ d+1) (ht : l ≤ 33-d) :
    2^l ∣ 2*v ∧ 2^l ∣ 2*w ∧ 2^l ∣ w^2 := by
  rw [hv,hw,← pow_succ',← pow_succ',← pow_mul]
  exact ⟨Nat.pow_dvd_pow 2 hl,Nat.pow_dvd_pow 2 (by omega),Nat.pow_dvd_pow 2 (by omega)⟩

theorem shifted (hj : 2 ∣ j) (hp : 2^l ∣ 2*v ∧ 2^l ∣ 2*w ∧ 2^l ∣ w^2)
    (hx : 6*X^2+1 ≡ A [MOD 2*2^l])
    (hf : j*A ≡ 2*f.U*q+12*q*a [MOD 4*2^l]) :
    left j w s X ≡ right f v w q j s X e + 12*q*a [MOD 4*2^l] := by
  obtain ⟨i,hi⟩ := hj
  obtain ⟨⟨c,hc⟩,⟨t,ht⟩,⟨u,hu⟩⟩ := hp
  have h1 : j*(6*X^2+1) ≡ j*A [MOD 4*2^l] := by
    rw [hi,mul_comm 2 i,mul_assoc,mul_assoc i 2]
    apply Nat.ModEq.mul_left
    rw [show 4*2^l = 2*(2*2^l) by ring]
    exact hx.mul_left' 2
  have h2 : 2*j^3*(w*s)^2 ≡ 0 [MOD 4*2^l] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨4*i^3*s^2*u,by rw [hi,mul_pow w s,hu];ring⟩
  have h3 : 24*v*e ≡ 0 [MOD 4*2^l] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨3*e*c,by linear_combination 12*e*hc⟩
  have h4 : 6*X*j^2*(w*s) ≡ 0 [MOD 4*2^l] := by
    rw [hi]
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨3*X*i^2*s*t,by linear_combination 12*X*i^2*s*ht⟩
  have h5 : 4*f.C*q^3*(w*s)^2 ≡ 0 [MOD 4*2^l] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨f.C*q^3*s^2*u,by rw [mul_pow w s,hu];ring⟩
  have lft := h1.add h2
  have rht := (((h3.add_right (2*f.U*q)).add h4).add h5).add_right (12*q*a)
  simp only [zero_add,add_zero] at lft rht
  exact (lft.trans hf).trans rht.symm

/-- Testing the derivative at depth j+1 works at each coarser depth. -/
theorem classes (X J l : ℕ) (hl : l ≤ J) :
    6*X^2+1 ≡ (6*(X%(2*2^J))^2+1)%(2*2^J) [MOD 2*2^l] := by
  have e := ((Nat.mod_modEq X (2*2^J)).pow 2).mul_left 6
  exact ((Nat.mod_modEq _ _).trans (e.add_right 1)).symm.of_dvd
    (Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 2 hl))

end Pollock.Companion
