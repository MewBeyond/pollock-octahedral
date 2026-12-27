module

public import Pollock.Companion.Geometry

/-! Integrality of the residual, with its scale and residue. -/
@[expose] public section
namespace Pollock.Companion

variable {f : Triple} {n v w q j r s X e y z u : ℕ} {α : ℝ}

theorem identity (a : Input n y z s X e α) (h : Box f y z v w q j)
    (hx : X = u+j*w*s) :
    w*s*left j w s X + 3*leading f (q*w*s) u =
      w*s*right f v w q j s X e + 3*n := by
  have b := triple X
  rw [a.congruence,hx,← h.split] at b
  rw [hx,expand]
  unfold raw at b
  unfold left right
  linarith only [b]

theorem divide_mod {t k m : ℕ} (ht : 0 < t) (h : k ≡ t*r [MOD t*m]) :
    ∃ b, k = t*b ∧ b ≡ r [MOD m] := by
  have d : k ≡ 0 [MOD t] := (h.of_dvd (dvd_mul_right _ _)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
  obtain ⟨b,eb⟩ := Nat.modEq_zero_iff_dvd.mp d
  rw [eb] at h
  exact ⟨b,eb,Nat.ModEq.mul_left_cancel' ht.ne' h⟩

theorem congruence (a : Input n y z s X e α) (h : Box f y z v w q j)
    (hx : X = u+j*w*s) (he : Residue f v w q j r s X e)
    (lo : leading f (q*w*s) u ≤ n) :
    ∃ m, n = leading f (q*w*s) u + 4*(q*w*s)*m ∧ m ≡ r [MOD modulus] := by
  let b := leading f (q*w*s) u
  let k := n-b
  have hn : n = b+k := (Nat.add_sub_of_le lo).symm
  have eq := identity a h hx
  have eq' : w*s*left j w s X = w*s*right f v w q j s X e + 3*k := by
    change w*s*left j w s X + 3*b = _ at eq
    omega
  unfold Residue at he
  have g := he.mul_left' (w*s)
  rw [eq',mul_add] at g
  have c := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) g
  rw [show w*s*(12*q*modulus) = 3*(4*(q*w*s)*modulus) by ring,
    show w*s*(12*q*r) = 3*(4*(q*w*s)*r) by ring] at c
  have tq := h.q_pos
  have tw := h.w_pos
  have ts := a.pos
  obtain ⟨m,hm,e'⟩ := divide_mod (by positivity)
    (Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) c)
  exact ⟨m,by rw [hm] at hn;exact hn,e'⟩

variable {pool : List Triple}

theorem residual (a : Input n y z s X e α) (h : Box f y z v w q j)
    (he : Residue f v w q j r s X e) (hp : Passes pool f r) :
    ∃ u m, 0 < u ∧ n = leading f (q*w*s) u + 4*(q*w*s)*m ∧
      m < f.a^3*(q*w*s)^2 ∧ Passes pool f m := by
  obtain ⟨u,hx,hu,lo,hi⟩ := geometry a h
  obtain ⟨m,hm,ec⟩ := congruence a h hx he lo
  rw [hm] at hi
  exact ⟨u,m,hu,hm,Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left hi),hp.change ec⟩

end Pollock.Companion
