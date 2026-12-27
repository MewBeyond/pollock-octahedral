module

public import Pollock.Companion.Scale

/-! Corner bounds transfer to every real point in the certified cell. -/
@[expose] public section
noncomputable section
namespace Pollock.Companion

variable {f : Triple} {n v w q j s X e y z u : ℕ} {α : ℝ}

theorem Box.w_pos (h : Box f y z v w q j) : 0 < w := by
  have := h.split
  by_contra! e
  rw [Nat.eq_zero_of_le_zero e,mul_zero] at this
  exact R_pos.ne this

theorem Box.q_pos (h : Box f y z v w q j) : 0 < q :=
  Nat.pos_of_dvd_of_pos h.third (by decide)

def leading (f : Triple) (t u : ℕ) :=
  oct u + 2*(oct (f.a*t)+oct (f.b*t)+oct (f.c*t))

theorem expand (f : Triple) (t u : ℕ) :
    3*leading f t u = 2*u^3+4*f.C*t^3+u+2*f.U*t := by
  unfold leading
  rw [mul_add,triple,mul_left_comm 3 2,mul_add 3,mul_add 3,triple,triple,triple]
  unfold raw Triple.U Triple.C
  ring

theorem mono_cube {x y k : ℝ} (hk : 0 ≤ k) (hx : k ≤ x) (h : x ≤ y) :
    x^3-(x-k)^3 ≤ y^3-(y-k)^3 := by
  have e : 0 ≤ 3*k*(y-x)*(y+x-k) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  linarith only [e]

theorem to_index (a : Input n y z s X e α) (h : Box f y z v w q j) :
    ∃ u : ℕ, X = u + j*w*s ∧ 0 < u ∧ u ≤ 4*R*s := by
  have hs := a.pos
  have d : j*w*s < (y+z)*s := Nat.mul_lt_mul_of_pos_right h.high hs
  have b : (y+z)*s ≤ X := by
    have b : ((y:ℝ)+z)*s ≤ X := by linarith only [a.first.1,a.second.1]
    exact_mod_cast b
  have c : X ≤ (4*R+j*w)*s := by
    have i := Nat.mul_le_mul_right s (show y+1+(z+1) ≤ 4*R+j*w by
      have := h.low;have := a.range.2.1;omega)
    refine le_trans ?_ i
    have c : (X:ℝ) ≤ ((y:ℝ)+1+(z+1:ℝ))*s := by linarith only [a.first.2,a.second.2]
    exact_mod_cast c
  rw [add_mul] at c
  exact ⟨X-j*w*s,by omega,by omega,by omega⟩

theorem lower (a : Input n y z s X e α) (h : Box f y z v w q j)
    (hx : X = u+j*w*s) :
    2*u^3 + 4*f.C*(q*w*s)^3 + 2^47*s^3 ≤ 3*n := by
  have l := h.low
  have r := h.high
  have g : (((y:ℝ)+z+1-j*w)^3+2*f.C*(q*w:ℝ)^3+2^46) ≤ (y:ℝ)^3 := by
    have e := (Nat.cast_le (α := ℝ)).mpr h.lower
    push_cast [Nat.cast_sub (show j*w ≤ y+z+1 by omega)] at e
    norm_num;exact e
  let k := ((j:ℝ)*w-z-1)*s
  have p : 0 ≤ k := by
    have e : (z:ℝ)+1 ≤ (j:ℝ)*w := by exact_mod_cast l
    exact mul_nonneg (by linarith) (by positivity)
  have b : k ≤ (y:ℝ)*s := by
    have e : (j:ℝ)*w < (y:ℝ)+z := by exact_mod_cast r
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have ex : (X:ℝ) = u + (j:ℝ)*w*s := by exact_mod_cast hx
  have c : (u:ℝ) ≤ α-k := by unfold k;linarith only [ex,a.second.2]
  have cp := pow_le_pow_left₀ (Nat.cast_nonneg u) c 3
  have d := mono_cube p b a.first.1
  unfold k at d cp
  have f₁ : 2*(u:ℝ)^3 + 4*f.C*(q*w*(s:ℝ))^3 + 2^47*(s:ℝ)^3 ≤ 3*(n:ℝ) := by
    linarith only [a.cube,d,cp,mul_le_mul_of_nonneg_right g (by positivity : (0:ℝ) ≤ (s:ℝ)^3)]
  exact_mod_cast f₁

theorem upper (a : Input n y z s X e α) (h : Box f y z v w q j)
    (hx : X = u+j*w*s) :
    3*n ≤ 2*u^3 + (4*f.C+12*f.a^3)*(q*w*s)^3 := by
  have l := h.low
  have r := h.high
  have g : ((y:ℝ)+1)^3 ≤ ((y:ℝ)+1+z-j*w)^3+(2*f.C+6*(f.a:ℝ)^3)*(q*w:ℝ)^3 := by
    have e := (Nat.cast_le (α := ℝ)).mpr h.upper
    push_cast [Nat.cast_sub (show j*w ≤ y+1+z by omega)] at e
    exact e
  let k := ((j:ℝ)*w-z)*s
  have p : 0 ≤ k := by
    have e : (z:ℝ)+1 ≤ (j:ℝ)*w := by exact_mod_cast l
    exact mul_nonneg (by linarith) (by positivity)
  have b : k ≤ α := by
    have e : (j:ℝ)*w < (y:ℝ)+z := by exact_mod_cast r
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) a.first.1
  have ex : (X:ℝ) = u + (j:ℝ)*w*s := by exact_mod_cast hx
  have c : α-k ≤ (u:ℝ) := by unfold k;linarith only [ex,a.second.1]
  have cp := pow_le_pow_left₀ (sub_nonneg.mpr b) c 3
  have d := mono_cube p b a.first.2.le
  unfold k at d cp
  have f₁ : 3*(n:ℝ) ≤ 2*(u:ℝ)^3+(4*f.C+12*(f.a:ℝ)^3)*(q*w*(s:ℝ))^3 := by
    linarith only [a.cube,d,cp,mul_le_mul_of_nonneg_right g (by positivity : (0:ℝ) ≤ (s:ℝ)^3)]
  exact_mod_cast f₁

theorem geometry (a : Input n y z s X e α) (h : Box f y z v w q j) :
    ∃ u : ℕ, X = u+j*w*s ∧ 0 < u ∧ leading f (q*w*s) u ≤ n ∧
      n < leading f (q*w*s) u + 4*(q*w*s)*(f.a^3*(q*w*s)^2) := by
  obtain ⟨u,hx,hp,hu⟩ := to_index a h
  have lo := lower a h hx
  have up := upper a h hx
  have mid := expand f (q*w*s) u
  refine ⟨u,hx,hp,?_,?_⟩
  · have fc : f.U ≤ 3*f.c := by
      unfold Triple.U
      have := h.sorted;omega
    have hs := a.pos
    have fs : f.U*(q*w*s) ≤ 3*(4*R)*s := by
      rw [← mul_assoc]
      refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ fc).trans ?_)
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ h.largest
    have c : s ≤ s^3 := by simpa using Nat.pow_le_pow_right hs (by decide : 1 ≤ 3)
    unfold R at hu fs
    linarith only [hu,fs,c,lo,mid]
  · linarith only [hp,up,mid,Nat.zero_le (f.U*(q*w*s))]

end Pollock.Companion
