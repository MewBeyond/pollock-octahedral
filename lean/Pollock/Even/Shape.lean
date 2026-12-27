module

public import Pollock.Even.Residual
public import Pollock.Orbit

/-! The residual m = 2 b r. Passing from 2A to A on the three dot
    products changes the discriminant and the mass simultaneously. -/
@[expose] public section
noncomputable section
namespace Pollock.Even
open Pollock.Lattice

def choice (b r : ℕ) := (b = 1 ∧ r%4 = 1) ∨ (b = 2 ∧ r%2 = 1)

theorem choose {m : ℕ} (h : admissible m) : ∃ b r, choice b r ∧ m = 2*b*r := by
  rcases h with h|h
  · exact ⟨1,m/2,Or.inl ⟨rfl,by omega⟩,by omega⟩
  · exact ⟨2,m/4,Or.inr ⟨rfl,by omega⟩,by omega⟩

theorem choice.odd {b r : ℕ} (h : choice b r) : r%2 = 1 := by unfold choice at h; omega
theorem choice.pos {b r : ℕ} (h : choice b r) : 0 < b := by unfold choice at h; omega

variable {r b : ℕ}

theorem ramified (q : Shape r) (h : choice b r) :
    (b = 1 ∧ q.A*q.t%4 = 1) ∨ (b = 2 ∧ q.A*q.t%2 = 1) := by
  have e := q.level
  have f := q.split
  have u : q.g%4*(q.A%4)%4 = 1 := by rw [← Nat.mul_mod,e]
  have v : q.g%4*(q.t%4)%4*((q.s%4)^2%4)%4 = r%4 := by
    rw [← Nat.pow_mod,← Nat.mul_mod q.g q.t,← Nat.mul_mod,f]
  have key : ∀ a g t s : Fin 4, g.val*a.val%4 = 1 →
      g.val*t.val%4*(s.val^2%4)%4 = 1 → a.val*t.val%4 = 1 := by decide +kernel
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · left
    refine ⟨rfl,?_⟩
    rw [Nat.mul_mod]
    exact key ⟨q.A%4,by omega⟩ ⟨q.g%4,by omega⟩ ⟨q.t%4,by omega⟩ ⟨q.s%4,by omega⟩ u (v.trans h)
  · right
    have key' : ∀ a g t s : Fin 4, g.val*a.val%4 = 1 →
        g.val*t.val%4*(s.val^2%4)%4%2 = 1 → a.val*t.val%4%2 = 1 := by decide +kernel
    refine ⟨rfl,?_⟩
    have w := key' ⟨q.A%4,by omega⟩ ⟨q.g%4,by omega⟩ ⟨q.t%4,by omega⟩ ⟨q.s%4,by omega⟩ u
      (by rw [v]; omega)
    change (q.A%4*(q.t%4)%4)%2 = 1 at w
    rw [← Nat.mul_mod] at w
    omega

def disc (b : ℕ) (q : Shape r) : ℕ := 4*b*q.A*q.t

theorem disc_pos (q : Shape r) (h : choice b r) : 0 < disc b q := by
  have := h.pos
  have := q.ap
  have := q.tp
  unfold disc
  positivity

theorem floor_bound (q : Shape r) (h : choice b r) (hm : 9*10^21 ≤ 2*b*r) :
    43 + 2*L q.A ≤ L (disc b q) + 2*L q.s := by
  have l := lowLog (x := (9*10^21)*2) (y := 3705) (k := 43) (n := 1)
    (by decide) (by decide) (by decide +kernel)
  rw [Lmul (by decide) (by decide)] at l
  have ap := q.ap
  have tp := q.tp
  have sp := q.sp
  have bp := h.pos
  have rp : 0 < r := by have := h.odd; omega
  have a := Lmono (by decide) hm
  have he := L_identity q
  unfold Delta at he
  unfold disc
  rw [Lmul (by positivity) tp,Lmul (by positivity) ap,
    show 4*b = 2*(2*b) by ring, Lmul (by decide) (by positivity),Lmul (by decide) bp]
  rw [Lmul (by positivity) tp,Lmul (by decide) ap,show 8 = 2^3 by decide,Lpow] at he
  rw [Lmul (by positivity) rp,Lmul (by decide) bp] at a
  push_cast at he l
  change 43 ≤ 1*(L (9*10^21)+L 2-L 3705) at l
  linarith only [l,a,he]

def witness (b : ℕ) (q : Shape r) : Prop := ∃ v : V ℤ,
  sqn v = (b:ℤ)*q.A*q.t*(q.s:ℤ)^2 ∧
  (q.A:ℤ) ∣ di v ∧ (q.A:ℤ) ∣ dj v ∧ (q.A:ℤ) ∣ dk v

theorem integral {q : Shape r} (h : Orbit.Entry (b*q.A*q.t) q.A q.s) : witness b q := by
  obtain ⟨v,e,d⟩ := Orbit.integral h
  push_cast at e
  exact ⟨v,e,d⟩

theorem witness_form {q : Shape r} (h : witness b q) : ByForm (2*b*r) := by
  obtain ⟨v,hn,⟨x,ex⟩,⟨y,ey⟩,⟨z,ez⟩⟩ := h
  have h₁ : (q.g : ℤ)*q.A = 3705 := by exact_mod_cast q.level
  have h₂ : (q.g : ℤ)*q.t*(q.s:ℤ)^2 = r := by exact_mod_cast q.split
  have hd := dual_norm v
  rw [hn,ex,ey,ez] at hd
  have hA : 0 < (q.A:ℤ) := by exact_mod_cast q.ap
  have e : 2*(b:ℤ)*r = 15*x^2+19*y^2+26*z^2 := by
    apply mul_left_cancel₀ (by positivity : (q.A:ℤ)^2 ≠ 0)
    rw [← h₂]
    linear_combination -hd + 2*b*q.A*q.t*(q.s:ℤ)^2*h₁
  refine ⟨x.natAbs,y.natAbs,z.natAbs,?_⟩
  unfold ternary
  apply Int.ofNat_inj.mp
  push_cast
  simpa only [sq_abs] using e

end Pollock.Even
