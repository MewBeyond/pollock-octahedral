module

public import Pollock.Gram.Basic

/-! Reduction by minimal trace, using swaps and third-column shears only. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
variable {d n : ℤ} {A : G}

theorem least {P : G → Prop} (ex : ∃ A, P A) (f : G → ℤ)
    (h : ∀ A, P A → 0 ≤ f A) : ∃ A, P A ∧ ∀ B, P B → f A ≤ f B := by
  classical
  have e : ∃ k : ℕ, ∃ A, P A ∧ (f A).toNat = k := by
    obtain ⟨A,pa⟩ := ex
    exact ⟨_,A,pa,rfl⟩
  obtain ⟨A,pa,eq⟩ := Nat.find_spec e
  refine ⟨A,pa,?_⟩
  intro B pb
  have := Nat.find_min' e (m := (f B).toNat) ⟨B,pb,rfl⟩
  have := h B pb
  omega

structure Reduced (A : G) : Prop where
  x : 0 < A.x
  xy : A.x ≤ A.y
  yz : A.y ≤ A.z
  u : 2*|A.u| ≤ A.y
  v : 2*|A.v| ≤ A.x
  w : 2*|A.w| ≤ A.x
  sum : A.u*A.v*A.w < 0 → 2*(|A.u|+|A.v|+|A.w|) ≤ A.x + A.y

def Minimal (d n : ℤ) (A : G) : Prop :=
  Good d n A ∧ ∀ B, Good d n B → A.tr ≤ B.tr

theorem reordered (ex : ∃ A, Good d n A) :
    ∃ A, Minimal d n A ∧ A.x ≤ A.y ∧ A.y ≤ A.z := by
  obtain ⟨A0,h0⟩ : ∃ A, Minimal d n A := least ex G.tr (by
    intro A h
    have := h.pos.diag; unfold G.tr; omega)
  obtain ⟨A1,h1⟩ : ∃ A, Minimal d n A ∧ ∀ B, Minimal d n B → A.x ≤ B.x :=
    least ⟨A0,h0⟩ G.x (fun _ h => h.1.pos.diag.1.le)
  obtain ⟨A,⟨m,r⟩,s⟩ := least
    (P := fun A => Minimal d n A ∧ ∀ B, Minimal d n B → A.x ≤ B.x)
    ⟨A1,h1⟩ G.y (fun _ h => h.1.1.pos.diag.2.1.le)
  have h (B : G) (hb : Good d n B) (e : B.tr = A.tr) : Minimal d n B :=
    ⟨hb,fun C hc => e ▸ m.2 C hc⟩
  refine ⟨A,m,r _ (h _ m.1.swap₁ ?_),s _ ⟨h _ m.1.swap₂ ?_,r⟩⟩
  · simp only [G.s₁,G.tr];omega
  · simp only [G.s₂,G.tr];omega

theorem Minimal.shift (h : Minimal d n A) (i j : ℤ) :
    0 ≤ A.x*i^2 + A.y*j^2 + 2*(A.u*j + A.v*i + A.w*i*j) := by
  have e := h.2 _ (h.1.shift i j)
  simp only [G.tr,G.shift,G.q] at e
  linear_combination e

theorem Minimal.reduced (h : Minimal d n A) (xy : A.x ≤ A.y) (yz : A.y ≤ A.z) :
    Reduced A := by
  have s : Minimal d n A.s₂ := ⟨h.1.swap₂,by
    intro B hb
    have e := h.2 B hb
    simp only [G.s₂,G.tr] at *
    omega⟩
  have hu := h.shift 0 1
  have hU := h.shift 0 (-1)
  have hv := h.shift 1 0
  have hV := h.shift (-1) 0
  have hw := s.shift 1 0
  have hW := s.shift (-1) 0
  norm_num [G.s₂] at hu hU hv hV hw hW
  refine ⟨h.1.pos.diag.1,xy,yz,?_,?_,?_,?_⟩
  · rw [abs_eq_max_neg];omega
  · rw [abs_eq_max_neg];omega
  · rw [abs_eq_max_neg];omega
  intro neg
  have e₁ := h.shift 1 1
  have e₂ := h.shift 1 (-1)
  have e₃ := h.shift (-1) 1
  have e₄ := h.shift (-1) (-1)
  norm_num at e₁ e₂ e₃ e₄
  rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg]
  rcases le_total 0 A.u with a|a <;> rcases le_total 0 A.v with b|b <;>
    rcases le_total 0 A.w with c|c
  · exact False.elim (neg.not_ge (mul_nonneg (mul_nonneg a b) c))
  · omega
  · omega
  · exact False.elim (neg.not_ge (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos a b) c))
  · omega
  · exact False.elim (neg.not_ge (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg a b) c))
  · exact False.elim (neg.not_ge (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos a b) c))
  · omega

theorem reduction (ex : ∃ A, Good d n A) : ∃ A, Good d n A ∧ Reduced A := by
  obtain ⟨A,h,x,y⟩ := reordered ex
  exact ⟨A,h.1,h.reduced x y⟩

end Pollock.Gram
