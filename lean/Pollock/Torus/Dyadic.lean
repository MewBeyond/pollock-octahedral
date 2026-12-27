module

public import Pollock.Torus.Inertia

/-! The Euler roots and all power sums follow from a fixed-space model.
    The zero root denotes the absence of a standard Euler factor. -/
@[expose] public section
noncomputable section
namespace Pollock

def DyadicType.stdRoot : DyadicType → ℝ
  | .steinberg => 1/Real.sqrt 2
  | .tame => 0

def DyadicType.adjRoot : DyadicType → ℝ
  | .steinberg => 1/2
  | .tame => -1

namespace Torus.Inertia
open Matrix

def Std (w : V → Prop) (F : M) (r : ℝ) :=
  (r = 0 ∧ ∀ x, w x → x = 0) ∨ (∃ x, x ≠ 0 ∧ w x ∧ F *ᵥ x = (r:ℂ) • x)

def Adj (w : M → Prop) (F : M) (r : ℝ) :=
  ∃ T, T*F ≠ 0 ∧ T.trace = 0 ∧ w T ∧ F*T = (r:ℂ) • (T*F)

/-- Matrix equations for the two local parameters supplied by transfer. -/
def Transfer (τ : DyadicType) (r s : ℝ) : Prop :=
  match τ with
  | .steinberg =>
    let F := frob ↑((1:ℝ)/Real.sqrt 2)
    Std (fun x => N *ᵥ x = 0) F r ∧ Adj (fun T => T*N = N*T) F s
  | .tame =>
    ∃ z a b : ℂ, z^3 = 1 ∧ z ≠ 1 ∧ a*b ≠ 0 ∧
      Std (fun x => inertia z *ᵥ x = x) (exchange a b) r ∧
      Adj (fun T => T*inertia z = inertia z*T) (exchange a b) s

theorem evaluate {τ : DyadicType} {r s : ℝ} (h : Transfer τ r s) :
    r = τ.stdRoot ∧ s = τ.adjRoot := by
  cases τ
  · obtain ⟨x,T,ht,hs,hN,t⟩ := h
    constructor
    · rcases x with ⟨_,e⟩|⟨v,hv,hk,a⟩
      · have q := e ![1,0] ((std_kernel _).mpr rfl)
        have z := congrFun q 0
        simp at z
      · exact Complex.ofReal_injective (smul_left_injective ℂ hv
          (a.symm.trans (std_frob hk _)))
    · have u := smul_left_injective ℂ ht
        (t.symm.trans (special_action ⟨hs,hN⟩ _))
      apply Complex.ofReal_injective
      simpa [DyadicType.adjRoot] using u
  · obtain ⟨z,a,b,hz,hz',_,x,T,ht,hs,hN,t⟩ := h
    constructor
    · rcases x with ⟨rfl,_⟩|⟨v,hv,hk,_⟩
      · rfl
      · exact (hv (no_std hz hz' hk)).elim
    · have u := smul_left_injective ℂ ht
        (t.symm.trans (tame_action hz hz' ⟨hs,hN⟩ a b))
      apply Complex.ofReal_injective
      simpa [DyadicType.adjRoot] using u

end Torus.Inertia

/-- Raw coefficients at two. The standard root sum follows the half-trace
    convention of the standard central-value inequalities. -/
def DyadicTrace (τ : DyadicType) (c : ℕ → ℕ → ℝ) (adj : ℕ → ℝ) : Prop :=
  ∃ r s, Torus.Inertia.Transfer τ r s ∧
    ∀ k, 0 < k → 2*c 2 k = r^k ∧ adj (2^k) = s^k

namespace DyadicTrace
variable {τ : DyadicType} {c : ℕ → ℕ → ℝ} {adj : ℕ → ℝ}

theorem values (h : DyadicTrace τ c adj) (k : ℕ) (hk : 0 < k) :
    2*c 2 k = τ.stdRoot^k ∧ adj (2^k) = τ.adjRoot^k := by
  obtain ⟨r,s,t,u⟩ := h
  obtain ⟨rfl,rfl⟩ := Torus.Inertia.evaluate t
  exact u k hk

theorem bound (h : DyadicTrace τ c adj) (k : ℕ) (hk : 0 < k) :
    c 2 k ≤ 1/(2*Real.sqrt (↑(2^k:ℕ):ℝ)) := by
  have z := (h.values k hk).1
  have eq : Real.sqrt (↑(2^k:ℕ):ℝ) = (Real.sqrt 2)^k := by
    push_cast
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt 2 ^ k by positivity),
      ← pow_mul,mul_comm k, pow_mul,Real.sq_sqrt (by norm_num)]
  cases τ
  · rw [DyadicType.stdRoot,div_pow,one_pow] at z
    rw [eq,show 1/(2*Real.sqrt 2^k) = 1/(Real.sqrt 2^k)/2 by ring]
    linarith
  · rw [DyadicType.stdRoot,zero_pow hk.ne'] at z
    exact le_trans (by linarith : c 2 k ≤ 0) (by positivity)

theorem special (h : DyadicTrace .steinberg c adj) (k : ℕ) (hk : 0 < k) :
    adj (2^k) = 1/(↑(2^k:ℕ):ℝ) := by
  simpa [DyadicType.adjRoot,div_pow] using (h.values k hk).2

theorem tame (h : DyadicTrace .tame c adj) (k : ℕ) (hk : 0 < k) :
    c 2 k = 0 ∧ adj (2^k) = if k%2 = 1 then -1 else 1 := by
  obtain ⟨x,y⟩ := h.values k hk
  rw [DyadicType.stdRoot,zero_pow hk.ne'] at x
  refine ⟨by linarith,?_⟩
  rw [y,DyadicType.adjRoot,neg_one_pow_eq_pow_mod_two]
  split
  · rename_i v
    rw [v,pow_one]
  · rename_i v
    rw [show k%2=0 by omega,pow_zero]

end DyadicTrace
end Pollock
