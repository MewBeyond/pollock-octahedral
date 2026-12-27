module

public import Pollock.Companion.Residual
public import Pollock.StrictKernel

/-! An independent reduction using the regular-form strategy.
    This file takes a family of regular forms and a covering as inputs. -/
@[expose] public section
namespace Pollock.Companion

theorem coord {x t a b : ℕ} (hab : a ≤ b) (h : b*x^2 < a^3*t^2) : x < b*t := by
  by_contra! e
  apply h.not_ge
  calc
    _ ≤ b^3*t^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab _)
    _ = b*(b*t)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)

theorem assemble {n u t m : ℕ} {f : Triple} (hn : n = leading f t u + 4*t*m)
    (hu : 0 < u) (h : f.a ≤ f.b ∧ f.b ≤ f.c) (hm : m < f.a^3*t^2)
    (hr : Represents f 1 m ℕ) : Strict.Sum 7 n := by
  obtain ⟨x,y,z,e⟩ := hr
  simp only [Triple.F,Nat.cast_id,one_mul] at e
  have hx : x < f.a*t := coord (le_refl _) (by omega)
  have hy : y < f.b*t := coord h.1 (by omega)
  have hz : z < f.c*t := coord (h.1.trans h.2) (by omega)
  have eq : n = symPair (f.a*t) x + symPair (f.b*t) y + symPair (f.c*t) z + oct u := by
    rw [hn,← e,symIdentity hx.le,symIdentity hy.le,symIdentity hz.le]
    unfold leading
    ring
  let g : Fin 7 → ℕ := ![f.a*t+x,f.a*t-x,f.b*t+y,f.b*t-y,f.c*t+z,f.c*t-z,u]
  refine ⟨g,?_,?_⟩
  · intro i
    fin_cases i
    · exact Nat.add_pos_left (by omega : 0 < f.a*t) x
    · exact Nat.sub_pos_of_lt hx
    · exact Nat.add_pos_left (by omega : 0 < f.b*t) y
    · exact Nat.sub_pos_of_lt hy
    · exact Nat.add_pos_left (by omega : 0 < f.c*t) z
    · exact Nat.sub_pos_of_lt hz
    · exact hu
  · rw [Fin.sum_univ_seven]
    change n = oct (f.a*t+x) + oct (f.a*t-x) + oct (f.b*t+y) + oct (f.b*t-y) +
      oct (f.c*t+z) + oct (f.c*t-z) + oct u
    unfold symPair at eq
    omega

variable {pool : List Triple}

theorem large (jp : Family pool) (C : Cover pool) (n : ℕ) (hn : 2^100 ≤ n) : Strict.Sum 7 n := by
  obtain ⟨y,z,s,X,e,α,a⟩ := inputs hn
  obtain ⟨f,v,w,q,j,r,h,_,hr,hp⟩ := C.full a.range.1 a.range.2.1 a.range.2.2 a.coprime X e
  obtain ⟨u,m,hu,eq,hm,pass⟩ := residual a h hr hp
  exact assemble eq hu h.sorted hm (Passes.represents jp pass)

theorem positive (jp : Family pool) (C : Cover pool) (n : ℕ) (hn : 251 ≤ n) : Strict.Sum 7 n := by
  rcases le_or_gt n kernelLimit with h|h
  · exact kernel_positive n hn h
  · exact large jp C n (le_trans (by decide : 2^100 ≤ kernelLimit) h.le)

theorem exact_exceptions (jp : Family pool) (C : Cover pool) (n : ℕ) (hn : 1 ≤ n) :
    ¬ Strict.Sum 7 n ↔ n ∈ Strict.exceptions :=
  Strict.characterize (u := n) (fun i hi _ => positive jp C i hi) n hn le_rfl

theorem seven (jp : Family pool) (C : Cover pool) (n : ℕ) (_hn : 1 ≤ n) :
    ∃ g : Fin 7 → ℕ, n = ∑ i, oct (g i) :=
  Strict.at_most (u := n) (fun i hi _ => positive jp C i hi) n le_rfl

end Pollock.Companion
