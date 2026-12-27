module

public import Pollock.Weights.Traces
public import Pollock.Weights.Orthogonal

/-! Group the rotations by the parity of their primitive norm and
    the image of one dyadic line. Omit a coordinate when a local
    eigenline condition already supplies the exclusion. -/
@[expose] public section
noncomputable section
namespace Pollock.Weights
open Hurwitz Edges Pollock.Dyadic Pollock.Lattice
open scoped Quaternion

abbrev Colors (A : ℕ) (b : Bool) :=
  Fin (if 19 ∣ A then 1 else 2) × Fin (if b = true ∨ 5 ∣ A then 1 else 3)

def omitIf (P : Prop) [Decidable P] {n : ℕ} (u : Fin n) :
    Fin (if P then 1 else n) := if h : P then ⟨0,by simp [h]⟩ else ⟨u,by simp [h]⟩

theorem equal_if {P : Prop} [Decidable P] {n : ℕ} {u v : Fin n}
    (h : omitIf P u = omitIf P v) (hp : ¬P) : u = v := by
  apply Fin.ext
  simpa [omitIf,hp] using congrArg Fin.val h

def color (A : ℕ) (b : Bool) (x : Element) : Colors A b :=
  (omitIf (19 ∣ A) (⟨size x%2,by omega⟩ : Fin 2),
    omitIf (b = true ∨ 5 ∣ A) (act (proj x) 0))

variable {A : ℕ} {b : Bool} {x y z : Element} {D : Base} {t : Tuples A}

theorem even_or_five (ha : A ∣ 3705) (h : admissible A z) (hd : directions D z t)
    (n : proj z ≠ 1) (hz : rat z ≠ 0) (e : proj z = (proj x)⁻¹ * proj y)
    (m : b = true → ∃ i, act (proj z) i = i)
    (c : color A b x = color A b y) : 2 ∣ (tr z).natAbs := by
  by_cases d : 5 ∣ A
  · exact avoids_five ha h hd n d
  by_cases hb : b = true
  · obtain ⟨i,hi⟩ := m hb
    exact fixed_even hz i hi
  have u : act (proj x) 0 = act (proj y) 0 :=
    equal_if (congrArg Prod.snd c) (not_or.mpr ⟨hb,d⟩)
  apply fixed_even hz 0
  rw [e,map_mul,map_inv,Equiv.Perm.mul_apply,← u,← Equiv.Perm.mul_apply,inv_mul_cancel,
    Equiv.Perm.one_apply]

theorem orthogonal (ha : A ∣ 3705) (h : admissible A z) (hd : directions D z t)
    (n : proj z ≠ 1) (hx : Squarefree (size x)) (hy : Squarefree (size y))
    (hz : rat z ≠ 0) (e : proj z = (proj x)⁻¹ * proj y)
    (m : b = true → ∃ i, act (proj z) i = i)
    (c : color A b x = color A b y) :
    coordinates x ⬝ᵥ coordinates y = 0 := by
  apply perpendicular (primitive_of_squarefree hx).1 (primitive_of_squarefree hy).1 hz e
  by_contra u
  have d := even_or_five ha h hd n hz e m c
  rcases trace_cases ha h u with ⟨k,s|s⟩|⟨k,s⟩|⟨k,s⟩
  · omega
  · exact n (projective_one ⟨k,s⟩)
  · by_cases p : 19 ∣ A
    · exact avoids_nineteen ha h hd n p k s
    have f : size x%2 = size y%2 := congrArg Fin.val (equal_if (congrArg Prod.fst c) p)
    exact no_quarter hx hy hz e f k
  · omega

end Pollock.Weights
