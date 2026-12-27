module

public import Pollock.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Field.Basic

/-! Algebraic checks for the independent prime-modulus proof.
    The field can itself be the algebraic closure of the residue field. -/
@[expose] public section
namespace Pollock.Curve

variable {K : Type*} [Field K]

def C (l x y : K) := 2*x^3 + x + (2*y^3 + y) - 3*l

def D (x y z : K) := 2*x^2 - 2*x*y + 2*y^2 + z^2

def singular (l x y : K) := C l x y = 0 ∧ 6*x^2+1 = 0 ∧ 6*y^2+1 = 0

theorem factor (x y : K) : C 0 x y = (x+y)*D x y 1 := by
  unfold C D
  ring

theorem at_infinity {x y : K} (h : (6 : K) ≠ 0) (hx : 6*x^2 = 0) (hy : 6*y^2 = 0) :
    x = 0 ∧ y = 0 := by
  simpa [h] using And.intro hx hy

theorem conic_smooth {x y z : K} (h : (6 : K) ≠ 0)
    (hx : 4*x-2*y = 0) (hy : 4*y-2*x = 0) (hz : 2*z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have a : 6*x = 0 := by linear_combination 2*hx + hy
  have b : 6*y = 0 := by linear_combination 2*hy + hx
  have c : 6*z = 0 := by linear_combination 3*hz
  exact ⟨(mul_eq_zero.mp a).resolve_left h, (mul_eq_zero.mp b).resolve_left h,
    (mul_eq_zero.mp c).resolve_left h⟩

/-- Four evaluations exclude every graph line except the one at level zero.
    Swapping the two coordinates also excludes vertical lines. -/
theorem graph_line {l a b : K} (h : (6:K) ≠ 0) (ok : ∀ x, C l x (a*x+b) = 0) :
    l = 0 ∧ a = -1 ∧ b = 0 := by
  have h₂ : (2:K) ≠ 0 := fun e => h (by linear_combination 3*e)
  have h₁₂ : (12:K) ≠ 0 := by
    rw [show (12:K) = 2*6 by ring]
    exact mul_ne_zero h₂ h
  have c₀ := ok 0
  have c₁ := ok 1
  have c₂ := ok 2
  have c₃ := ok (-1)
  unfold C at c₀ c₁ c₂ c₃
  have lead : 12*(1+a^3) = 0 := by linear_combination c₂ - 3*c₁ + 3*c₀ - c₃
  have next : 12*(a^2*b) = 0 := by linear_combination c₁ + c₃ - 2*c₀
  have aa := (mul_eq_zero.mp lead).resolve_left h₁₂
  have ha : a ≠ 0 := by intro e; simp [e] at aa
  have hb := (mul_eq_zero.mp ((mul_eq_zero.mp next).resolve_left h₁₂)).resolve_left
    (pow_ne_zero 2 ha)
  subst b
  have hl : 6*l = 0 := by linear_combination -2*c₀
  have he : a + 1 = 0 := by linear_combination c₁ - c₀ - 2*aa
  exact ⟨(mul_eq_zero.mp hl).resolve_left h, eq_neg_of_add_eq_zero_left he, rfl⟩

theorem no_vertical (l b : K) (h : (6:K) ≠ 0) : ¬ ∀ y, C l b y = 0 := by
  intro ok
  have hh : ∀ y, C l y (0*y+b) = 0 := by
    intro y
    simpa [C, add_comm] using ok y
  have := (graph_line h hh).2.1
  simp at this

theorem singular_class {l x y : K} (h : (6:K) ≠ 0) (hl : l ≠ 0) (hs : singular l x y) :
    x = y ∧ 4*x = 9*l ∧ 243*l^2+8 = 0 ∧ 6*x ≠ 0 := by
  obtain ⟨hc,hx,hy⟩ := hs
  unfold C at hc
  have he : 6*((x-y)*(x+y)) = 0 := by linear_combination hx - hy
  have he' : x = y := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h) with h'|h'
    · exact sub_eq_zero.mp h'
    · exfalso
      apply mul_ne_zero h hl
      linear_combination (4*x^2-4*x*y+4*y^2+2)*h' - 2*hc
  subst y
  have hxl : 4*x = 9*l := by linear_combination 3*hc - 2*x*hx
  have hsign : 243*l^2+8 = 0 := by linear_combination 8*hx - 3*(4*x+9*l)*hxl
  have nz : x ≠ 0 := by intro e; simp [e] at hx
  exact ⟨rfl,hxl,hsign,mul_ne_zero h nz⟩

theorem singular_exists {l x : K} (h : (6:K) ≠ 0)
    (he : 4*x = 9*l) (hd : 243*l^2+8 = 0) : singular l x x := by
  have h₂ : (2:K) ≠ 0 := fun e => h (by linear_combination 3*e)
  have h₈ : (8:K) ≠ 0 := by rw [show (8:K) = 2^3 by ring]; exact pow_ne_zero _ h₂
  have hx : 6*x^2+1 = 0 := by
    apply (mul_eq_zero.mp (show 8*(6*x^2+1) = 0 by
      linear_combination hd + 3*(4*x+9*l)*he)).resolve_left h₈
  refine ⟨?_,hx,hx⟩
  unfold C
  apply (mul_eq_zero.mp (show 6*(2*x^3 + x + (2*x^3 + x) - 3*l) = 0 by
    linear_combination 2*he + 4*x*hx)).resolve_left h

theorem node_expansion {l x : K} (hs : singular l x x) (u v : K) :
    C l (x+u) (x+v) = 6*x*(u^2+v^2) + 2*(u^3+v^3) := by
  obtain ⟨hc,hx,_⟩ := hs
  unfold C at *
  linear_combination hc + (u+v)*hx

end Pollock.Curve
