module

public import Pollock.Weights.Images

/-! The squared norm class of a quotient of two lifts with
    the same norm parity cannot be twice a rational square. -/
@[expose] public section
noncomputable section
namespace Pollock.Weights
open Hurwitz Edges Pollock.Dyadic Pollock.Lattice
open scoped Quaternion

theorem equal_size {a b : ℕ} {c : ℚ} (ha : Squarefree a) (hb : Squarefree b)
    (e : (b:ℚ) = c^2*a) : b = a := by
  rcases squarefree_ratio hb ha e with rfl|rfl <;> norm_num at e <;> exact e

theorem no_two {a b : ℕ} {c : ℚ} (ha : Squarefree a) (hb : Squarefree b)
    (hp : a%2 = b%2) (e : (b:ℚ) = c^2*(a*2)) : False := by
  by_cases h : 2 ∣ a
  · obtain ⟨n,rfl⟩ := h
    have hn := (Nat.squarefree_mul_iff.mp ha)
    have odd := Nat.prime_two.coprime_iff_not_dvd.mp hn.1
    have eq : b = n := equal_size (c := 2*c) hn.2.2 hb (by push_cast at e;linarith)
    omega
  have hn := Nat.squarefree_mul_iff.mpr
    ⟨Nat.prime_two.coprime_iff_not_dvd.mpr h,by decide +kernel,ha⟩
  have eq : b = 2*a := equal_size (c := c) hn hb (by push_cast;linarith)
  omega

variable {x y z : Element}

theorem lift_factor (hx : rat x ≠ 0) (hy : rat y ≠ 0) (hz : rat z ≠ 0)
    (e : proj z = (proj x)⁻¹ * proj y) :
    ∃ c : ℚ, c ≠ 0 ∧ rat y = c • (rat x * rat z) := by
  rw [← rat_prod]
  apply (proj_eq hy (product_nz hx hz)).mp
  rw [product_eq hx hz,e,mul_inv_cancel_left]

theorem no_quarter (hx : Squarefree (size x)) (hy : Squarefree (size y))
    (hz : rat z ≠ 0) (e : proj z = (proj x)⁻¹ * proj y) (hp : size x%2 = size y%2) :
    size z ≠ 2 := by
  obtain ⟨c,_,d⟩ := lift_factor (primitive_of_squarefree hx).1 (primitive_of_squarefree hy).1 hz e
  intro h
  apply no_two (c := c) hx hy hp
  rw [rat_size,d,Quaternion.normSq_smul,map_mul,← rat_size,← rat_size,h]
  norm_num

end Pollock.Weights
