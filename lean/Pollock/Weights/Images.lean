module

public import Pollock.Weights.Action

/-! The dyadic action descends to the projective quotient and
    respects multiplication. -/
@[expose] public section
noncomputable section
namespace Pollock.Weights
open Hurwitz Edges Pollock.Dyadic Pollock.Lattice
open scoped Quaternion

theorem product_nz {x y : Element} (hx : rat x ≠ 0) (hy : rat y ≠ 0) :
    rat (prod x y) ≠ 0 := by rw [rat_prod];exact mul_ne_zero hx hy

theorem product_eq {x y : Element} (hx : rat x ≠ 0) (hy : rat y ≠ 0) :
    proj (prod x y) = proj x * proj y := by
  rw [proj,dite_eq_right (product_nz hx hy),proj,proj,dite_eq_right hx,dite_eq_right hy,
    ← map_mul]
  exact congrArg _ (Units.ext (rat_prod x y))

theorem scalar_mul (x y : Element) :
    Dyadic.scalar (tr x) (axis x) (tr y) (axis y) = 2*tr (prod x y) := by
  simp only [Dyadic.scalar,tr,axis,vec,prod,dot]
  push_cast
  ring

theorem vector_mul (x y : Element) :
    Dyadic.vector (tr x) (axis x) (tr y) (axis y) = scale (2:Z) (axis (prod x y)) := by
  apply extV <;> simp only [Dyadic.vector,tr,axis,vec,prod,scale] <;> push_cast <;> ring

theorem spin_mul {x y : Element} (hx : rat x ≠ 0) (hy : rat y ≠ 0) :
    spin (prod x y) (product_nz hx hy) = spin x hx * spin y hy := by
  have t : Plays (Dyadic.scalar (tr x) (axis x) (tr y) (axis y))
      (Dyadic.vector (tr x) (axis x) (tr y) (axis y)) (spin x hx * spin y hy) := by
    intro a
    exact Dyadic.compose _ _ _ _ _ _ _ (spin_spec y hy a) (spin_spec x hx _)
  apply Plays.unique _ t
  · rw [product_norm]
    exact mul_ne_zero (nz hx) (nz hy)
  · rw [scalar_mul,vector_mul]
    exact (spin_spec _ _).smul 2

def send (g : G) : rotations := spin (has_primitive g).choose (has_primitive g).choose_spec.1.1

theorem send_proj {x : Element} (hx : rat x ≠ 0) : send (proj x) = spin x hx :=
  spin_eq _ _ (has_primitive (proj x)).choose_spec.2

theorem send_mul (g h : G) : send (g*h) = send g * send h := by
  obtain ⟨x,hx,rfl⟩ := has_primitive g
  obtain ⟨y,hy,rfl⟩ := has_primitive h
  rw [← product_eq hx.1 hy.1,send_proj (product_nz hx.1 hy.1),send_proj hx.1,send_proj hy.1,
    spin_mul]

def dyad : G →* rotations where
  toFun := send
  map_one' := mul_right_cancel ((send_mul 1 1).symm.trans (by rw [mul_one,one_mul]))
  map_mul' := send_mul

def act : G →* Equiv.Perm (Fin 3) := Dyadic.action.comp dyad

theorem perm_proj {x : Element} (hx : rat x ≠ 0) :
    act (proj x) = Dyadic.action (spin x hx) := congrArg Dyadic.action (send_proj hx)

end Pollock.Weights
