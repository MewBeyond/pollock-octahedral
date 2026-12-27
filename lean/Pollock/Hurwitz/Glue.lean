module

public import Pollock.Hurwitz.Places

/-! Assemble the local splittings and target matrices in one ring.
    No choice of a prime-to-k determinant factor changes a vertex. -/
@[expose] public section
noncomputable section
namespace Pollock.Hurwitz.Chart
open Orbit.Split
variable (c : Chart)

abbrev Z (i : c.P) := ZMod (i.val ^ c.e i)

def crt : ZMod (c.k^2) ≃+* ∀ i : c.P, c.Z i :=
  ZMod.equivPi _ (pow_ne_zero 2 c.pos.ne')

def atPrime (i : c.P) : ZMod (c.k^2) →+* c.Z i :=
  (Pi.evalRingHom c.Z i).comp c.crt.toRingHom

theorem assemble (a : ∀ i : c.P, c.Z i) (i : c.P) :
    c.atPrime i (c.crt.symm a) = a i :=
  congrFun (c.crt.apply_symm_apply a) i

theorem test {x y : ZMod (c.k^2)} (h : ∀ i : c.P, c.atPrime i x = c.atPrime i y) :
    x = y := c.crt.injective (funext h)

variable (D : Base)

def split : Data (ZMod (c.k^2)) where
  a := c.crt.symm (fun i => c.res i (D (c.place i)).a)
  b := c.crt.symm (fun i => c.res i (D (c.place i)).b)
  t := c.crt.symm (fun i => c.res i (D (c.place i)).t)
  relation := by
    apply c.test
    intro i
    rw [map_add,map_pow,map_pow,c.assemble,c.assemble,map_neg,map_one]
    exact (reduce (c.res i) (D (c.place i))).relation
  half := by
    apply c.test
    intro i
    rw [map_mul,map_ofNat,c.assemble,map_one]
    exact (reduce (c.res i) (D (c.place i))).half

theorem split_spec (i : c.P) :
    reduce (c.atPrime i) (c.split D) = reduce (c.res i) (D (c.place i)) := by
  simp [reduce,split,c.assemble]

def matrix : M (ZMod (c.k^2)) :=
  Matrix.of fun r s => c.crt.symm (fun i => c.res i (c.A (c.place i) r s))

theorem matrix_spec (i : c.P) :
    (c.atPrime i).mapMatrix c.matrix = (c.res i).mapMatrix (c.A (c.place i)) := by
  ext r s
  exact c.assemble _ i

theorem det : c.matrix.det = (c.k:ZMod (c.k^2)) := by
  apply c.test
  intro i
  rw [RingHom.map_det,c.matrix_spec,← RingHom.map_det,c.determinant,map_natCast,map_natCast]

def system : Vertex := ⟨c.k,c.pos,c.odd,c.split D,c.matrix,c.det⟩

theorem residue {x : H} (hx : (c.system D).ideal x) (i : c.P) :
    ∃ Y : M (c.Z i), (c.res i).mapMatrix (image (D (c.place i)) x) =
      (c.res i).mapMatrix (c.A (c.place i)) * Y := by
  obtain ⟨B,hB⟩ := hx
  change M (ZMod (c.k^2)) at B
  change image (c.split D) x = c.matrix * B at hB
  refine ⟨(c.atPrime i).mapMatrix B,?_⟩
  rw [change_ring,← c.split_spec,← change_ring,hB,map_mul,c.matrix_spec]

end Pollock.Hurwitz.Chart
