module

public import Pollock.Orbit.Edge
public import Pollock.Torus.Model

/-! Transfer the geometric local description of a compact subgroup to
    the lattice conditions used in the rational support calculation. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Pollock.Lattice Alignment

variable {p m : ℕ} [Fact p.Prime]

theorem Alignment.Turn.apply {x y : V ℤ_[p]} (r : Turn p)
    (e : scale (nrd r.a r.w) y = turn r.a r.w x) : r.act (raiseV x) = raiseV y := by
  change scale _ (turn _ _ _) = _
  rw [← raise_norm,← raise_turn,← e,raise_scale,scales,
    inv_mul_cancel₀ (PadicInt.coe_ne_zero.mpr r.nz),scaling_one]

theorem Alignment.Turn.linear (r : Turn p) (c : ℚ_[p]) (x : V ℚ_[p]) :
    r.act (scale c x) = scale c (r.act x) :=
  homogeneous _ _ _ _ _

def Mark (r : Turn 2) : Prop :=
  ∃ f : Dyadic.rotations, Dyadic.marked f ∧
    ∀ x, scale (nrd r.a r.w) (f.val x) = turn r.a r.w x

theorem preserve_two {r : Turn 2} (h : 2 ∣ m → Mark r) (x : Dyadic.W) (hx : Local m x) :
    ∃ y, Local m y ∧ r.act (raiseV x) = raiseV y := by
  by_cases hp : 2 ∣ m
  · obtain ⟨f,hf,e⟩ := h hp
    refine ⟨f.val x,fun _ => ?_,r.apply (e _)⟩
    have g := local_line (p := 2) (by decide)
    exact (g _).mp (Dyadic.preserves f hf x ((g _).mpr (hx hp)))
  obtain ⟨y,hy⟩ := Dyadic.integral r.a r.w x r.nz
  exact ⟨y,fun hv => False.elim (hp hv),r.apply hy⟩

structure Catalogue (m : ℕ) where
  U (p : ℕ) [Fact p.Prime] : Subgroup (Equiv.Perm (V ℚ_[p]))
  odd (p : ℕ) [Fact p.Prime] : p%2=1 → ∀ u ∈ U p,
    ∃ r : Turn p, u=r.act ∧ (Edge.Vertex m r ∨ Edge.Switch m r)
  dyadic : ∀ u ∈ U 2, ∃ r : Turn 2, u=r.act ∧ (2 ∣ m → Mark r)
  odd_in (p : ℕ) [Fact p.Prime] : p%2=1 → ∀ r : Turn p,
    Edge.Vertex m r ∨ Edge.Switch m r → r.act ∈ U p
  dyadic_in : ∀ r : Turn 2, (2 ∣ m → Mark r) → r.act ∈ U 2

namespace Catalogue
variable (C : Catalogue m)

theorem linear (p : ℕ) [Fact p.Prime] (u) (hu : u ∈ C.U p)
    (c : ℚ_[p]) (y : V ℚ_[p]) : u (scale c y) = scale c (u y) := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl|ho
  · obtain ⟨r,rfl,_⟩ := C.dyadic u hu
    exact r.linear _ _
  obtain ⟨r,rfl,_⟩ := C.odd p ho u hu
  exact r.linear _ _

theorem lattice (hm : m ∣ 7410) (p : ℕ) [Fact p.Prime] (u) (hu : u ∈ C.U p)
    (x : V ℤ_[p]) (hx : Local m x) :
    ∃ y, Local m y ∧ u (raiseV x) = raiseV y := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl|ho
  · obtain ⟨r,rfl,h⟩ := C.dyadic u hu
    exact preserve_two h x hx
  obtain ⟨r,rfl,h⟩ := C.odd p ho u hu
  obtain ⟨y,hy,e⟩ := Edge.clear hm h x hx
  exact ⟨y,hy,r.apply e⟩

def compact (hm : m ∣ 7410) : Compact m where
  U := C.U
  linear := C.linear
  lattice := C.lattice hm

end Catalogue
end Pollock.Orbit
