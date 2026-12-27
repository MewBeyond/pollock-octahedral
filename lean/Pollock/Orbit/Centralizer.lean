module

public import Pollock.Orbit.Compact

/-! The embedded quadratic algebra acts by rotations fixing the seed.
    At a ramified odd prime each primitive torus element fixes the edge
    or interchanges the endpoints, according to its scalar part. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit.Centralizer
open Pollock.Lattice Alignment

variable {p m N : ℕ} [Fact p.Prime]

theorem parallel {R : Type*} [CommRing R] (a z : R) (v : V R) :
    turn a (scale z v) v = scale (nrd a (scale z v)) v := by
  apply extV <;> simp only [turn,scale,nrd,dot,sqn] <;> ring

theorem fixed (r : Turn p) (v : V ℤ_[p]) (z : ℤ_[p]) (e : r.w = scale z v) :
    r.act (raiseV v) = raiseV v := by
  apply r.apply
  rw [e,parallel]

def Inside (t : Action) (ξ : V ℤ) :=
  ∀ p : ℕ, ∀ [Fact p.Prime], ∃ (r : Turn p) (z : ℤ_[p]),
    t.run p = r.act ∧ r.w = scale z (over ξ)

theorem fixes {t : Action} {ξ : V ℤ} (h : Inside t ξ) : Fixes t ξ := by
  intro p _
  obtain ⟨r,z,e,hz⟩ := h p
  rw [e,← raise_over (p := p)]
  exact fixed r _ z hz

theorem valuation_one (hN : Squarefree N) (hp : p ∣ N) :
    ∃ u : ℤ_[p], IsUnit u ∧ (N:ℤ_[p])=p*u := by
  obtain ⟨n,h⟩ := hp
  have hn : ¬p ∣ n := by
    intro ht
    exact (Fact.out : p.Prime).1 (hN p (by rw [h]; exact mul_dvd_mul (dvd_refl _) ht))
  refine ⟨n,unit_of_residue ?_,by exact_mod_cast h⟩
  rwa [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]

theorem vector_norm {R : Type*} [CommRing R] (a z : R) (v : V R) :
    nrd a (scale z v) = a^2+z^2*sqn v := by
  simp only [nrd,sqn,scale]
  ring

theorem odd_edge (hp : p ∣ m) (r : Turn p) (z : ℤ_[p]) (y : V ℤ_[p])
    (hy : Local m y) (w : r.w = scale z y) (primitive : IsUnit r.a ∨ IsUnit z)
    {u : ℤ_[p]} (hu : IsUnit u) (hn : sqn y = p*u) :
    Edge.Vertex m r ∨ Edge.Switch m r := by
  have eq : nrd r.a r.w = r.a^2 + z^2*(p*u) := by rw [w,vector_norm,hn]
  obtain ⟨c,hc⟩ := hy hp
  have wh : modp r.w = scale (PadicInt.toZMod z*c) (lineVector p) := by
    rw [w,Edge.reduce_scale,hc,scales]
  by_cases h : PadicInt.toZMod r.a = 0
  · have hz : IsUnit z := primitive.resolve_left (fun t => (t.map PadicInt.toZMod).ne_zero h)
    have hd := (reduced_zero _).mp h
    refine Or.inr ⟨hp,hd,⟨_,wh⟩,?_⟩
    obtain ⟨a,ha⟩ := hd
    refine ⟨p*a^2+z^2*u,unit_of_residue ?_,?_⟩
    · rw [map_add,map_mul,map_natCast,ZMod.natCast_self,zero_mul,zero_add]
      exact (((hz.pow 2).mul hu).map PadicInt.toZMod).ne_zero
    rw [eq,ha]
    ring
  refine Or.inl ⟨unit_of_residue ?_,fun _ => ?_⟩
  · rw [eq,map_add,map_mul,map_mul,map_natCast,ZMod.natCast_self,zero_mul,
      mul_zero,add_zero,map_pow]
    exact pow_ne_zero _ h
  rw [wh,parallel]
  exact ⟨_,rfl⟩

theorem line_nonzero {y : Dyadic.W} (hy : inLine 2 (modp y)) (hne : ¬(4:Dyadic.Z) ∣ sqn y) :
    modp y = Dyadic.ray 0 := by
  rcases (Dyadic.line_eq (modp y)).mp hy with h|h
  · have e := (Dyadic.reduce_eq _ _).mp h
    exact False.elim (hne (by simpa [Dyadic.diff,Dyadic.zeroV] using e))
  exact h

theorem two_mark (r : Turn 2) (y : Dyadic.W) (hy : inLine 2 (modp y))
    (hne : ¬(4:Dyadic.Z) ∣ sqn y) (z) (w : r.w = scale z y) : Mark r := by
  obtain ⟨f,h⟩ := Dyadic.rotation_exists r.a r.w r.nz
  have ey : f.val y = y := raise_inj ((r.apply (h y)).symm.trans (fixed r y z w))
  have em := line_nonzero hy hne
  have e := Dyadic.acts f em
  rw [ey,em] at e
  refine ⟨f,?_,h⟩
  exact (Function.LeftInverse.injective Dyadic.label_ray e).symm

theorem four {y : Dyadic.W} (h : Squarefree N) (e : sqn y = (N:Dyadic.Z)) :
    ¬(4:Dyadic.Z) ∣ sqn y := by
  rw [e]
  intro r
  have c : (2:ℕ)^2 ∣ N := Hermite.natural (p := 2) (by norm_num;exact r)
  exact Nat.prime_two.1 (h 2 c)

theorem member (C : Catalogue m) (hm : m ∣ N) (hN : Squarefree N)
    (hp : p = 2 ∨ p ∣ m) (r : Turn p) (z : ℤ_[p]) (y : V ℤ_[p]) (hy : Local m y)
    (w : r.w = scale z y) (primitive : IsUnit r.a ∨ IsUnit z)
    (hn : sqn y = N) : r.act ∈ C.U p := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl|ho
  · exact C.dyadic_in r (fun h => two_mark r y (hy h) (four hN hn) z w)
  have hd := hp.resolve_left (by omega)
  obtain ⟨_,hu,e⟩ := valuation_one hN (hd.trans hm)
  exact C.odd_in p ho r (odd_edge hd r z y hy w primitive hu (hn.trans e))

theorem norm_seed (ξ : V ℤ) (m : ℕ) (v : V ℚ_[p]) :
    sqn ((align ξ m).run p v) = sqn v := by
  classical
  unfold align
  dsimp only
  split
  · exact preserves _ _ _ v
  rfl

theorem matched (hm : m ∣ 7410) (hd : m ∣ N) (hn : 0 < N)
    {ξ : V ℤ} (hξ : sqn ξ = N) (p : ℕ) [Fact p.Prime] :
    ∃ y : V ℤ_[p], Local m y ∧ sqn y = N ∧ (align ξ m).run p (raiseV y) = over ξ := by
  obtain ⟨y,hy,e⟩ := aligned hm hd hn hξ p
  refine ⟨y,hy,?_,e⟩
  have t := norm_seed ξ m (raiseV y)
  rw [e] at t
  have left : sqn (over ξ : V ℚ_[p]) = N := by
    simpa [sqn,over] using congrArg (Int.cast (R := ℚ_[p])) hξ
  rw [left] at t
  apply Subtype.ext
  simpa [sqn,raiseV] using t.symm

end Pollock.Orbit.Centralizer
