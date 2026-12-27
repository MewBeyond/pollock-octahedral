module

public import Pollock.Circuit.Integral

/-! Exact normalization at an index-p² sublattice. The determinant and
    the ordinary and edge conditions force the full range k | 2A. -/
@[expose] public section
noncomputable section
namespace Pollock.Circuit
open Hurwitz Edges Orbit.Split Orbit.Index

variable {A : ℕ} {v : Place} {q : Element} {D : Base} {t : Tuples A}

abbrev Idx (v : Place) := Orbit.Index (v.p^2)
def basis {v : Place} (i : Idx v) := i.matrix ℤ_[v.p]

theorem basis_det (i : Idx v) : (basis i).det = (v.p:ℤ_[v.p])^2 := by
  rw [basis,determinant,Nat.cast_pow]

def ordinaryAt (D : Base) (A : ℕ) (v : Place) (q : Element) :=
  ∀ w : Place, w.p ≠ v.p → ¬w.p ∣ A → Columns.related (mat D q w) 1

def matchesAt (D : Base) (t : Tuples A) (v : Place) (q : Element) (i : Idx v) :=
  ordinaryAt D A v q ∧ byEdges D t q ∧ hom (v := v) (mat D q v) (basis i)

theorem limit_edge {p : ℕ} (ha : A ∣ 3705) (h : away p q) (he : byEdges D t q)
    (w : Place) (hn : w.p ≠ p) (hd : w.p ∣ A) : ¬ w.p*w.p ∣ size q := by
  obtain ⟨l,hp⟩ := active ha he w hd
  rcases hp with ⟨a,_⟩|⟨a,_⟩
  · have u := (Columns.at_base (regular_away w _ h hn)).mp a
    exact fun g => (Edges.unit _ _ _).mp u (dvd_of_mul_right_dvd g)
  have u := ((Columns.factor _ (regular_away w _ h hn) l).mp a).1
  rw [mat,image_det] at u
  exact ((Edges.simple w _).mp u).2

theorem allowed_size (ha : A ∣ 3705) (h : away v.p q) (eo : ordinaryAt D A v q)
    (he : byEdges D t q) {Y : Idx v} (hY : sameBasis (v := v) (mat D q v) (basis Y)) :
    correctSize A v.p q := by
  obtain ⟨k,ek,hk⟩ := simple_part v D (basis_det Y) hY
  have dk : k ∣ size q := ⟨_,ek⟩
  have h₁ (w : Place) (d : w.p ∣ k) : w.p ≠ v.p ∧ w.p ∣ A := by
    have ne : w.p ≠ v.p := fun e => hk (e ▸ d)
    refine ⟨ne,?_⟩
    by_contra nd
    have u := (Columns.at_base (regular_away w D h ne)).mp (eo w ne nd)
    exact (Edges.unit D q w).mp u (d.trans dk)
  have hs : Squarefree k := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r pr e
    rcases pr.eq_two_or_odd with rfl|odd
    · have nv : 2 ≠ v.p := by have := v.odd;omega
      exact h 2 pr nv (two_content (e.trans dk))
    let w : Place := ⟨r,pr,odd⟩
    obtain ⟨ne,d⟩ := h₁ w (dvd_of_mul_right_dvd e)
    exact limit_edge ha h he w ne d (e.trans dk)
  refine ⟨k,prime_test hs ?_,ek⟩
  intro r pr d
  rcases pr.eq_two_or_odd with rfl|odd
  · exact dvd_mul_right ..
  exact dvd_mul_of_dvd_right (h₁ ⟨r,pr,odd⟩ d).2 _

theorem ordinary_rest (hn : correctSize A v.p q) (D : Base) : ordinaryAt D A v q := by
  obtain ⟨k,hk,e⟩ := hn
  intro w ne h
  have n : ¬w.p ∣ size q := by
    rw [e]
    intro d
    rcases w.prime.dvd_mul.mp d with g|g
    · have a := (w.prime.dvd_mul.mp (g.trans hk)).resolve_right h
      have b := (Nat.prime_dvd_prime_iff_eq w.prime Nat.prime_two).mp a
      have := w.odd
      omega
    exact ne ((Nat.prime_dvd_prime_iff_eq w.prime v.prime).mp (w.prime.dvd_of_dvd_pow g))
  exact ⟨1,mat D q w,one_ne_zero,(Edges.unit _ _ _).mpr n,by rw [one_mul,one_smul]⟩

theorem prescribed (hp : v.p.Coprime (2*A)) (hn : correctSize A v.p q) (D : Base) :
    ∃! i : Idx v, hom (v := v) (mat D q v) (basis i) := by
  obtain ⟨k,hk,e⟩ := hn
  have f : IsUnit (k:ℤ_[v.p]) := Lattice.unit_of_residue (by
    rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
    exact v.prime.coprime_iff_not_dvd.mp (hp.of_dvd_right hk))
  have hd : (mat D q v).det = (v.p:ℤ_[v.p])^2 * (k:ℤ_[v.p]) := by
    rw [mat,image_det,e,Nat.cast_mul,Nat.cast_pow,mul_comm]
  have hnz : (v.p:ℤ_[v.p])^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr v.prime.ne_zero)
  have eq (i : Idx v) : hom (v := v) (mat D q v) (basis i) ↔
      sameBasis (v := v) (mat D q v) (basis i) :=
    hom_basis hnz f isUnit_one hd (by rw [basis_det,mul_one])
  simp_rw [eq]
  exact Orbit.Hermite.cosets _ f.unit hd

end Pollock.Circuit
