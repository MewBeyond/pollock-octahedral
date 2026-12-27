module

public import Pollock.Circuit.Divisors
public import Pollock.Moment.Counts

/-! From the exact rows used for the closed-walk computation to
    integral quaternions of prescribed norm, in both directions. -/
@[expose] public section
noncomputable section
namespace Pollock.Circuit
open Hurwitz Edges Pollock.Lattice Pollock.Moment.Paths

variable {A P k : ℕ} {q : Element}

def off (v : V ℤ) : Triple := (v.x,v.y,v.z)

theorem vector_coords (t : ℤ) (v : V ℤ) : fits t (off v) ↔ parity t v := by
  simp only [fits,off,parity]
  omega

theorem vector_norm (q : Element) : tr q^2 + sqn (vector q) = 4*(size q:ℤ) := by
  rw [Edges.norm]
  simp only [vector,sqn,sq3]

def integralRows (A P k : ℕ) : Set (ℤ × V ℤ) :=
  {x | integral (k/k.gcd 2) (A.gcd 494*k.gcd 15) (A.gcd 390*k.gcd 19)
    (A.gcd 285*k.gcd 13) (4*k*P*P) x.1 x.2}

theorem point_iff :
    (tr q,vector q) ∈ integralRows A P k ↔ size q = k*P^2 ∧ constraints A k q := by
  change integral _ _ _ _ _ (tr q) (vector q) ↔ _
  have e := (vector_coords (tr q) (vector q)).mp (matched _)
  have h : tr q^2 + sqn (vector q) = ((4*k*P*P:ℕ):ℤ) ↔ size q = k*P^2 := by
    rw [vector_norm,← Int.ofNat_inj]
    push_cast
    constructor <;> intro w <;> linarith
  unfold Moment.Paths.integral constraints
  rw [h]
  tauto

variable {D : Base} {t : Tuples A}

abbrev Normed (D : Base) (t : Tuples A) (P k : ℕ) :=
  {q : Element // size q = k*P^2 ∧ byEdges D t q}

theorem good_iff (ha : A ∣ 3705) (hp : P.Coprime (2*A)) (hk : k ∣ 2*A)
    (atEdge : allLines t (aligned D)) (q : Element) :
    (tr q,vector q) ∈ integralRows A P k ↔ size q = k*P^2 ∧ byEdges D t q := by
  rw [point_iff,all_checks ha hk]
  refine and_congr_right fun e => ?_
  exact (tuple_test (Scale.mk ha hk hp e) atEdge).symm

def coordinates (ha : A ∣ 3705) (hp : P.Coprime (2*A)) (hk : k ∣ 2*A)
    (atEdge : allLines t (aligned D)) : Normed D t P k ≃ PointSet A P k := by
  let f : Normed D t P k → PointSet A P k := fun q =>
    ⟨(tr q.val,vector q.val),(good_iff ha hp hk atEdge _).mpr q.property⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ e
    have a : (tr x,vector x) = (tr y,vector y) := congrArg Subtype.val e
    apply Subtype.ext
    exact unique_coordinates (Prod.mk.inj a).1
      (congrArg off (Prod.mk.inj a).2)
  · rintro ⟨⟨r,w⟩,h⟩
    have p : parity r w := h.2.2.2.2.2
    let x := Edges.decode r (off w)
    have e : (tr x,vector x) = (r,w) := by
      obtain ⟨a,b⟩ := back ((vector_coords _ _).mpr p)
      exact Prod.ext a (by unfold vector x;rw [b];rfl)
    have a : (tr x,vector x) ∈ integralRows A P k := e.symm ▸ h
    exact ⟨⟨x,(good_iff ha hp hk atEdge x).mp a⟩,Subtype.ext e⟩

end Pollock.Circuit
