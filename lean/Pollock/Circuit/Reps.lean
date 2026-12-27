module

public import Pollock.Circuit.Coordinates

/-! Both signs of each representative and a unique odd or twice odd
    norm index. The scalar P is a common prescribed factor of the norms. -/
@[expose] public section
noncomputable section
namespace Pollock.Circuit
open Hurwitz Edges Pollock.Moment.Paths

variable {A P : ℕ} {D : Base} {t : Tuples A}

def correctSize (A P : ℕ) (q : Element) := ∃ k, k ∣ 2*A ∧ size q = k*P^2

abbrev Candidates (D : Base) (t : Tuples A) (P : ℕ) :=
  {q // byEdges D t q ∧ correctSize A P q}

abbrev Sum (D : Base) (t : Tuples A) (P : ℕ) :=
  Σ k : ↥(divisors A), Normed D t P k.val ⊕ Normed D t P (2*k.val)

def pack : Sum D t P → Candidates D t P
  | ⟨k,.inl q⟩ => ⟨q.val,q.property.2,k.val,dvd_mul_of_dvd_right (odd_spec k).2 _,q.property.1⟩
  | ⟨k,.inr q⟩ => ⟨q.val,q.property.2,2*k.val,mul_dvd_mul_left _ (odd_spec k).2,q.property.1⟩

theorem pack_injective (hp : 0 < P) : Function.Injective (pack (D := D) (t := t) (P := P)) := by
  have z : P^2 ≠ 0 := by positivity
  rintro ⟨i,x|x⟩ ⟨j,y|y⟩ e <;>
    have g : x.val = y.val := congrArg Subtype.val e <;>
    have h := mul_right_cancel₀ z
      (x.property.1.symm.trans ((congrArg Hurwitz.size g).trans y.property.1))
  · obtain rfl : i = j := Subtype.ext h
    obtain rfl := Subtype.ext g
    rfl
  · exact (odd_ne i j h).elim
  · exact (odd_ne j i h.symm).elim
  obtain rfl : i = j := Subtype.ext (by omega)
  obtain rfl := Subtype.ext g
  rfl

theorem pack_surjective (ha : A ∣ 3705) :
    Function.Surjective (pack (D := D) (t := t) (P := P)) := by
  rintro ⟨x,e,k,hk,h⟩
  have mem (m : ℕ) (a : m ∣ A) : m ∈ divisors A :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((Even.listed _).mpr (a.trans ha)),a⟩
  by_cases d : 2 ∣ k
  · obtain ⟨u,rfl⟩ := d
    have a := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hk
    exact ⟨⟨⟨u,mem _ a⟩,.inr ⟨x,h,e⟩⟩,rfl⟩
  have a := (Nat.prime_two.coprime_iff_not_dvd.mpr d).symm.dvd_of_dvd_mul_left hk
  exact ⟨⟨⟨k,mem _ a⟩,.inl ⟨x,h,e⟩⟩,rfl⟩

def enumerate (ha : A ∣ 3705) (hp : P.Coprime (2*A)) (pp : 0 < P)
    (a : allLines t (aligned D)) : Candidates D t P ≃ Reps A P := by
  refine (Equiv.ofBijective (pack (D := D) (t := t) (P := P))
    ⟨pack_injective pp,pack_surjective ha⟩).symm.trans ?_
  refine Equiv.sigmaCongrRight (fun k => ?_)
  have h := (odd_spec k).2
  exact Equiv.sumCongr (coordinates ha hp (dvd_mul_of_dvd_right h 2) a)
    (coordinates ha hp (mul_dvd_mul_left 2 h) a)

theorem signed_unique (ha : A ∣ 3705) (pp : 0 < P) {x y : Element}
    (hx : correctSize A P x) (hy : correctSize A P y) (h : proj x = proj y) :
    x = y ∨ x = opposite y := by
  obtain ⟨m,hm,em⟩ := hx
  obtain ⟨n,hn,en⟩ := hy
  have a := Squarefree.squarefree_of_dvd hm (squarefree_level ha)
  have b := Squarefree.squarefree_of_dvd hn (squarefree_level ha)
  have h₁ := mt (size_zero x).mpr (by rw [em];exact mul_ne_zero a.ne_zero (by positivity))
  have h₂ := mt (size_zero y).mpr (by rw [en];exact mul_ne_zero b.ne_zero (by positivity))
  obtain ⟨r,_,hr⟩ := (proj_eq h₁ h₂).mp h
  have h : (m:ℚ) = r^2*n := by
    have e : (size x:ℚ) = r^2*size y := by rw [rat_size,rat_size,hr,Quaternion.normSq_smul]
    rw [em,en] at e
    push_cast at e
    exact mul_right_cancel₀ (by positivity : (P:ℚ)^2 ≠ 0) (by rw [mul_assoc];exact e)
  rcases squarefree_ratio a b h with rfl|e
  · exact .inl (rat_injective (by rw [hr,one_smul]))
  exact .inr (rat_injective (by
    rw [opposite,rat_sub,rat_scalar,Int.cast_zero,zero_sub,hr,e,neg_one_smul]))

end Pollock.Circuit
