module

public import Pollock.Stabilizer.Congruence
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! At an oriented edge the reduction is conjugation by an upper
    triangular 2 by 2 matrix. Its first diagonal ratio detects every
    prime-to-p subgroup. No classification of finite rotation groups. -/
@[expose] public section
noncomputable section
namespace Pollock.Stabilizer

open Matrix

def traceless {R : Type} [CommRing R] (v : Fin 3 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![v 1,v 0;v 2,-v 1]

def Oriented {R : Type} [Field R] (A : M R) : Prop :=
  ∃ a b d : R, a*d ≠ 0 ∧ ∀ v : Fin 3 → R,
    traceless (A.mulVec v) * !![a,b;0,d] = !![a,b;0,d] * traceless v

theorem Oriented.triangular {R : Type} [Field R] {A : M R} (h : Oriented A) :
    ∃ u : Rˣ, Upper A (u:R) 1 (u⁻¹:Rˣ) := by
  obtain ⟨a,b,d,had,e⟩ := h
  have ha : a ≠ 0 := left_ne_zero_of_mul had
  have hd : d ≠ 0 := right_ne_zero_of_mul had
  have col (v : Fin 3 → R) (i j : Fin 2) := congrArg (fun X : Matrix (Fin 2) (Fin 2) R =>
    X i j) (e v)
  have a10 := col ![1,0,0] 0 0
  have a20 := col ![1,0,0] 1 0
  have a21 := col ![0,1,0] 1 0
  have a00 := col ![1,0,0] 0 1
  have a11 := col ![0,1,0] 0 0
  have a22 := col ![0,0,1] 1 0
  simp [traceless,Matrix.mul_apply,Fin.sum_univ_two,Matrix.mulVec,dotProduct,
    Fin.sum_univ_three,ha] at a10 a20 a21 a00 a11 a22
  refine ⟨Units.mk0 (a/d) (div_ne_zero ha hd),a10,a20,a21,?_,?_,?_⟩
  · change A 0 0 = a/d
    rw [a10,zero_mul,zero_add] at a00
    exact (eq_div_iff hd).mpr a00
  · exact a11
  · rw [Units.val_inv_eq_inv_val,Units.val_mk0,inv_div]
    exact (eq_div_iff ha).mpr a22

structure Flag (G : Type) [Group G] (p : ℕ) [Fact p.Prime] where
  rep : Faithful G p
  action : ∀ g, Oriented (rep.image g)

namespace Flag
variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime] (a : Flag G p)

def unit (g : G) : (ZMod p)ˣ := (a.action g).triangular.choose

theorem upper (g : G) : Upper (a.rep.image g) (a.unit g : ZMod p) 1 ((a.unit g)⁻¹ : (ZMod p)ˣ) :=
  (a.action g).triangular.choose_spec

def character : G →* (ZMod p)ˣ where
  toFun := a.unit
  map_one' := by
    apply Units.ext
    rw [← (a.upper 1).d₀,map_one]
    simp
  map_mul' x y := by
    apply Units.ext
    rw [← (a.upper (x*y)).d₀,map_mul,Units.val_mul,((a.upper x).mul (a.upper y)).d₀]

theorem detect {g : G} {k : ℕ} (hk : ¬p ∣ k) (order : g^k = 1)
    (e : a.character g = 1) : g = 1 := by
  change a.unit g = 1 at e
  have u := a.upper g
  rw [e,inv_one,Units.val_one] at u
  exact a.rep.detect hk order u

theorem injective (h : ¬ p ∣ Nat.card G) : Function.Injective a.character :=
  (injective_iff_map_eq_one _).mpr fun _ => a.detect h pow_card_eq_one'

include a in
theorem divides (h : ¬ p ∣ Nat.card G) : Nat.card G ∣ p-1 := by
  have e := Subgroup.card_dvd_of_injective a.character (a.injective h)
  rw [show Nat.card (ZMod p)ˣ = p-1 by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime Fact.out]] at e
  exact e

include a in
theorem exclude [Finite G] {q : ℕ} (hq : q.Prime) (hp : ¬ p ∣ q) (hn : ¬ q ∣ p-1) :
    ¬ q ∣ Nat.card G := by
  intro hd
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨g,he⟩ := exists_prime_orderOf_dvd_card' q hd
  have eq : g^q = 1 := by rw [← he,pow_orderOf_eq_one]
  have h : orderOf (a.character g) ∣ q := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [← map_pow,eq,map_one])
  rcases hq.eq_one_or_self_of_dvd _ h with h1|h2
  · have r := a.detect hp eq (orderOf_eq_one_iff.mp h1)
    rw [r,orderOf_one] at he
    exact hq.ne_one he.symm
  · have w := orderOf_dvd_natCard (a.character g)
    rw [h2,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime Fact.out] at w
    exact hn w

end Flag
end Pollock.Stabilizer
