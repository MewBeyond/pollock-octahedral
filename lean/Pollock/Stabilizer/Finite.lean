module

public import Pollock.Stabilizer.Dyadic
public import Pollock.Stabilizer.Flag

/-! At 3 choose one of the four neighbors of an ordinary vertex.
    If there is a specified edge one may use either endpoint instead.
    At 5 and 19 only specified edges are needed. -/
@[expose] public section
noncomputable section
namespace Pollock.Stabilizer

open MulAction

local instance five : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance nineteen : Fact (Nat.Prime 19) := ⟨by decide⟩

def Frontier (G : Type) [Group G] (p n : ℕ) [Fact p.Prime] : Prop :=
  ∃ (_ : MulAction G (Fin n)) (x : Fin n), Nonempty (Flag (stabilizer G x) p)

variable {G : Type} [Group G] {n : ℕ}

theorem index_bound [MulAction G (Fin n)] (x : Fin n) : (stabilizer G x).index ≤ n := by
  rw [Subgroup.index_eq_card, ← Nat.card_congr (orbitEquivQuotientStabilizer G x)]
  have a := Nat.card_le_card_of_injective (fun y : orbit G x => (y.val : Fin n)) Subtype.val_injective
  rwa [Nat.card_fin] at a

variable [Finite G]

theorem Frontier.bound {p : ℕ} [Fact p.Prime] (a : Frontier G p n) (even : IsPGroup 2 G)
    (odd : p ≠ 2) (mod4 : ¬ 4 ∣ p-1) : Nat.card G ≤ 2*n := by
  obtain ⟨action,x,⟨flag⟩⟩ := a
  let _ := action
  obtain ⟨k,e⟩ := IsPGroup.iff_card.mp (even.to_subgroup (stabilizer G x))
  have hp : ¬p ∣ Nat.card (stabilizer G x) := by
    rw [e]
    have h : p.Prime := Fact.out
    exact fun d => odd ((Nat.prime_dvd_prime_iff_eq h Nat.prime_two).mp (h.dvd_of_dvd_pow d))
  have size : Nat.card (stabilizer G x) ≤ 2 := by
    have h := flag.divides hp
    rw [e] at h ⊢
    have hk : k < 2 := by
      by_contra! h2
      exact mod4 ((pow_dvd_pow 2 h2).trans h)
    interval_cases k <;> norm_num
  rw [← (stabilizer G x).card_mul_index]
  exact Nat.mul_le_mul size (index_bound x)

theorem Frontier.at_five (a : Frontier G 5 2) : ¬3 ∣ Nat.card G := by
  obtain ⟨action,x,⟨flag⟩⟩ := a
  let _ := action
  have h := flag.exclude Nat.prime_three (by decide) (by decide)
  have lo : 0 < (stabilizer G x).index := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_pos
  have hi := index_bound (G := G) x
  rw [← (stabilizer G x).card_mul_index,Nat.prime_three.dvd_mul]
  exact fun w => w.elim h (by omega)

structure Marking (A : ℕ) (G : Type) [Group G] : Prop where
  parity : Nonempty (Parity G)
  three : Frontier G 3 4
  nineteen : 19 ∣ A → Frontier G 19 2

theorem Marking.order {A : ℕ} (a : Marking A G) :
    Nat.card G ≤ 8 ∧ (19 ∣ A → Nat.card G ≤ 4) := by
  obtain ⟨b⟩ := a.parity
  exact ⟨a.three.bound b.group (by decide) (by decide),
    fun h => (a.nineteen h).bound b.group (by decide) (by decide)⟩

def Marked (A t : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G), Nat.card G = t ∧ Marking A G

theorem Marked.bound {A t : ℕ} (a : Marked A t) :
    t ≤ 8 ∧ (19 ∣ A → t ≤ 4) := by
  obtain ⟨H,grp,fin,rfl,h⟩ := a
  exact h.order

/-- A marked element is chosen fixed whenever the action has a fixed point. -/
def Preferred (G : Type) [Group G] [MulAction G (Fin 3)] (x : Fin 3) : Prop :=
  ∀ y : Fin 3, (∀ g : G, g • y = y) → ∀ g : G, g • x = x

omit [Finite G] in
theorem Preferred.size [MulAction G (Fin 3)] {x : Fin 3} (h : Preferred G x) :
    (stabilizer G x).index = 1 ∨ (stabilizer G x).index = 3 := by
  by_cases fixed : ∀ g : G, g • x = x
  · have full : stabilizer G x = ⊤ := by ext g; simp [mem_stabilizer_iff,fixed g]
    exact Or.inl (by rw [full,Subgroup.index_top])
  right
  have moving := fixed
  push Not at moving
  obtain ⟨a,ha⟩ := moving
  have all : orbit G x = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    by_contra miss
    have ne : ¬ ∀ g : G, g • y = y := fun e => fixed (h y e)
    push Not at ne
    obtain ⟨b,hb⟩ := ne
    have miss' : b • y ∉ orbit G x := by
      intro a
      obtain ⟨g,hg⟩ := mem_orbit_iff.mp a
      exact miss (mem_orbit_iff.mpr ⟨b⁻¹*g,by rw [mul_smul,hg,inv_smul_smul]⟩)
    have m : x ∈ orbit G x := mem_orbit_self _
    have r : a • x ∈ orbit G x := mem_orbit_iff.mpr ⟨a,rfl⟩
    exact (by intros; omega : ∀ i j k l : Fin 3, j ≠ i → l ≠ k → k ≠ i → k ≠ j →
      l ≠ i → l ≠ j → False) x (a • x) y (b • y) ha hb
      (fun e => miss (e.symm ▸ m)) (fun e => miss (e.symm ▸ r))
      (fun e => miss' (e.symm ▸ m)) (fun e => miss' (e.symm ▸ r))
  rw [Subgroup.index_eq_card,← Nat.card_congr (orbitEquivQuotientStabilizer G x),all]
  simp

def Unmarked (A t j : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : MulAction G (Fin 3)) (x : Fin 3),
    Preferred G x ∧ Nat.card (stabilizer G x) = t ∧ (stabilizer G x).index = j ∧
      Marking A (stabilizer G x) ∧ (5 ∣ A → Frontier G 5 2)

theorem Unmarked.bound {A t j : ℕ} (a : Unmarked A t j) :
    (t ≤ 8 ∧ (19 ∣ A → t ≤ 4)) ∧ j ≤ 3 ∧ (5 ∣ A → j = 1) := by
  obtain ⟨H,grp,fin,act,x,prefer,rfl,rfl,m,f⟩ := a
  refine ⟨m.order,index_bound (G := H) x,?_⟩
  intro ha
  rcases prefer.size with h|h
  · exact h
  exfalso
  apply (f ha).at_five
  rw [← (stabilizer H x).card_mul_index,h]
  exact dvd_mul_left _ _

end Pollock.Stabilizer
