module

public import Pollock.Stabilizer.Congruence

/-! Orthogonality and the marked parity vector make the reduction at two
    an involution or the identity. The full marked stabilizer is a 2-group. -/
@[expose] public section
noncomputable section
namespace Pollock.Stabilizer

open Matrix

def line : Fin 3 → ZMod 2 := ![1,1,0]

set_option maxHeartbeats 1700000 in
theorem orthogonal (A : M (ZMod 2)) (orth : Aᵀ*A = 1)
    (fixed : A.mulVec line = line) : A^2 = 1 := by
  let H : ∀ a b c d e f g h i : ZMod 2,
      let B : M (ZMod 2) := !![a,b,c;d,e,f;g,h,i]
      Bᵀ*B = 1 → B.mulVec line = line → B^2 = 1 := by decide +kernel
  have eq : !![A 0 0,A 0 1,A 0 2; A 1 0,A 1 1,A 1 2; A 2 0,A 2 1,A 2 2] = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have e := H (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2)
  dsimp only at e
  rw [eq] at e
  exact e orth fixed

structure Parity (G : Type) [Group G] where
  rep : Faithful G 2
  orth : ∀ g, (rep.image g)ᵀ * rep.image g = 1
  fixed : ∀ g, (rep.image g).mulVec line = line

variable {G : Type} [Group G]

theorem Parity.prime (a : Parity G) {q : ℕ} (hq : q.Prime) {g : G}
    (order : orderOf g = q) : q = 2 := by
  by_contra ne
  have h : ¬ 2 ∣ q := fun e => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp e).symm
  have hg : g^q = 1 := by rw [← order,pow_orderOf_eq_one]
  have e : g^2 = 1 := by
    apply a.rep.detect h
    · rw [← pow_mul,mul_comm,pow_mul,hg,one_pow]
    rw [map_pow,orthogonal _ (a.orth g) (a.fixed g)]
    exact Upper.one
  have d := orderOf_dvd_iff_pow_eq_one.mpr e
  rw [order] at d
  exact ne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d)

theorem Parity.group [Finite G] (a : Parity G) : IsPGroup 2 G := by
  apply IsPGroup.of_card
  apply Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne'
  intro q hq hd
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨g,he⟩ := exists_prime_orderOf_dvd_card' q hd
  exact a.prime hq he

end Pollock.Stabilizer
