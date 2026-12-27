module

public import Pollock.Hundred

/-! Exact multiplicities and the complete list of seven-term exceptions for six. -/
@[expose] public section
noncomputable section
namespace Pollock

open Counter

attribute [local irreducible] Counter.holes

theorem block_spread (b j : ℕ) : Blocks.block b 0 0 (j+1) = spread b j := by
  induction j with
  | zero => simp [Blocks.block,spread]
  | succ j ih =>
    rw [Blocks.block,ih,zero_add,spread]

theorem table_exact {w j : ℕ} (h : w ≤ oct (j+1)) (k : ℕ) : Blocks.Exact k w (table j k) := by
  induction k with
  | zero => exact Blocks.root w
  | succ k ih =>
    rw [table,← block_spread]
    exact Blocks.close k w _ (j+1) (by
      simpa only [zero_add] using Blocks.block_exact ih (Blocks.empty k w) (j+1))
      (Nat.ble_eq.mpr h)

def twelve : Finset ℕ := {17,35,55,61,73,79,80,200,206,213,225,309}

theorem six_hundred : Covers 6 310 100000000 := by
  have e := certify 26 6 310 11270 (by decide +kernel)
  intro n hn hu
  by_cases h : n ≤ 11579
  · exact e n hn (by omega)
  exact (five_hundred n (by omega) hu).pad

theorem six_omissions : holes 6 100000001 = twelve := by
  have e : ∀ i : Fin 310, ((table 8 6).testBit i.val ≠ true ↔ i.val ∈ twelve) := by
    decide +kernel
  have bound : ∀ n ∈ twelve, n ≤ 309 := by decide +kernel
  ext n
  rw [holes_iff]
  by_cases h : n < 310
  · rw [← table_exact (w := 310) (j := 8) (by decide) 6 n h]
    exact and_iff_right (by omega : n < 100000001) |>.trans (e ⟨n,h⟩)
  · have hf : n ∉ twelve := fun he => h (Nat.lt_add_one_of_le (bound n he))
    simp only [hf,iff_false,not_and,not_not]
    exact fun hn => six_hundred n (by omega) (by omega)

theorem seven_omissions : holes 7 100000001 = ∅ := by
  ext n
  simp only [holes_iff,Finset.notMem_empty,iff_false,not_and,not_not]
  exact fun h => seven_kernel n (Nat.zero_le _) (by omega)

noncomputable def needs (k : ℕ) := holes (k-1) 100000001 \ holes k 100000001

theorem needs_iff {n k : ℕ} : n ∈ needs k ↔
    n ≤ 100000000 ∧ Rep k n ∧ ¬ Rep (k-1) n := by
  simp only [needs,Finset.mem_sdiff,holes_iff,Nat.lt_succ_iff]
  tauto

theorem exactly_seven : needs 7 = twelve ∧ (needs 7).card = 12 ∧
    IsGreatest (↑(needs 7) : Set ℕ) 309 := by
  have e : needs 7 = twelve := by
    change holes 6 100000001 \ holes 7 100000001 = _
    rw [seven_omissions,six_omissions,Finset.sdiff_empty]
  rw [e]
  refine ⟨rfl,by decide +kernel,by decide +kernel,?_⟩
  have h : ∀ n ∈ twelve, n ≤ 309 := by decide +kernel
  exact fun n hn => h n hn

theorem exactly_six : (needs 6).card = 168 ∧ IsGreatest (↑(needs 6) : Set ℕ) 11579 := by
  have sub : holes 6 100000001 ⊆ holes 5 100000001 := by
    intro n hn
    obtain ⟨e,h⟩ := holes_iff.mp hn
    exact holes_iff.mpr ⟨e,fun he => h he.pad⟩
  constructor
  · change (holes 5 100000001 \ holes 6 100000001).card = _
    have c : (holes 5 100000001).card = 180 := row5.1
    have d : (holes 6 100000001).card = 12 := by rw [six_omissions]; decide +kernel
    rw [Finset.card_sdiff_of_subset sub,c,d]
  refine ⟨needs_iff.mpr ⟨by decide,six_hundred 11579 (by decide) (by decide),row5.2.1⟩,?_⟩
  intro n hn
  have e : n ∈ needs 6 := hn
  obtain ⟨h,_,g⟩ := (needs_iff (k := 6)).mp e
  change n ≤ 11579
  by_contra! he
  exact g (five_hundred n (by omega) h)

end Pollock
