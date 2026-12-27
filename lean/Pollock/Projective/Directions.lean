module

public import Pollock.Projective.Charts

/-! Rational and geometric points at infinity. A linear phase with
    coefficients in the prime field can be regular only at a rational
    direction. Count the poles over an algebraic closure. -/
@[expose] public section
noncomputable section
namespace Pollock.Projective
open Finset

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]

theorem six (hp : 5 ≤ p) : (6:ZMod p) ≠ 0 := by
  have h₂ : (2:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h₃ : (3:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  rw [show (6:ZMod p)=2*3 by ring]
  exact mul_ne_zero h₂ h₃

theorem six_ext (hp : 5 ≤ p) (i : ZMod p →+* K) : (6:K) ≠ 0 := by
  have e : i (6:ZMod p) ≠ 0 := by
    intro c
    exact six hp (i.injective (c.trans (map_zero i).symm))
  simpa only [map_ofNat] using e

theorem geometric [DecidableEq K] [IsAlgClosed K] (h : (6:K) ≠ 0) (c : Bool) :
    ∃ S : Finset K, S.card = degree c ∧ ∀ t : K, t ∈ S ↔ top c t = 0 := by
  obtain ⟨a,b,ab,ha,hb,f⟩ := roots h
  cases c
  · refine ⟨{-1,a,b},?_,fun t => ?_⟩
    · rw [card_insert_of_notMem (by simp [Ne.symm ha,Ne.symm hb]),card_pair ab]
      rfl
    simp only [mem_insert,mem_singleton,three_roots,f]
  · exact ⟨{a,b},card_pair ab,fun t => by simp [f]⟩

def infinity (p l : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.filter fun t => top (decide (p ∣ l)) t = 0

def regular (l : ℕ) (z w : ZMod p) := (infinity p l).filter fun t => z+w*t=0
def poles (l : ℕ) (z w : ZMod p) := degree (decide (p ∣ l)) - (regular l z w).card

theorem infinity_le (l : ℕ) : (infinity p l).card ≤ 3 := by
  let q := univ.filter fun t : ZMod p => top true t = 0
  have hq : q.card ≤ 2 := by
    rcases q.eq_empty_or_nonempty with e|⟨a,ha⟩
    · simp [e]
    suffices q ⊆ {a,1-a} from (card_le_card this).trans card_le_two
    intro t ht
    have x := (mem_filter.mp ht).2
    have y := (mem_filter.mp ha).2
    simp only [top,ite_true] at x y
    have f : (t-a)*(t+a-1) = 0 := by linear_combination x - y
    rw [mem_insert,mem_singleton]
    rcases mul_eq_zero.mp f with e|e
    · exact Or.inl (sub_eq_zero.mp e)
    right
    linear_combination e
  by_cases h : p ∣ l
  · have e : infinity p l = q := by simp [infinity,q,h]
    rw [e]
    omega
  have e : infinity p l = insert (-1) q := by
    ext t
    simp [infinity,q,h,three_roots]
  rw [e]
  exact (card_insert_le _ _).trans (Nat.succ_le_succ hq)

theorem regular_le (l : ℕ) {z w : ZMod p} (hne : ¬ (z=0 ∧ w=0)) :
    (regular l z w).card ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => ?_
  have ea := (mem_filter.mp ha).2
  have eb := (mem_filter.mp hb).2
  have hw : w ≠ 0 := fun e => hne ⟨by simpa [e] using ea,e⟩
  exact mul_left_cancel₀ hw (by linear_combination ea-eb)

theorem poles_pos (l : ℕ) {z w : ZMod p} (hne : ¬ (z=0 ∧ w=0)) :
    1 ≤ poles l z w := by
  have := regular_le l hne
  unfold poles degree
  split <;> omega

theorem descent (i : ZMod p →+* K) {z w : ZMod p} (hne : ¬ (z=0 ∧ w=0))
    {t : K} (e : i z + i w*t = 0) : ∃ a : ZMod p, i a = t := by
  have hw : i w ≠ 0 := by
    intro h
    have hz : i z = 0 := by simpa [h] using e
    exact hne ⟨(map_eq_zero_iff i i.injective).mp hz,(map_eq_zero_iff i i.injective).mp h⟩
  refine ⟨-z/w,?_⟩
  rw [map_div₀,map_neg,div_eq_iff hw]
  linear_combination -e

theorem top_map (i : ZMod p →+* K) (c : Bool) (a : ZMod p) :
    top c (i a) = i (top c a) := by cases c <;> simp [top]

theorem regular_count [DecidableEq K] (l : ℕ) (i : ZMod p →+* K)
    {z w : ZMod p} (hne : ¬ (z=0 ∧ w=0)) {S : Finset K}
    (test : ∀ t : K, t ∈ S ↔ top (decide (p ∣ l)) t = 0) :
    #{t ∈ S | i z+i w*t=0} = (regular l z w).card := by
  symm
  refine card_bij (fun t _ => i t) ?_ (fun _ _ _ _ h => i.injective h) ?_
  · intro a h
    obtain ⟨ha,he⟩ := mem_filter.mp h
    rw [mem_filter,test,top_map,← map_mul,← map_add,(mem_filter.mp ha).2,he,map_zero]
    exact ⟨rfl,rfl⟩
  intro t ht
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  obtain ⟨a,rfl⟩ := descent i hne he
  refine ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩,rfl⟩
  · rw [test,top_map,map_eq_zero_iff i i.injective] at ht
    exact ht
  rw [← map_mul,← map_add,map_eq_zero_iff i i.injective] at he
  exact he

/-- Every extension sees the same pole degree. At any remaining
    direction the phase is a unit times U times a regular expression. -/
def Geometry (l : ℕ) (z w : ZMod p) : Prop :=
  1 ≤ poles l z w ∧
  ∀ {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K] (i : ZMod p →+* K),
  ∃ S : Finset K, S.card = degree (decide (p ∣ l)) ∧
    (∀ t : K, t ∈ S ↔ top (decide (p ∣ l)) t = 0) ∧
    #{t ∈ S | i z+i w*t ≠ 0} = poles l z w ∧
    #{t ∈ S | i z+i w*t = 0} = (regular l z w).card ∧
    ∀ s ∈ S, slope (decide (p ∣ l)) s s ≠ 0 ∧
      (i z+i w*s = 0 → ∀ t u : K, chart (decide (p ∣ l)) (i l) t u = 0 →
        (i z+i w*t)*slope (decide (p ∣ l)) t s =
          -(i w)*u^2*tail (decide (p ∣ l)) (i l) t u)

theorem geometry (hp : 5 ≤ p) (l : ℕ) {z w : ZMod p} (hne : ¬ (z=0 ∧ w=0)) :
    Geometry l z w := by
  refine ⟨poles_pos _ hne,?_⟩
  intro K _ _ _ i
  have h := six_ext hp i
  obtain ⟨S,hs,test⟩ := geometric h (decide (p ∣ l))
  have e := regular_count l i hne test
  refine ⟨S,hs,test,?_,e,fun s hs => ⟨simple ((test s).mp hs) h,
    fun a _ _ b => regular_value ((test s).mp hs) b a⟩⟩
  have f := card_filter_add_card_filter_not (s := S) (fun t => i z+i w*t = 0)
  rw [e,hs] at f
  unfold poles
  exact (Nat.sub_eq_of_eq_add (f.symm.trans (Nat.add_comm _ _))).symm

end Pollock.Projective
