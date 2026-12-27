module

public import Pollock.Projective.Directions

/-! A disjoint enumeration on the normalization. Delete the singular
    affine point, insert its rational branches, and restore precisely
    those rational points at infinity where the phase is regular. -/
@[expose] public section
noncomputable section
namespace Pollock.Projective
open Finset PrimeBox ZMod

variable {p : ℕ} [Fact p.Prime]

def nodal (p l : ℕ) : Prop := ¬ p ∣ l ∧ 243*(l:ZMod p)^2+8=0
instance (p l : ℕ) : Decidable (nodal p l) := by unfold nodal; infer_instance
def genus (p l : ℕ) : ℕ := if p ∣ l ∨ nodal p l then 0 else 1

def atNode (p l : ℕ) [Fact p.Prime] : ZMod p := 9*(l:ZMod p)/4
def nodePair (p l : ℕ) [Fact p.Prime] : ℕ × ℕ := ((atNode p l).val,(atNode p l).val)
def branches (p : ℕ) [Fact p.Prime] := univ.filter fun s : ZMod p => 1+s^2=0

theorem is_node {l : ℕ} (hp : 5 ≤ p) (h : nodal p l) :
    Curve.singular (l:ZMod p) (atNode p l) (atNode p l) := by
  have h₂ : (2:ZMod p) ≠ 0 := fun e => six hp (by linear_combination 3*e)
  have h₄ : (4:ZMod p) ≠ 0 := by rw [show (4:ZMod p)=2^2 by ring]; exact pow_ne_zero _ h₂
  exact Curve.singular_exists (six hp) (by unfold atNode;field_simp) h.2

theorem node_mem {l : ℕ} (hp : 5 ≤ p) (h : nodal p l) : nodePair p l ∈ fibre p l := by
  classical
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (val_lt _),mem_range.mpr (val_lt _)⟩,
    (nonzero_fibre_iff h.1).mpr ?_⟩
  simpa only [nodePair,natCast_zmod_val] using (is_node hp h).1

theorem branches_card (hp : 5 ≤ p) :
    ((branches p).card:ℤ) = quadraticChar (ZMod p) (-1) + 1 := by
  have e : branches p = {s : ZMod p | s^2 = -1}.toFinset := by
    ext s
    simp [branches,add_eq_zero_iff_eq_neg']
  rw [e]
  exact quadraticChar_card_sqrts (by rw [ringChar_zmod_n];omega) _

theorem ordinary {K : Type*} [Field K] [IsAlgClosed K] (hp : 5 ≤ p) (i : ZMod p →+* K) :
    ∃ a b : K, a ≠ b ∧ ∀ s : K, (1+s^2 = 0 ↔ s = a ∨ s = b) ∧
      (1+s^2 = 0 → 2*s ≠ 0) := by
  have h₂ : (2:K) ≠ 0 := fun e => six_ext hp i (by linear_combination 3*e)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) (show 0 < (2:ℕ) by decide)
  obtain ⟨ne,t⟩ := split_quadratic h₂ a ha (neg_ne_zero.mpr one_ne_zero)
  exact ⟨a,-a,ne,fun s => ⟨by rw [add_eq_zero_iff_eq_neg',t],branch_simple h₂⟩⟩

theorem singular_iff {K : Type} [Field K] {l : ℕ} (hp : 5 ≤ p)
    (hl : ¬ p ∣ l) (i : ZMod p →+* K) (x y : K) :
    Curve.singular (i l) x y ↔ nodal p l ∧ x = i (atNode p l) ∧ y = i (atNode p l) := by
  have h₆ := six_ext hp i
  have h₂ : (2:K) ≠ 0 := fun e => h₆ (by linear_combination 3*e)
  have h₄ : (4:K) ≠ 0 := by rw [show (4:K)=2^2 by ring]; exact pow_ne_zero _ h₂
  constructor
  · intro hs
    have ne : i l ≠ 0 := by rw [ne_eq,map_eq_zero_iff i i.injective,natCast_eq_zero_iff];exact hl
    obtain ⟨rfl,he,hc,_⟩ := Curve.singular_class h₆ ne hs
    have hx : x = i (atNode p l) := by
      rw [atNode,map_div₀,map_mul,map_ofNat,map_ofNat,eq_div_iff h₄,mul_comm]
      exact he
    refine ⟨⟨hl,?_⟩,hx,hx⟩
    rw [← map_eq_zero_iff i i.injective,map_add,map_mul,map_pow,map_ofNat,map_ofNat]
    exact hc
  rintro ⟨hn,rfl,rfl⟩
  apply Curve.singular_exists h₆
  · rw [atNode,map_div₀,map_mul,map_ofNat,map_ofNat]; field_simp
  simpa only [map_add,map_mul,map_pow,map_ofNat,map_zero] using congrArg i hn.2

def term (z w : ZMod p) (r : ℕ × ℕ) := phase z r.1 * phase w r.2

def normalized (l : ℕ) (z w : ZMod p) : ℂ :=
  (if nodal p l then
    (∑ r ∈ (fibre p l).erase (nodePair p l), term z w r) +
    ∑ _ ∈ branches p, term z w (nodePair p l)
  else ∑ r ∈ fibre p l, term z w r) +
  ∑ _ ∈ regular l z w, stdAddChar (0:ZMod p)

def correction (l : ℕ) (z w : ZMod p) : ℂ :=
  if nodal p l then (quadraticChar (ZMod p) (-1):ℂ)*term z w (nodePair p l) else 0

theorem normalized_eq (hp : 5 ≤ p) (l : ℕ) (z w : ZMod p) :
    normalized l z w = S l z w + correction l z w + (regular l z w).card := by
  have h : S l z w = ∑ r ∈ fibre p l, term z w r := rfl
  rw [normalized,correction,h,AddChar.map_zero_eq_one]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  by_cases hn : nodal p l
  · rw [ite_eq_left hn,ite_eq_left hn,← add_sum_erase _ _ (node_mem hp hn)]
    have he : ((branches p).card:ℂ) = (quadraticChar (ZMod p) (-1):ℂ)+1 := by
      exact_mod_cast branches_card hp
    rw [he]
    ring
  rw [ite_eq_right hn,ite_eq_right hn,add_zero]

theorem correction_norm (l : ℕ) (z w : ZMod p) : ‖correction l z w‖ ≤ 1 := by
  by_cases h : nodal p l
  · rw [correction,ite_eq_left h,norm_mul,term,norm_mul,phase,phase,char_norm,char_norm]
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := ZMod p))) with a|a <;>
      simp [a]
  simp [correction,h]

end Pollock.Projective
