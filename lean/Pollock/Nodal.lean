module

public import Pollock.Conic

/-! Exact count for a singular nonzero fibre, by lines through its node.
    The vertical direction is treated separately. -/
@[expose] public section
noncomputable section
namespace Pollock.Node
open Finset

variable {K : Type*} [Field K]

def equation (x u v : K) : K := 3*x*(u^2+v^2) + (u^3+v^3)
def step (x t : K) : K := -3*x*(1+t^2)/(1+t^3)

theorem distinct {t : K} (h : (2:K) ≠ 0) (a : 1+t^2=0) (b : 1+t^3=0) : False := by
  have e : t=1 := by linear_combination t*a-b
  apply h
  rw [e] at a
  linear_combination a

private theorem along (x u t : K) :
    equation x u (u*t) = u^2*(3*x*(1+t^2)+u*(1+t^3)) := by
  unfold equation
  ring

theorem slope {x u v : K} (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0)
    (hx : x ≠ 0) (hu : u ≠ 0) (e : equation x u v = 0) :
    ¬ (1+(v/u)^2=0 ∨ 1+(v/u)^3=0) ∧ step x (v/u) = u := by
  have a : u*(v/u) = v := by field_simp
  have f : 3*x*(1+(v/u)^2)+u*(1+(v/u)^3)=0 := by
    apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 2 hu)
    rw [← along,a,e]
  have b : 1+(v/u)^3 ≠ 0 := by
    intro hb
    rw [hb,mul_zero,add_zero] at f
    exact distinct h₂ ((mul_eq_zero.mp f).resolve_left (mul_ne_zero h₃ hx)) hb
  have c : 1+(v/u)^2 ≠ 0 := by
    intro hc
    rw [hc,mul_zero,zero_add] at f
    exact mul_ne_zero hu b f
  refine ⟨not_or.mpr ⟨c,b⟩,?_⟩
  unfold step
  rw [div_eq_iff b]
  linear_combination -f

variable [Fintype K] [DecidableEq K]

private theorem squares (hc : ringChar K ≠ 2) (a : K) :
    (#{t : K | t^2 = a} : ℤ) = quadraticChar K a + 1 := by
  have eq : (univ.filter fun t : K => t^2=a) = {t : K | t^2 = a}.toFinset := by
    ext t; simp
  rw [eq]
  exact quadraticChar_card_sqrts hc a

private theorem directions (hc : ringChar K ≠ 2) (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0) :
    (#{t : K | ¬ (1+t^2=0 ∨ 1+t^3=0)} : ℤ) =
      Fintype.card K - 3 - quadraticChar K (-1) - quadraticChar K (-3) := by
  let s := univ.filter fun t : K => 1+t^2=0
  let q := univ.filter fun t : K => t^2-t+1=0
  let c := univ.filter fun t : K => 1+t^3=0
  have ds : Disjoint s c := by
    rw [disjoint_left]
    intro t ht ht'
    exact distinct h₂ (mem_filter.mp ht).2 (mem_filter.mp ht').2
  have es : (s.card : ℤ) = quadraticChar K (-1)+1 := by
    have e : s = univ.filter fun t : K => t^2 = -1 := by
      ext t; simp only [s,mem_filter,mem_univ,true_and]
      exact add_eq_zero_iff_eq_neg'.trans (by simp)
    rw [e,squares hc]
  have eq : (q.card : ℤ) = quadraticChar K (-3)+1 := by
    rw [← squares hc]
    congr 1
    refine card_bij' (fun t _ => 2*t-1) (fun t _ => (t+1)/2) ?_ ?_ ?_ ?_
    · intro t h
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have e := (mem_filter.mp h).2
      linear_combination 4*e
    · intro t h
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have e := (mem_filter.mp h).2
      field_simp
      linear_combination e
    · intro t _; field_simp; ring
    · intro t _; field_simp; ring
  have ec : c = insert (-1) q := by
    ext t
    simp only [c,q,mem_filter,mem_univ,true_and,mem_insert]
    rw [show 1+t^3=(t+1)*(t^2-t+1) by ring,mul_eq_zero,add_eq_zero_iff_eq_neg]
  have dn : -1 ∉ q := by
    intro h
    apply h₃
    have e := (mem_filter.mp h).2
    linear_combination e
  have di := card_filter_add_card_filter_not (s := (univ : Finset K))
    (fun t => 1+t^2=0 ∨ 1+t^3=0)
  rw [filter_or,card_union_of_disjoint ds,card_univ] at di
  have ce : c.card = q.card+1 := by rw [ec,card_insert_of_notMem dn]
  omega

theorem count (hc : ringChar K ≠ 2) (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0)
    {x : K} (hx : x ≠ 0) :
    (#{r : K × K | equation x r.1 r.2 = 0} : ℤ) =
      Fintype.card K - 1 - quadraticChar K (-1) - quadraticChar K (-3) := by
  let s := univ.filter fun r : K × K => equation x r.1 r.2 = 0
  have ev : (s.filter fun r => r.1 = 0) = {(0,0),(0,-3*x)} := by
    ext ⟨u,v⟩
    simp only [s,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,Prod.mk.injEq]
    by_cases hu : u=0
    · subst u
      rw [show equation x 0 v = v^2*(v+3*x) by unfold equation; ring]
      simp [mul_eq_zero,add_eq_zero_iff_eq_neg,neg_mul]
    · simp [hu]
  have va : ((0:K),(0:K)) ≠ (0,-3*x) := by
    intro e; exact mul_ne_zero (neg_ne_zero.mpr h₃) hx (congrArg Prod.snd e.symm)
  have eve : (s.filter fun r => r.1=0).card = 2 := by rw [ev,card_pair va]
  have eo : (s.filter fun r => ¬ r.1=0).card =
      #{t : K | ¬ (1+t^2=0 ∨ 1+t^3=0)} := by
    refine card_bij' (fun r _ => r.2/r.1) (fun t _ => (step x t,step x t*t)) ?_ ?_ ?_ ?_
    · rintro ⟨u,v⟩ h
      obtain ⟨e,hu⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _,(slope h₂ h₃ hx hu (mem_filter.mp e).2).1⟩
    · intro t h
      obtain ⟨a,b⟩ := not_or.mp (mem_filter.mp h).2
      have hs : step x t ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h₃)
        hx) a) b
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hs⟩
      rw [along]
      unfold step
      rw [div_mul_cancel₀ _ b]
      ring
    · rintro ⟨u,v⟩ h
      obtain ⟨e,hu⟩ := mem_filter.mp h
      have hz := (slope h₂ h₃ hx hu (mem_filter.mp e).2).2
      simp only [Prod.mk.injEq,hz,true_and]
      field_simp
    · intro t h
      obtain ⟨a,b⟩ := not_or.mp (mem_filter.mp h).2
      have hs : step x t ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h₃)
        hx) a) b
      exact mul_div_cancel_left₀ t hs
  have tot := card_filter_add_card_filter_not (s := s) (fun r => r.1 = 0)
  rw [eve,eo] at tot
  have d := directions hc h₂ h₃
  change (s.card : ℤ) = _
  omega

end Pollock.Node

namespace Pollock.PrimeBox
open Finset
variable {p : ℕ} [Fact p.Prime]

theorem nonzero_fibre_iff {l x y : ℕ} (h : ¬ p ∣ l) :
    OnCurve p l x y ↔ Curve.C (l:ZMod p) x y = 0 := by
  simp only [OnCurve,h,false_implies,and_true,← ZMod.natCast_eq_natCast_iff,raw]
  push_cast
  unfold Curve.C
  rw [sub_eq_zero]

private theorem translate {l : ℕ} (h : ¬ p ∣ l) (h₂ : (2:ZMod p) ≠ 0)
    {x : ZMod p} (hs : Curve.singular (l:ZMod p) x x) :
    (fibre p l).card = #{r : ZMod p × ZMod p | Node.equation x r.1 r.2 = 0} := by
  classical
  have e (u v : ZMod p) : Curve.C (l:ZMod p) (x+u) (x+v) = 2*Node.equation x u v := by
    rw [Curve.node_expansion hs];unfold Node.equation;ring
  refine card_bij' (fun r _ => ((r.1:ZMod p)-x,(r.2:ZMod p)-x))
    (fun r _ => ((x+r.1).val,(x+r.2).val)) ?_ ?_ ?_ ?_
  · rintro ⟨u,v⟩ hr
    have c := (nonzero_fibre_iff h).mp (mem_filter.mp hr).2
    refine mem_filter.mpr ⟨mem_univ _,(mul_eq_zero.mp ?_).resolve_left h₂⟩
    rw [← e,add_sub_cancel,add_sub_cancel]
    exact c
  · rintro ⟨u,v⟩ hr
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (ZMod.val_lt _),
      mem_range.mpr (ZMod.val_lt _)⟩,(nonzero_fibre_iff h).mpr ?_⟩
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,e,(mem_filter.mp hr).2,mul_zero]
  · rintro ⟨u,v⟩ hr
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hr).1
    simp only [add_sub_cancel,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hu),
      Nat.mod_eq_of_lt (mem_range.mp hv)]
  · rintro ⟨u,v⟩ _
    simp only [ZMod.natCast_zmod_val,add_sub_cancel_left]

theorem node_count (hp : 5 ≤ p) {l : ℕ} (hl : ¬ p ∣ l)
    (hd : 243*(l:ZMod p)^2+8=0) :
    ((fibre p l).card : ℤ) = p-1 - quadraticChar (ZMod p) (-1) - quadraticChar (ZMod p) (-3) := by
  have h₂ : (2:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h₃ : (3:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h₄ : (4:ZMod p) ≠ 0 := by rw [show (4:ZMod p)=2*2 by ring];exact mul_ne_zero h₂ h₂
  have h₆ : (6:ZMod p) ≠ 0 := by rw [show (6:ZMod p)=2*3 by ring];exact mul_ne_zero h₂ h₃
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n];omega
  let x : ZMod p := (9*l)/4
  have he : 4*x=9*l := by unfold x;field_simp
  have hs := Curve.singular_exists h₆ he hd
  have hx : x ≠ 0 := by intro e; have := hs.2.1; simp [e] at this
  rw [translate hl h₂ hs,Node.count hc h₂ h₃ hx,ZMod.card]

end Pollock.PrimeBox
