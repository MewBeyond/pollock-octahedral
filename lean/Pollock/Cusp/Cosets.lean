module

public import Pollock.Cusp.Scaling

/-! Right cosets of Gamma0 described by the bottom row. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel.Row

open scoped MatrixGroups
open Matrix SpecialLinearGroup CongruenceSubgroup

variable {N d : ℕ} [NeZero N]

abbrev Space (N : ℕ) := Quotient (QuotientGroup.rightRel (Gamma0 N))
def coset (N : ℕ) (M : SL(2, ℤ)) : Space N := Quotient.mk _ M

omit [NeZero N] in
theorem same (N : ℕ) (M A : SL(2, ℤ)) :
    coset N M = coset N A ↔
    ∃ u : (ZMod N)ˣ, (A 1 0 : ZMod N) = u.val*M 1 0 ∧
                     (A 1 1 : ZMod N) = u.val*M 1 1 := by
  rw [coset,coset,Quotient.eq,QuotientGroup.rightRel_apply,Gamma0_mem]
  constructor
  · intro h
    let B := A*M⁻¹
    have eq := det_mod B N
    change (B 1 0 : ZMod N) = 0 at h
    rw [h,mul_zero,sub_zero] at eq
    have e : A = B*M := (inv_mul_cancel_right A M).symm
    refine ⟨⟨B 1 1,B 0 0,(mul_comm _ _).trans eq,eq⟩,?_,?_⟩
    · conv => lhs; rw [e,coe_mul,(two_mul_expl _ _).2.2.1]
      simp only [Int.cast_add,Int.cast_mul,h,zero_mul,zero_add]
    · conv => lhs; rw [e,coe_mul,(two_mul_expl _ _).2.2.2]
      simp only [Int.cast_add,Int.cast_mul,h,zero_mul,zero_add]
  · rintro ⟨u,h,k⟩
    rw [coe_mul,(two_mul_expl _ _).2.2.1,SL2_inv_expl]
    simp [h,k]
    ring

theorem bottom (N : ℕ) [NeZero N] (A : SL(2, ℤ)) :
    ∃ d : ℕ, d ∣ N ∧ ∃ r : Bottom N d, left r = (A 1 0 : ZMod N) ∧
      right r = (A 1 1 : ZMod N) := by
  let x := (A 1 0 : ZMod N).val
  let y := (A 1 1 : ZMod N).val
  let d := N.gcd x
  have hd : d ∣ N := Nat.gcd_dvd_left _ _
  have hx : (x:ZMod N) = A 1 0 := ZMod.natCast_zmod_val _
  have hy : (y:ZMod N) = A 1 1 := ZMod.natCast_zmod_val _
  have u : IsUnit (y:ZMod d) := by
    have h := det_mod A N
    rw [← hx,← hy] at h
    have e := congrArg (ZMod.castHom hd (ZMod d)) h
    simp only [map_mul,map_sub,map_natCast,map_one,
      (ZMod.natCast_eq_zero_iff _ _).mpr (show d ∣ x from Nat.gcd_dvd_right _ _),
      mul_zero,sub_zero] at e
    exact ⟨⟨_,_,(mul_comm _ _).trans e,e⟩,rfl⟩
  exact ⟨d,hd,(⟨x,ZMod.val_lt _,rfl⟩,⟨y,ZMod.val_lt _,((ZMod.isUnit_iff_coprime _ _).mp u).symm⟩),
    hx,hy⟩

def rep (i : Coset N d) : Lift i.out := Classical.choice (exists_lift _)

def image (i : Coset N d) : Space N := coset N (rep i).A

theorem lift_class {i : Coset N d} {r : Bottom N d} (p : project r = i) {A : SL(2, ℤ)}
    (h : left r = (A 1 0 : ZMod N)) (k : right r = (A 1 1 : ZMod N)) :
    image i = coset N A := by
  obtain ⟨u,hu⟩ := Quotient.exact ((project_out i).trans p.symm)
  apply (same _ _ _).mpr
  exact ⟨u,by rw [← h,(rep i).fst,← hu,scale_left],by rw [← k,(rep i).snd,← hu,scale_right]⟩

theorem image_inj : Function.Injective (image (N := N) (d := d)) := by
  intro i j eq
  obtain ⟨u,h,k⟩ := (same _ _ _).mp eq
  rw [(rep j).fst,(rep i).fst] at h
  rw [(rep j).snd,(rep i).snd] at k
  have e : scale u i.out = j.out := ext (by rw [scale_left,h]) (by rw [scale_right,k])
  rw [← project_out j,← e,project_scale,project_out]

theorem type_eq {a b : ℕ} {i : Coset N a} {j : Coset N b} (e : image i = image j) :
    a = b := by
  obtain ⟨u,h,-⟩ := (same _ _ _).mp e
  rw [(rep j).fst,(rep i).fst,← scale_left] at h
  have w := congrArg ZMod.val h
  simp only [left,ZMod.val_natCast_of_lt j.out.1.property.1,
    ZMod.val_natCast_of_lt (scale u i.out).1.property.1] at w
  exact (scale u i.out).1.property.2.symm.trans (w ▸ j.out.1.property.2)

abbrev Classes := (j : Fin 64) × Coset 29640 (divisor j)

def representatives : Classes ≃ Space 29640 :=
  Equiv.ofBijective (fun p => image p.2) (by
    constructor
    · rintro ⟨j,i⟩ ⟨j',i'⟩ e
      change image i = image i' at e
      have h : j = j' := List.inj_on_of_nodup_map all_rows.2.1
        (List.mem_finRange j) (List.mem_finRange j') (type_eq e)
      subst j'
      rw [image_inj e]
    · intro q
      obtain ⟨A,rfl⟩ := Quotient.mk_surjective q
      obtain ⟨d,hd,r,h,k⟩ := bottom 29640 A
      obtain ⟨j,rfl⟩ := complete hd
      exact ⟨⟨j,project r⟩,lift_class rfl h k⟩)

theorem index : (Gamma0 29640).index = 80640 := by
  have e := Nat.card_congr (representatives.trans
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel _))
  rw [Subgroup.index_eq_card,← e,Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp_rw [card]
  rw [← List.toFinset_finRange 64,List.sum_toFinset _ (List.nodup_finRange _)]
  exact cusp_totals.1

end Pollock.Waibel.Row
