module

public import Pollock.Hurwitz.Order

/-! Euclidean division on the right and principality of right ideals. -/
@[expose] public section
noncomputable section
namespace Pollock.Hurwitz
open Quaternion
open scoped Quaternion

theorem close_quarter (x : ℚ) : (x - round x)^2 ≤ 1/4 := by
  rw [show (1:ℚ)/4 = (1/2:ℚ)^2 by norm_num,sq_le_sq,abs_of_pos (by norm_num : (0:ℚ)<1/2)]
  exact abs_sub_round x

theorem half_coord (x : ℚ) (hx : 1/4 ≤ (x-round x)^2) :
    ∃ a : ℤ, x = a+1/2 := by
  have h : (x-round x)^2 = (1/2:ℚ)^2 := by
    norm_num
    linarith [close_quarter x]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact ⟨round x,by linarith⟩
  · use round x - 1
    push_cast
    linarith

theorem approximate (x : ℍ[ℚ]) : ∃ q : H, normSq (x-rat q) < 1 := by
  let q := grid (round x.re) (round x.imI) (round x.imJ) (round x.imK)
  by_cases h : normSq (x-rat q) < 1
  · exact ⟨q,h⟩
  simp only [q,rat_grid,normSq_def',re_sub,imI_sub,imJ_sub,imK_sub,not_lt] at h
  have a := close_quarter x.re
  have b := close_quarter x.imI
  have c := close_quarter x.imJ
  have d := close_quarter x.imK
  obtain ⟨i,hi⟩ := half_coord x.re (by linarith)
  obtain ⟨j,hj⟩ := half_coord x.imI (by linarith)
  obtain ⟨k,hk⟩ := half_coord x.imJ (by linarith)
  obtain ⟨l,hl⟩ := half_coord x.imK (by linarith)
  let q' : H := ⟨i-l,j-l,k-l,2*l+1⟩
  have e : x = rat q' := by
    apply Quaternion.ext <;> simp [rat,eval,q',hi,hj,hk,hl] <;> ring
  exact ⟨q',by rw [e,sub_self,map_zero]; norm_num⟩

theorem divide (x y : H) (hy : rat y ≠ 0) :
    ∃ q, size (sub x (prod y q)) < size y := by
  obtain ⟨q,hq⟩ := approximate ((rat y)⁻¹ * rat x)
  refine ⟨q,?_⟩
  have e : rat (sub x (prod y q)) = rat y * ((rat y)⁻¹ * rat x - rat q) := by
    rw [rat_sub,rat_prod,mul_sub,mul_inv_cancel_left₀ hy]
  rw [← Nat.cast_lt (α := ℚ),rat_size,rat_size,e,map_mul]
  exact mul_lt_of_lt_one_right (lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr hy).symm) hq

structure RightIdeal (I : H → Prop) : Prop where
  diff : ∀ {x y}, I x → I y → I (sub x y)
  right : ∀ {x}, I x → ∀ y, I (prod x y)

theorem principal {I : H → Prop} (hI : RightIdeal I) (hn : ∃ x, I x ∧ rat x ≠ 0) :
    ∃ g, I g ∧ rat g ≠ 0 ∧ ∀ x, I x → ∃ q, x = prod g q := by
  classical
  have w : ∃ n, ∃ x, I x ∧ rat x ≠ 0 ∧ size x = n := by
    obtain ⟨x,h,hx⟩ := hn
    exact ⟨_,x,h,hx,rfl⟩
  obtain ⟨g,hg,hne,hmin⟩ := Nat.find_spec w
  refine ⟨g,hg,hne,?_⟩
  intro x hx
  obtain ⟨q,hq⟩ := divide x g hne
  refine ⟨q,rat_injective (sub_eq_zero.mp ?_)⟩
  rw [← rat_sub]
  by_contra h
  exact (not_lt_of_ge (Nat.find_min' w
    ⟨_,hI.diff hx (hI.right hg q),h,rfl⟩)) (hmin ▸ hq)

end Pollock.Hurwitz
