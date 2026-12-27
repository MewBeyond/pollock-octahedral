module

public import Pollock.Edges.Fiber

/-! The mutually disjoint trace and norm labels. Pure elements use
    odd divisors and their doubles. For nonzero trace both signs occur. -/
@[expose] public section
noncomputable section
namespace Pollock.Edges
open Hurwitz Pollock.Even Pollock.Even.Based

inductive Tag (A : ℕ)
  | one (s : Fin 2)
  | third (s : Fin 2)
  | fourth (s : Fin 2)
  | sixth (s : Fin 2) (i : Fin (flag A 3))
  | pure (k : ↥(odd A))
  | even (k : ↥(odd A))

def sgn (s : Fin 2) : ℤ := 1-2*(s.val:ℤ)

variable {A : ℕ}

def tag : Tag A → ℕ × ℤ
  | .one s => (1,2*sgn s)
  | .third s => (1,sgn s)
  | .fourth s => (2,2*sgn s)
  | .sixth s _ => (3,3*sgn s)
  | .pure k => (k.val,0)
  | .even k => (2*k.val,0)

theorem odd_spec (k : ↥(odd A)) : k.val ∣ 3705 ∧ k.val ∣ A := by
  obtain ⟨h,t⟩ := Finset.mem_filter.mp k.property
  exact ⟨(listed _).mp (List.mem_toFinset.mp h),t⟩

theorem odd_ne (k j : ↥(odd A)) : k.val ≠ 2*j.val := by
  have h := (odd_spec k).1
  exact fun e => (by decide : ¬2 ∣ 3705) (dvd_trans ⟨j.val,e⟩ h)

theorem flag_eq (i j : Fin (flag A 3)) : i = j := by have := flag_le A 3;omega

set_option maxHeartbeats 700000 in
theorem distinct : Function.Injective (tag (A := A)) := by
  intro i j he
  cases i <;> cases j <;> simp only [tag,sgn,Prod.mk.injEq] at he
  all_goals first
    | solve | omega
    | solve | exact congrArg Tag.one (Fin.ext (by omega))
    | solve | exact congrArg Tag.third (Fin.ext (by omega))
    | solve | exact congrArg Tag.fourth (Fin.ext (by omega))
    | solve | exact congrArg₂ Tag.sixth (Fin.ext (by omega)) (flag_eq _ _)
    | solve | exact congrArg Tag.pure (Subtype.ext he.1)
    | solve | exact congrArg Tag.even (Subtype.ext (by omega))
    | solve | exact (odd_ne _ _ he.1).elim
    | solve | exact (odd_ne _ _ he.1.symm).elim

theorem div_three : 3 ∣ 2*A ↔ 3 ∣ A := by
  rw [(by decide : Nat.Prime 3).dvd_mul]
  simp

theorem allowed (i : Tag A) : (tag i).1 ∣ 2*A ∧ (tag i).1 ∣ (tag i).2.natAbs := by
  cases i with
  | one s => simp [tag]
  | third s => simp [tag]
  | fourth s => fin_cases s <;> norm_num [tag,sgn]
  | sixth s i =>
    have h : 3 ∣ A := by
      by_contra e
      simp [flag,e] at i
      exact Fin.elim0 i
    fin_cases s <;> norm_num [tag,sgn,div_three,h]
  | pure k => exact ⟨dvd_mul_of_dvd_right (odd_spec k).2 _,dvd_zero _⟩
  | even k => exact ⟨mul_dvd_mul_left _ (odd_spec k).2,dvd_zero _⟩

theorem axis (ha : A ∣ 3705) {k : ℕ} (h : k ∣ 2*A) :
    ∃ i : Tag A, tag i = (k,0) := by
  have label (m : ℕ) (e : m ∣ A) : m ∈ odd A :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((listed _).mpr (e.trans ha)),e⟩
  by_cases h₂ : 2 ∣ k
  · obtain ⟨m,rfl⟩ := h₂
    have e : m ∣ A := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h
    exact ⟨.even ⟨m,label _ e⟩,rfl⟩
  have e := (Nat.prime_two.coprime_iff_not_dvd.mpr h₂).symm.dvd_of_dvd_mul_left h
  exact ⟨.pure ⟨k,label _ e⟩,rfl⟩

theorem cover_tags (ha : A ∣ 3705) {q : Element} (h : admissible A q) :
    ∃ i : Tag A, tag i = (size q,tr q) := by
  by_cases e : tr q = 0
  · rw [e];exact axis ha h.1
  rcases trace_cases ha h e with ⟨k,t|t⟩|⟨k,t⟩|⟨k,t⟩
  · rcases Int.natAbs_eq_iff.mp t with f|f
    · exact ⟨.third 0,by rw [k,f];rfl⟩
    exact ⟨.third 1,by rw [k,f];rfl⟩
  · rcases Int.natAbs_eq_iff.mp t with f|f
    · exact ⟨.one 0,by rw [k,f];rfl⟩
    exact ⟨.one 1,by rw [k,f];rfl⟩
  · rcases Int.natAbs_eq_iff.mp t with f|f
    · exact ⟨.fourth 0,by rw [k,f];rfl⟩
    exact ⟨.fourth 1,by rw [k,f];rfl⟩
  have ht : 3 ∣ A := div_three.mp (k ▸ h.1)
  let i : Fin (flag A 3) := ⟨0,by simp [flag,ht]⟩
  rcases Int.natAbs_eq_iff.mp t with f|f
  · exact ⟨.sixth 0 i,by rw [k,f];rfl⟩
  exact ⟨.sixth 1 i,by rw [k,f];rfl⟩

end Pollock.Edges
