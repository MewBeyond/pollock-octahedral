module

public import Pollock.Companion.Cover
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact reduction to the geometric input rectangle, including its edges. -/
@[expose] public section
noncomputable section
namespace Pollock.Companion

theorem R_pos : 0 < R := by decide

theorem dyadic {n : ℕ} (hn : 2^100 ≤ n) :
    ∃ k : ℕ, 16*(R*2^k)^3 ≤ 3*n ∧ 3*n < 128*(R*2^k)^3 := by
  classical
  let P : ℕ → Prop := fun s => (∃ k : ℕ, s = 2^k) ∧ 16*(R*s)^3 ≤ 3*n
  let s := Nat.findGreatest P n
  obtain ⟨⟨k,hk⟩,h⟩ := Nat.findGreatest_spec (P := P) (show 1 ≤ n by omega)
    (show P 1 from ⟨⟨0,rfl⟩,by unfold R; omega⟩)
  change s = 2^k at hk
  change 16*(R*s)^3 ≤ 3*n at h
  refine ⟨k,by rwa [← hk],?_⟩
  rw [← hk]
  by_contra! e
  have a : 0 < s := by rw [hk];positivity
  have b : s ≤ R*s := by simpa using Nat.mul_le_mul_right s R_pos
  have c : R*s ≤ (R*s)^3 := by
    simpa using Nat.pow_le_pow_right (show 0 < R*s by omega) (by decide : 1 ≤ 3)
  apply Nat.findGreatest_is_greatest (P := P) (n := n)
    (show s < 2*s by omega) (by omega)
  refine ⟨⟨k+1,by rw [hk,pow_succ,mul_comm]⟩,?_⟩
  rw [show 16*(R*(2*s))^3 = 128*(R*s)^3 by ring]
  exact e

theorem translate (c m x : ℕ) (hm : 0 < m) :
    ∃ X : ℕ, c ≤ X ∧ X < c+m ∧ X ≡ x [MOD m] := by
  have h : c ≤ m*c+x := by
    have e := Nat.mul_le_mul_right c hm
    omega
  let k := m*c+x-c
  have w : c+k = m*c+x := Nat.add_sub_of_le h
  exact ⟨c+k%m,by omega,Nat.add_lt_add_left (Nat.mod_lt _ hm) _,
    ((Nat.mod_modEq k m).add_left _).trans (by rw [w];exact Nat.ModEq.modulus_mul_add)⟩

theorem chooseX (k n : ℕ) {α : ℝ} (ha : 0 ≤ α) (cube : 2*α^3 = 3*n) :
    ∃ X e : ℕ, α ≤ X ∧ (X:ℝ) < α+↑(8*R*2^k:ℕ) ∧ oct X = n + (8*R*2^k)*e := by
  let m := 8*R*2^k
  have hm : m = 2^(35+k) := by rw [pow_add];rfl
  obtain ⟨x,hx⟩ := raw_two_power (3*n) (35+k)
  rw [← hm] at hx
  obtain ⟨X,lo,hi,h⟩ := translate ⌈α⌉₊ m x (hm.symm ▸ pow_pos (by decide : 0 < 2) _)
  have r : oct X ≡ n [MOD m] := by
    have co : m.Coprime 3 := by rw [hm]; exact (by decide : Nat.Coprime 2 3).pow_left _
    exact Nat.ModEq.cancel_left_of_coprime co (by rw [triple];exact (raw_congr h).trans hx)
  have a : α ≤ X := (Nat.le_ceil α).trans (by exact_mod_cast lo)
  have b : n ≤ oct X := by
    have hu : 3*n ≤ 2*X^3 := by
      have v : 3*(n:ℝ) ≤ 2*(X:ℝ)^3 := by rw [← cube];gcongr
      exact_mod_cast v
    have w := triple X
    unfold raw at w
    omega
  obtain ⟨e,he⟩ := r.symm.dvd'
  refine ⟨X,e,a,?_,by change oct X = n+m*e;omega⟩
  change (X:ℝ) < α+m
  have le : (X:ℝ)+1 ≤ (⌈α⌉₊:ℝ)+m := by exact_mod_cast hi
  linarith only [le,Nat.ceil_lt_add_one ha]

structure Input (n y z s X e : ℕ) (α : ℝ) : Prop where
  pos : 0 < s
  coprime : s.Coprime 15
  range : 2*R ≤ y ∧ y < 4*R ∧ z < 8*R
  congruence : oct X = n+(8*R*s)*e
  cube : 2*α^3 = 3*n
  first : (y:ℝ)*s ≤ α ∧ α < (y+1:ℝ)*s
  second : (z:ℝ)*s ≤ (X:ℝ)-α ∧ (X:ℝ)-α < (z+1:ℝ)*s

theorem inputs {n : ℕ} (hn : 2^100 ≤ n) :
    ∃ y z s X e α, Input n y z s X e α := by
  obtain ⟨k,hk,hk'⟩ := dyadic hn
  let s := 2^k
  have sp : (0:ℝ) < s := by unfold s;positivity
  let α : ℝ := (3*(n:ℝ)/2)^((↑(3:ℕ):ℝ)⁻¹)
  have ha : 0 ≤ α := by unfold α;positivity
  have h3 : 2*α^3 = 3*n := by
    unfold α
    rw [Real.rpow_inv_natCast_pow (by positivity) (by decide)]
    ring
  have al : (↑(2*R:ℕ):ℝ) ≤ α/s := by
    rw [le_div_iff₀ sp,← pow_le_pow_iff_left₀ (by positivity) ha (by decide : 3 ≠ 0)]
    have h : (16:ℝ)*(R*(s:ℝ))^3 ≤ 3*n := by exact_mod_cast hk
    push_cast
    linarith only [h3,h]
  have au : α/s < (↑(4*R:ℕ):ℝ) := by
    rw [div_lt_iff₀ sp,← pow_lt_pow_iff_left₀ ha (by positivity) (by decide : 3 ≠ 0)]
    have h : 3*(n:ℝ) < 128*(R*(s:ℝ))^3 := by exact_mod_cast hk'
    push_cast
    linarith only [h3,h]
  obtain ⟨X,e,lo,hi,eo⟩ := chooseX k n ha h3
  let β := (X:ℝ)-α
  have bp : 0 ≤ β/s := div_nonneg (sub_nonneg.mpr lo) sp.le
  have bu : β/s < (↑(8*R:ℕ):ℝ) := by
    rw [div_lt_iff₀ sp]
    rw [Nat.cast_mul] at hi
    change (X:ℝ)-α < ↑(8*R:ℕ)*(s:ℝ)
    change (X:ℝ) < α + ↑(8*R:ℕ)*(s:ℝ) at hi
    linarith
  exact ⟨⌊α/s⌋₊,⌊β/s⌋₊,s,X,e,α,by unfold s;positivity,
    (by decide : Nat.Coprime 2 15).pow_left _,⟨Nat.le_floor al,
      (Nat.floor_lt (by positivity)).mpr au,(Nat.floor_lt bp).mpr bu⟩,eo,h3,
      ⟨(le_div_iff₀ sp).mp (Nat.floor_le (by positivity)),
        (div_lt_iff₀ sp).mp (Nat.lt_floor_add_one _)⟩,
      ⟨(le_div_iff₀ sp).mp (Nat.floor_le bp),(div_lt_iff₀ sp).mp (Nat.lt_floor_add_one _)⟩⟩

end Pollock.Companion
