module

public import Pollock.Sharp.Scale

/-! Prime scales need a period of only 8p. The factor of three is a unit.
    The change of scale leaves the same form and the same GRH family. -/
@[expose] public section
namespace Pollock.Sharp

theorem oct_prime {p n w : ℕ} (hp : p.Prime) (h : 5 ≤ p)
    (ns : ¬ IsSquare (-(normD n:ZMod p))) (hw : w ≡ n [MOD p]) :
    ∃ u, 0 < u ∧ u ≤ 8*p ∧ oct u ≡ w [MOD 8*p] := by
  let : Fact p.Prime := ⟨hp⟩
  have cp : Nat.Coprime 8 p := by
    have h₂ := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    exact h₂.pow_left 3
  have c : Nat.Coprime (8*p) 3 :=
    Nat.Coprime.mul_left (by decide) ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega))
  obtain ⟨x,hx⟩ := raw_two_power (3*w) 3
  obtain ⟨y,hy⟩ := inert_root p n h (by simpa [normD,discriminant] using ns)
  have h₁ := (Nat.chineseRemainder cp x y).property
  have h₂ := Nat.chineseRemainder_lt_mul cp x y (by decide) hp.ne_zero
  have h₃ := (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
    ⟨(raw_congr h₁.1).trans hx,(raw_congr h₁.2).trans (hy.trans (hw.symm.mul_left 3))⟩
  generalize (Nat.chineseRemainder cp x y).val = u at h₂ h₃
  by_cases hu : u = 0
  · have h₄ : 8*p ≡ u [MOD 8*p] := hu.symm ▸ Nat.modEq_zero_iff_dvd.mpr dvd_rfl
    have h₅ := (raw_congr h₄).trans h₃
    rw [← triple] at h₅
    exact ⟨8*p,by omega,le_rfl,h₅.cancel_left_of_coprime c⟩
  · rw [← triple] at h₃
    exact ⟨u,by omega,h₂.le,h₃.cancel_left_of_coprime c⟩

theorem prime_residual {n p : ℕ} (hp : p.Prime) (hl : 12500000000000 ≤ p)
    (lo : 47500*p^3 ≤ n) (hi : n ≤ 50580*p^3)
    (ns : ¬ IsSquare (-(normD n:ZMod p))) :
    ∃ u m : ℕ, n = centre p + oct u + 4*p*m ∧ m%2 = 1 ∧
      3*10^29 ≤ m ∧ m < 3375*p^2 ∧ 0 < u := by
  have pp : 0 < p := hp.pos
  have hh : 12*p ≤ p^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by decide : 12 ≤ (12500000000000:ℕ)^2).trans
      (Nat.pow_le_pow_left hl 2))
  have hn : centre p + 4*p ≤ n := by unfold centre; omega
  have hw : n-(centre p+4*p) ≡ n [MOD p] := by
    have hm : centre p+4*p ≡ 0 [MOD p] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨37080*p^2+44,by unfold centre; ring⟩
    have he := hm.add_right (n-(centre p+4*p))
    rw [Nat.add_sub_of_le hn,zero_add] at he
    exact he.symm
  obtain ⟨u,hu0,hu,h⟩ := oct_prime hp (by omega) ns hw
  have ho : 3*oct u ≤ 2*(8*p)^3+8*p := by
    rw [triple]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 3)) hu
  have hmin : centre p + oct u + 4*p*(2500*p^2) ≤ n := by
    unfold centre
    linarith only [ho,lo,hh,pp]
  have hle : centre p + 4*p + oct u ≤ n := by
    have he : 1 ≤ 2500*p^2 := Nat.succ_le_of_lt (by positivity)
    have le := Nat.mul_le_mul_left (4*p) he
    omega
  have hw' := h.add_left (centre p+4*p)
  rw [Nat.add_sub_of_le hn] at hw'
  obtain ⟨w,hw''⟩ := (Nat.modEq_iff_dvd' hle).mp hw'
  let m := 2*w+1
  have e : n = centre p + oct u + 4*p*m := by
    unfold m
    rw [show 4*p*(2*w+1) = 8*p*w+4*p by ring]
    omega
  have em : 2500*p^2 ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4*p)
    omega
  have eb : m < 3375*p^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4*p)
    unfold centre at e
    linarith only [e,hi,Nat.zero_le (oct u),pp]
  refine ⟨u,m,e,by unfold m; omega,?_,eb,hu0⟩
  exact (by decide : 3*10^29 ≤ 2500*(12500000000000:ℕ)^2).trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)).trans em)

theorem seven_of_form {F : LFamily} (gm : GrenieMolteni) (g : GRH F)
    (hq : ∀ m : ℕ, m%2 = 1 → 3*10^29 ≤ m → ByForm m)
    (n : ℕ) (hn : 10^44 ≤ n) : PositiveSeven n := by
  obtain ⟨p,hp,hl,lo,hi,ns⟩ := scale gm g n hn
  obtain ⟨u,m,h,ho,hmin,hmax,hu⟩ := prime_residual hp hl lo hi ns
  exact assemble h hu hmax (hq m ho hmin)

end Pollock.Sharp
