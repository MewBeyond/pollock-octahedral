module

public import Pollock.Orbit.Index
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A basis over the local integer ring, normalized by column operations.
    The offset is reduced modulo the first diagonal entry. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit.Hermite
open Split Matrix

variable {p e : ℕ} [Fact p.Prime]

theorem natural {k m : ℕ} (h : (p:ℤ_[p])^k ∣ (m:ℤ_[p])) : p^k ∣ m := by
  have t := (PadicInt.pow_p_dvd_int_iff (p := p) k (m:ℤ)).mp (by simpa)
  exact_mod_cast t

theorem triangular (A : M ℤ_[p]) :
    ∃ B : M ℤ_[p], B.det = 1 ∧ (A*B) 1 0 = 0 := by
  rcases ValuationRing.dvd_total (A 1 0) (A 1 1) with ⟨x,hx⟩|⟨x,hx⟩
  · refine ⟨!![x,1;-1,0],by simp [det_fin_two],?_⟩
    simp [Matrix.mul_apply,Fin.sum_univ_two,hx]
  refine ⟨!![1,0;-x,1],by simp [det_fin_two],?_⟩
  simp [Matrix.mul_apply,Fin.sum_univ_two,hx]

theorem reduce_off (x : ℤ_[p]) (k : ℕ) :
    ∃ (i : Fin (p^k)) (a : ℤ_[p]), (i.val : ℤ_[p]) = x + p^k*a := by
  have pr : 0 < p := (Fact.out : p.Prime).pos
  let _ : NeZero (p^k) := ⟨by positivity⟩
  let y := PadicInt.toZModPow k x
  have h : (y.val:ℤ_[p]) - x ∈ RingHom.ker (PadicInt.toZModPow k) := by
    rw [RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_eq_zero]
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at h
  obtain ⟨a,ha⟩ := h
  exact ⟨⟨y.val,y.val_lt⟩,a,by dsimp;linear_combination ha⟩

theorem diagonal {x y : ℤ_[p]} (h : x*y = (p:ℤ_[p])^e) :
    ∃ (k : ℕ) (u : ℤ_[p]ˣ), k ≤ e ∧ x = u*(p:ℤ_[p])^k ∧
      y*u=(↑(p^e/p^k:ℕ):ℤ_[p]) := by
  have pr := (Fact.out : p.Prime)
  have hp : (p:ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr pr.ne_zero
  have hx : x ≠ 0 := left_ne_zero_of_mul (by rw [h];exact pow_ne_zero _ hp)
  let k := x.valuation
  let u := PadicInt.unitCoeff hx
  have he : x = u*(p:ℤ_[p])^k := PadicInt.unitCoeff_spec hx
  have hd : p^k ∣ p^e := natural (by
    rw [Nat.cast_pow,← h]
    exact ⟨(u:ℤ_[p])*y,by rw [he];ring⟩)
  have hk := (Nat.pow_dvd_pow_iff_le_right pr.one_lt).mp hd
  refine ⟨k,u,hk,he,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero k hp)
  rw [← Nat.cast_pow,← Nat.cast_mul,Nat.mul_div_cancel' hd,Nat.cast_pow (m := p) (n := e),← h]
  rw [he]
  push_cast
  ring

theorem normalized (A : M ℤ_[p]) (hd : A.det = (p:ℤ_[p])^e) (hz : A 1 0 = 0) :
    ∃ (i : Index (p^e)) (B : M ℤ_[p]), B.det = 1 ∧ A*B=i.matrix ℤ_[p] := by
  have pr := (Fact.out : p.Prime)
  rw [det_fin_two,hz,mul_zero,sub_zero] at hd
  obtain ⟨k,u,hk,hx,hy⟩ := diagonal hd
  obtain ⟨j,a,ha⟩ := reduce_off (A 0 1*(u:ℤ_[p])) k
  let i : Index (p^e) := ⟨⟨p^k,Nat.mem_divisors.mpr ⟨pow_dvd_pow p hk,
    pow_ne_zero _ pr.ne_zero⟩⟩,j⟩
  refine ⟨i,!![↑u⁻¹,(↑u⁻¹:ℤ_[p])*a;0,↑u],by simp [det_fin_two],?_⟩
  have eq : A 0 0 * (↑u⁻¹:ℤ_[p]) = (p:ℤ_[p])^k := by rw [hx,mul_right_comm]; simp
  apply Matrix.ext
  intro v w
  fin_cases v <;> fin_cases w <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,Index.matrix,i,Index.diag,Index.off,Index.other,
      hz,← mul_assoc,eq,hy]
  rw [ha,add_comm]

theorem exists_rep (A : M ℤ_[p]) (h : A.det = (p:ℤ_[p])^e) :
    ∃ (i : Index (p^e)) (B : M ℤ_[p]), B.det = 1 ∧ A*B=i.matrix ℤ_[p] := by
  obtain ⟨B,d,z⟩ := triangular A
  obtain ⟨i,C,f,r⟩ := normalized (A*B) (by rw [det_mul,h,d,mul_one]) z
  exact ⟨i,B*C,by rw [det_mul,d,f,mul_one],by rw [← Matrix.mul_assoc,r]⟩

end Pollock.Orbit.Hermite
