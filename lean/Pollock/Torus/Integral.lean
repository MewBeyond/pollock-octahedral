module

public import Pollock.Torus.Residues

/-! The norm-integral pure lattice at two is saturated under every
    rational quaternionic rotation. Congruence of two pure vectors
    modulo two is detected by their squared distance modulo four. -/
@[expose] public section
noncomputable section
namespace Pollock.Dyadic
open Pollock.Lattice

abbrev Z := ℤ_[2]
abbrev W := V Z
abbrev B := V (ZMod 2)

def zeroV : W := ⟨0,0,0⟩
def diff (v u : W) : W := ⟨v.x-u.x,v.y-u.y,v.z-u.z⟩

theorem scale_norm (r : Z) (v : W) : sqn (scale r v) = r^2*sqn v := by
  simp only [scale,sqn]
  ring

theorem scale_inj {r : Z} (hr : r ≠ 0) {u v : W} (e : scale r u = scale r v) : u = v :=
  extV (mul_left_cancel₀ hr (congrArg V.x e))
    (mul_left_cancel₀ hr (congrArg V.y e)) (mul_left_cancel₀ hr (congrArg V.z e))

theorem scale_mul (r s : Z) (v : W) : scale r (scale s v) = scale (r*s) v := by
  apply extV <;> simp only [scale,mul_assoc]

theorem two_dvd {u : Z} (h : PadicInt.toZModPow 2 (2*u) = 0) : 2 ∣ u := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at h
  have a : (2:Z)*2 ∣ 2*u := by simpa [sq] using h
  obtain ⟨v,hv⟩ := a
  exact ⟨v,mul_left_cancel₀ (by norm_num : (2:Z) ≠ 0) (hv.trans (mul_assoc _ _ _))⟩

theorem four (v : W) : (4:Z) ∣ sqn v ↔ ∃ u, v = scale 2 u := by
  constructor
  · intro h
    have e : PadicInt.toZModPow 2 (sqn v) = 0 := by
      rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
      norm_num
      exact h
    have test : ∀ x y z : ZMod (2^2),
        x^2+y^2+z^2 = 0 → 2*x = 0 ∧ 2*y = 0 ∧ 2*z = 0 := by decide +kernel
    simp only [sqn,map_add,map_pow] at e
    obtain ⟨x,y,z⟩ := test _ _ _ e
    obtain ⟨a,ha⟩ := two_dvd (u := v.x) (by rw [map_mul,map_ofNat]; exact x)
    obtain ⟨b,hb⟩ := two_dvd (u := v.y) (by rw [map_mul,map_ofNat]; exact y)
    obtain ⟨c,hc⟩ := two_dvd (u := v.z) (by rw [map_mul,map_ofNat]; exact z)
    exact ⟨⟨a,b,c⟩,extV ha hb hc⟩
  · rintro ⟨u,rfl⟩
    rw [scale_norm,show (2:Z)^2 = 4 by norm_num]
    exact dvd_mul_right _ _

theorem reduce_eq (v u : W) : modp v = modp u ↔ (4:Z) ∣ sqn (diff v u) := by
  have h (x y : Z) : PadicInt.toZMod x = PadicInt.toZMod y ↔ (2:Z) ∣ x-y := by
    rw [← sub_eq_zero,← map_sub,reduced_zero,Nat.cast_ofNat]
  rw [four]
  constructor
  · intro e
    obtain ⟨a,ha⟩ := (h v.x u.x).mp (congrArg V.x e)
    obtain ⟨b,hb⟩ := (h v.y u.y).mp (congrArg V.y e)
    obtain ⟨c,hc⟩ := (h v.z u.z).mp (congrArg V.z e)
    exact ⟨⟨a,b,c⟩,extV ha hb hc⟩
  · rintro ⟨w,e⟩
    exact extV ((h _ _).mpr ⟨w.x,congrArg V.x e⟩)
      ((h _ _).mpr ⟨w.y,congrArg V.y e⟩) ((h _ _).mpr ⟨w.z,congrArg V.z e⟩)

theorem remove_pow (k : ℕ) {v : W} {t : Z} (h : sqn v = ((2:Z)^k)^2*t) :
    ∃ u, v = scale (2^k) u := by
  induction k generalizing v with
  | zero => exact ⟨v,by apply extV <;> simp [scale]⟩
  | succ k ih =>
    rw [pow_succ' (2:Z) k,mul_pow,show (2:Z)^2 = 4 by norm_num,mul_assoc] at h
    obtain ⟨w,rfl⟩ := (four v).mp ⟨_,h⟩
    rw [scale_norm,show (2:Z)^2 = 4 by norm_num] at h
    obtain ⟨u,rfl⟩ := ih (mul_left_cancel₀ (by norm_num : (4:Z) ≠ 0) h)
    exact ⟨u,by rw [scale_mul,pow_succ']⟩

theorem saturated (v : W) {d t : Z} (hd : d ≠ 0) (e : sqn v = d^2*t) :
    ∃ w, scale d w = v := by
  have he : d = (PadicInt.unitCoeff hd : Z) * (2:Z)^d.valuation := by
    simpa using PadicInt.unitCoeff_spec hd
  have a : sqn v = ((2:Z)^d.valuation)^2*((PadicInt.unitCoeff hd : Z)^2*t) := by
    rw [e,congrArg (fun u : Z => u^2) he]
    ring
  obtain ⟨w,rfl⟩ := remove_pow d.valuation a
  refine ⟨scale (↑(PadicInt.unitCoeff hd)⁻¹) w,?_⟩
  rw [scale_mul]
  congr 1
  calc
    _ = ((PadicInt.unitCoeff hd : Z)*2^d.valuation)*↑(PadicInt.unitCoeff hd)⁻¹ :=
      congrArg (fun x : Z => x*↑(PadicInt.unitCoeff hd)⁻¹) he
    _ = _ := by rw [mul_comm (PadicInt.unitCoeff hd : Z),mul_assoc,Units.mul_inv,mul_one]

theorem integral (a : Z) (u v : W) (h : nrd a u ≠ 0) :
    ∃ t, scale (nrd a u) t = turn a u v :=
  saturated _ h (turn_norm a u v)

end Pollock.Dyadic
