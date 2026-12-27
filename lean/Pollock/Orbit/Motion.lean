module

public import Pollock.Orbit
public import Pollock.Orbit.Products

/-! From primitive or imprimitive quaternions to actual rotations over a
    field, and the integral numerator identities at each prime. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit
open Pollock.Lattice

section
variable {R : Type*} [CommRing R]

theorem scales (c d : R) (v : V R) : scale c (scale d v) = scale (c*d) v := by
  apply extV <;> simp only [scale,mul_assoc]

theorem scaling_one (v : V R) : scale 1 v = v := by
  apply extV <;> simp [scale]

theorem interchange (c d : R) (v : V R) : scale c (scale d v) = scale d (scale c v) := by
  rw [scales,scales,mul_comm]

theorem opposite (a : R) (w : V R) : nrd (-a) w = nrd a w := by
  simp [nrd]

theorem int_turn (a : ℤ) (w v : V ℤ) :
    (over (turn a w v) : V R) = turn (a:R) (over w) (over v) := by
  apply extV <;> simp [over,turn,dot,sqn]

theorem int_norm (a : ℤ) (w : V ℤ) :
    (↑(nrd a w) : R) = nrd (a:R) (over w) := by
  simp [over,nrd,sqn]

end

section
variable {K : Type*} [Field K] (a : K) (w : V K) (h : nrd a w ≠ 0)

include h in
theorem reverse_turn (v : V K) :
    scale (nrd a w)⁻¹ (turn (-a) w (scale (nrd a w)⁻¹ (turn a w v))) = v := by
  rw [turn_scale,turn_inverse,scales,scales,← sq,← mul_pow,inv_mul_cancel₀ h,one_pow,scaling_one]

def rotation : Equiv.Perm (V K) where
  toFun v := scale (nrd a w)⁻¹ (turn a w v)
  invFun v := scale (nrd a w)⁻¹ (turn (-a) w v)
  left_inv v := reverse_turn a w h v
  right_inv v := by
    simpa only [opposite,neg_neg] using reverse_turn (-a) w (by rwa [opposite]) v

theorem scaled (v : V K) :
    scale (nrd a w) (rotation a w h v) = turn a w v := by
  change scale _ (scale _ _) = _
  rw [scales,mul_inv_cancel₀ h,scaling_one]

theorem scaled_inv (v : V K) :
    scale (nrd a w) ((rotation a w h)⁻¹ v) = turn (-a) w v := by
  change scale _ (scale _ _) = _
  rw [scales,mul_inv_cancel₀ h,scaling_one]

theorem homogeneous (r : K) (v : V K) :
    rotation a w h (scale r v) = scale r (rotation a w h v) := by
  change scale _ (turn _ _ _) = scale _ (scale _ _)
  rw [turn_scale,interchange]

theorem preserves (v : V K) : sqn (rotation a w h v) = sqn v := by
  have e (r : K) (u : V K) : sqn (scale r u) = r^2 * sqn u := by
    simp only [sqn,scale]
    ring
  change sqn (scale _ _) = _
  rw [e,turn_norm,← mul_assoc,← mul_pow,inv_mul_cancel₀ h,one_pow,one_mul]

end

variable {p : ℕ} [Fact p.Prime]

def raiseV (v : V ℤ_[p]) : V ℚ_[p] := ⟨v.x,v.y,v.z⟩

theorem raise_inj : Function.Injective (raiseV (p := p)) := by
  intro v w h
  exact extV (Subtype.ext (congrArg V.x h)) (Subtype.ext (congrArg V.y h))
    (Subtype.ext (congrArg V.z h))

theorem raise_scale (r : ℤ_[p]) (v : V ℤ_[p]) :
    raiseV (scale r v) = scale (r:ℚ_[p]) (raiseV v) := by
  apply extV <;> simp [scale,raiseV]

theorem raise_turn (a : ℤ_[p]) (w v : V ℤ_[p]) :
    raiseV (turn a w v) = turn (a:ℚ_[p]) (raiseV w) (raiseV v) := by
  have h : ((2:ℤ_[p]):ℚ_[p]) = 2 := by exact_mod_cast PadicInt.coe_natCast (p := p) 2
  apply extV <;> simp [turn,raiseV,dot,sqn,h]

theorem raise_norm (a : ℤ_[p]) (w : V ℤ_[p]) :
    (↑(nrd a w) : ℚ_[p]) = nrd (a:ℚ_[p]) (raiseV w) := by
  simp [raiseV,nrd,sqn]

theorem raise_over (v : V ℤ) : raiseV (p := p) (over v) = over v := by
  apply extV <;> simp [raiseV,over]

end Pollock.Orbit
