module

public import Pollock.Progression
public import Pollock.PrimeBox

/-! The actual open intervals and their two-dimensional Fourier inversion. -/
@[expose] public section
noncomputable section
namespace Pollock.PrimeBox
open Finset ZMod

def first (b : ℕ) := (b+3)%4+1
def width (p b : ℕ) := (17*p+99-25*first b)/100
def Inside (p b x : ℕ) : Prop := 0 < x ∧ 25*x < 17*p ∧ x ≡ b [MOD 4]

def OnCurve (p l x y : ℕ) : Prop :=
  raw x + raw y ≡ 3*l [MOD p] ∧
  (p ∣ l → 2*x^2+2*y^2+1 ≡ 2*x*y [MOD p])

def fibre (p l : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (range p ×ˢ range p).filter fun w => OnCurve p l w.1 w.2

variable {p : ℕ}

theorem prog_lt {b j : ℕ} (h : j < width p b) : first b+4*j < p := by
  unfold first width at *
  unfold first at h
  omega

theorem prog_iff (p b x : ℕ) : Inside p b x ↔ ∃ j < width p b, x = first b+4*j := by
  unfold Inside Nat.ModEq width first
  constructor
  · intro h
    exact ⟨(x-((b+3)%4+1))/4,by omega,by omega⟩
  · rintro ⟨j,h,rfl⟩
    omega

theorem width_close (b : ℕ) (hp : 5 ≤ p) :
    |(width p b:ℝ)/p - 0.17| ≤ 1/(p:ℝ) := by
  have h : (0:ℝ)<p := by exact_mod_cast (by omega : 0 < p)
  have lo : 17*(p:ℝ) ≤ 100*width p b+100 := by
    exact_mod_cast (show 17*p ≤ 100*width p b+100 by unfold width first; omega)
  have hi : 100*(width p b:ℝ) ≤ 17*p+100 := by
    exact_mod_cast (show 100*width p b ≤ 17*p+100 by unfold width first; omega)
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem width_small (b : ℕ) (hp : 20000000000 ≤ p) : (width p b:ℝ)/p ≤ 0.171 := by
  have h : (0:ℝ)<p := by exact_mod_cast (by omega : 0 < p)
  have hi : (1:ℝ)/p ≤ 0.001 := by
    rw [div_le_iff₀ h]
    have : (20000000000:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  linarith only [(abs_le.mp (width_close b (by omega : 5 ≤ p))).2,hi]

variable [NeZero p]

def hat (b : ℕ) (z : ZMod p) := coeff (first b) (width p b) z
def phase (z : ZMod p) (x : ℕ) := stdAddChar (z*(x:ZMod p))
def S (l : ℕ) (z w : ZMod p) : ℂ :=
  ∑ r ∈ fibre p l, phase z r.1 * phase w r.2

theorem orthogonal {x y : ℕ} (hx : x < p) (hy : y < p) :
    ∑ z : ZMod p, stdAddChar (z*((x:ZMod p)-(y:ZMod p))) * (p:ℂ)⁻¹ =
      if x = y then (1:ℂ) else 0 := by
  have eq : (x:ZMod p) - (y:ZMod p) = 0 ↔ x=y := by
    rw [sub_eq_zero,ZMod.natCast_eq_natCast_iff]
    simp only [Nat.ModEq,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  rw [← sum_mul,AddChar.sum_mulShift _ (isPrimitive_stdAddChar p),ZMod.card]
  simp only [eq]
  by_cases e : x=y
  · rw [ite_eq_left e,ite_eq_left e,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne p))]
  · simp [e]

set_option maxHeartbeats 600000 in
open Classical in
theorem inversion (b x : ℕ) (hx : x < p) :
    ∑ z : ZMod p, hat b z * phase z x = if Inside p b x then (1:ℂ) else 0 := by
  let f (z : ZMod p) (j : ℕ) := stdAddChar (z*((x:ZMod p)-((first b+4*j:ℕ):ZMod p))) * (p:ℂ)⁻¹
  have h (z : ZMod p) : hat b z * phase z x = ∑ j ∈ range (width p b), f z j := by
    rw [hat,coeff,div_eq_mul_inv,sum_mul,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    unfold f phase
    rw [mul_right_comm,← AddChar.map_add_eq_mul]
    congr 2
    push_cast
    ring
  simp_rw [h]
  rw [sum_comm]
  have hj (j : ℕ) (hj : j ∈ range (width p b)) : ∑ z : ZMod p, f z j =
      if x = first b+4*j then (1:ℂ) else 0 := orthogonal hx (prog_lt (mem_range.mp hj))
  rw [sum_congr rfl hj]
  by_cases hi : Inside p b x
  · rw [ite_eq_left hi]
    obtain ⟨j,hj',rfl⟩ := (prog_iff ..).mp hi
    rw [sum_eq_single j]
    · simp
    · intro k _ hkj
      exact ite_eq_right (by omega)
    · exact fun hf => False.elim (hf (mem_range.mpr hj'))
  · rw [ite_eq_right hi]
    refine sum_eq_zero fun j hj' => ite_eq_right fun e => hi ?_
    exact (prog_iff ..).mpr ⟨j,mem_range.mp hj',e⟩

open Classical in
theorem point_fourier (l : ℕ) : ((points p l).card:ℂ) =
    ∑ z : ZMod p, ∑ w : ZMod p, hat 0 z * hat l w * S l z w := by
  have eq : points p l =
      (fibre p l).filter (fun r => Inside p 0 r.1 ∧ Inside p l r.2) := by
    ext r
    rw [points,fibre,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
    unfold Allowed Inside OnCurve
    tauto
  have swap (z : ZMod p) :
      ∑ w : ZMod p, hat 0 z * hat l w * S l z w =
        ∑ r ∈ fibre p l, (hat 0 z * phase z r.1) *
          (∑ w : ZMod p, hat l w * phase w r.2) := by
    simp only [S,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun w _ => by ring
  simp_rw [swap]
  rw [sum_comm,eq,← Finset.sum_boole]
  refine sum_congr rfl fun r hr => ?_
  have h := mem_product.mp (mem_filter.mp hr).1
  rw [← sum_mul,inversion _ _ (mem_range.mp h.1),inversion _ _ (mem_range.mp h.2)]
  by_cases a : Inside p 0 r.1 <;> by_cases b : Inside p l r.2 <;> simp [a,b]

end Pollock.PrimeBox
