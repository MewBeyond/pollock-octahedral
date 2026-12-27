module

public import Pollock.Projective.Weight

/-! All four pairs of residues with prescribed sum modulo four.
    Each grid point has coordinate sum 3 mod 4, so two copies followed
    by the shift (1,1+l%4) have sum l mod 4. -/
@[expose] public section
noncomputable section
namespace Pollock.Projective
open Finset PrimeBox

def H (p : ℕ) := 17*p/200-1
def cell (t : ℕ × ℕ × ℕ) : ℕ × ℕ := (4*t.2.1+t.1,4*t.2.2+(3-t.1))
def grid (p : ℕ) := (range 4 ×ˢ range (H p) ×ˢ range (H p)).image cell
def shift (l : ℕ) : ℕ × ℕ := (1,1+l%4)

theorem grid_card (p : ℕ) : (grid p).card = 4*(H p)^2 := by
  unfold grid
  rw [card_image_of_injOn,card_product,card_product,card_range,card_range,sq]
  rintro ⟨i,a,b⟩ h ⟨j,c,d⟩ k e
  simp only [mem_coe,mem_product,mem_range,cell,Prod.mk.injEq] at h k e ⊢
  omega

theorem cell_bounds {p : ℕ} {a : ℕ × ℕ} (ha : a ∈ grid p) :
    a.1 < 4*H p ∧ a.2 < 4*H p ∧ (a.1+a.2)%4 = 3 := by
  obtain ⟨⟨i,x,y⟩,h,rfl⟩ := mem_image.mp ha
  simp only [mem_product,mem_range] at h
  dsimp [cell]
  omega

theorem grid_small {p : ℕ} {a : ℕ × ℕ} (ha : a ∈ grid p) : small p a := by
  have h := cell_bounds ha
  unfold H at h
  unfold small
  omega

def inBox (p l : ℕ) (t : ℕ × ℕ) : Prop :=
  0 < t.1 ∧ 25*t.1 < 17*p ∧ 0 < t.2 ∧ 25*t.2 < 17*p ∧ t.1+t.2 ≡ l [MOD 4]

theorem shifted {p : ℕ} (l : ℕ) {a b : ℕ × ℕ} (ha : a ∈ grid p) (hb : b ∈ grid p) :
    inBox p l (shift l + a + b) := by
  have h := cell_bounds ha
  have k := cell_bounds hb
  unfold H at h k
  simp only [inBox,shift,Prod.fst_add,Prod.snd_add,Nat.ModEq]
  omega

theorem shifted_small {p : ℕ} (l : ℕ) {a b : ℕ × ℕ} (ha : a ∈ grid p) (hb : b ∈ grid p) :
    small p (shift l+a+b) := by
  have h := shifted l ha hb
  unfold small
  unfold inBox at h
  omega

variable {p : ℕ}

theorem grid_density (hp : 45000 ≤ p) : 0.02885*(p:ℝ)^2 ≤ (grid p).card := by
  have h : (1699:ℝ)*p ≤ 20000*H p := by
    exact_mod_cast (show 1699*p ≤ 20000*H p by unfold H;omega)
  have e := pow_le_pow_left₀ (by positivity) h 2
  rw [grid_card]
  push_cast
  linarith only [e,sq_nonneg (p:ℝ)]

theorem size (hp : 45000 ≤ p) : 212 ≤ Real.sqrt p := by
  apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
  linarith only [show (45000:ℝ) ≤ p by exact_mod_cast hp]

variable [Fact p.Prime]

theorem density (hw : Hasse) (hp : 45000 ≤ p) (l : ℕ) :
    0.99*(p:ℝ) ≤ (fibre p l).card := by
  have h := (abs_le.mp (affine hw p (by omega) l)).1
  have s := size hp
  have e := mul_le_mul_of_nonneg_right s (Real.sqrt_nonneg p)
  linarith only [s,h,e,Real.sq_sqrt (show 0 ≤ (p:ℝ) by positivity)]

theorem grid_main (hw : Hasse) (hp : 45000 ≤ p) (l : ℕ) :
    6*Real.sqrt p*(p:ℝ)^2 < (fibre p l).card*((grid p).card:ℝ) := by
  have e := mul_le_mul (density hw hp l) (grid_density hp) (by positivity) (by positivity)
  apply lt_of_lt_of_le _ e
  have s := size hp
  have k := mul_le_mul_of_nonneg_right s (Real.sqrt_nonneg p)
  have g : 6*Real.sqrt p < 0.99*0.02885*p := by
    linarith only [s,k,Real.sq_sqrt (show 0 ≤ (p:ℝ) by positivity)]
  have h : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  linarith only [mul_lt_mul_of_pos_right g (sq_pos_of_pos h)]

theorem find (hw : Hasse) (bw : Bombieri) (hp : 45000 ≤ p) (l : ℕ) :
    ∃ u v : ℕ, inBox p l (u,v) ∧ OnCurve p l u v := by
  classical
  obtain ⟨a,ha,b,hb,ht⟩ := collision l (shift l) (grid p) bw (by omega)
    (fun _ h => grid_small h) (fun _ h _ k => shifted_small l h k) (grid_main hw hp l)
  exact ⟨_,_,shifted l ha hb,(mem_filter.mp ht).2⟩

end Pollock.Projective
