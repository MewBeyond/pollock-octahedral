module

public import Pollock.Projective.Grid

/-! A staircase support inside a cubic budget. Column lengths and
    heights are rounded down before any convolution takes place. -/
@[expose] public section
noncomputable section
namespace Pollock.Projective
open Finset

def height (i : Fin 20) : ℕ :=
  ![887,887,886,885,883,880,875,869,860,850,837,820,800,775,744,705,655,587,487,264 ] i

theorem ceiling : ∀ i : Fin 20,
    (44*(i.val+1))^3 + (height i)^3 ≤ 700000000 := by decide +kernel

theorem total : ∑ i : Fin 20, height i = 15436 := by decide +kernel

def step (p : ℕ) := 11*p/2000
def rows (p : ℕ) (i : Fin 20) := height i * p / 8000 - 1
def strip (p : ℕ) (i : Fin 20) := (range 4 ×ˢ
  Ico (i.val*step p) ((i.val+1)*step p) ×ˢ range (rows p i)).image cell
def stairs (p : ℕ) := univ.biUnion (strip p)

variable {p : ℕ}

theorem strip_card (p : ℕ) (i : Fin 20) :
    (strip p i).card = 4*(step p*rows p i) := by
  unfold strip
  rw [card_image_of_injOn,card_product,card_product,card_range,card_range,
    Nat.card_Ico,add_mul,one_mul,Nat.add_sub_cancel_left]
  rintro ⟨a,x,y⟩ h ⟨b,u,v⟩ k e
  simp only [mem_coe,mem_product,mem_range,cell,Prod.mk.injEq] at h k e ⊢
  omega

theorem strip_bounds {i : Fin 20} {a : ℕ × ℕ} (ha : a ∈ strip p i) :
    4*(i.val*step p) ≤ a.1 ∧ a.1 < 4*((i.val+1)*step p) ∧ a.2 < 4*rows p i ∧
      (a.1+a.2)%4 = 3 := by
  obtain ⟨⟨r,x,y⟩,h,rfl⟩ := mem_image.mp ha
  simp only [mem_product,mem_range,mem_Ico] at h
  dsimp [cell]
  omega

theorem before {i j : Fin 20} (h : i < j) : Disjoint (strip p i) (strip p j) := by
  rw [disjoint_left]
  intro t ht ht'
  have a := (strip_bounds ht).2.1
  have b := (strip_bounds ht').1
  have c := Nat.mul_le_mul_right (step p) (show i.val+1 ≤ j.val from h)
  omega

theorem stairs_card (p : ℕ) :
    (stairs p).card = 4*(step p * ∑ i : Fin 20, rows p i) := by
  unfold stairs
  rw [card_biUnion]
  · simp only [strip_card,mul_sum]
  intro i _ j _ h
  rcases lt_or_gt_of_ne h with h|h
  · exact before h
  exact (before h).symm

theorem length_bound (hp : 21500 ≤ p) : 0.00545*(p:ℝ) ≤ step p := by
  have h : (109:ℝ)*p ≤ 20000*step p := by
    exact_mod_cast (show 109*p ≤ 20000*step p by unfold step;omega)
  linarith

theorem sum_rows (hp : 21500 ≤ p) : 1.9275*(p:ℝ) ≤ ∑ i : Fin 20, (rows p i:ℝ) := by
  have e (i : Fin 20) (_ : i ∈ univ) :
      height i*p ≤ 8000*rows p i + 16000 := by unfold rows;omega
  have h := sum_le_sum e
  rw [← sum_mul,total,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul] at h
  have h' : (771:ℝ)*p ≤ 400 * ∑ i : Fin 20, (rows p i:ℝ) := by
    exact_mod_cast (show 771*p ≤ 400 * ∑ i : Fin 20, rows p i by omega)
  linarith

theorem area (hp : 21500 ≤ p) : 0.042*(p:ℝ)^2 ≤ (stairs p).card := by
  have h := mul_le_mul (length_bound hp) (sum_rows hp) (by positivity) (by positivity)
  rw [stairs_card]
  push_cast
  linarith only [h,sq_nonneg (p:ℝ)]

end Pollock.Projective
