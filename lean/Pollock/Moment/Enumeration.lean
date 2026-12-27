module

public import Pollock.Moment.Signs

/-! Layer by layer, the nested square-root bounds give the whole
    diagonal shell. The list contains exactly one copy of each row. -/
@[expose] public section
namespace Pollock.Moment.Paths

def layer (l d m : ℕ) (f : ℕ → ℕ → List Row) : List Row :=
  (List.range (Nat.sqrt (m/(l*d*d))+1)).flatMap fun i => f (d*i) (m-l*(d*i)^2)

theorem layer_iff {l d : ℕ} (hl : 0 < l) (hd : 0 < d)
    (m : ℕ) (f : ℕ → ℕ → List Row) (r : Row) (q : ℕ)
    (h : ∀ t k, r ∈ f t k → q = t) :
    r ∈ layer l d m f ↔ d ∣ q ∧ l*q^2 ≤ m ∧ r ∈ f q (m-l*q^2) := by
  have e (i : ℕ) : i ∈ List.range (Nat.sqrt (m/(l*d*d))+1) ↔ l*(d*i)^2 ≤ m := by
    rw [List.mem_range,Nat.lt_succ_iff,Nat.le_sqrt,Nat.le_div_iff_mul_le (by positivity)]
    ring_nf
  rw [layer,List.mem_flatMap]
  constructor
  · rintro ⟨i,hi,hr⟩
    rw [h _ _ hr]
    exact ⟨dvd_mul_right _ _,(e i).mp hi,hr⟩
  · rintro ⟨⟨i,rfl⟩,hi,hr⟩
    exact ⟨i,(e i).mpr hi,hr⟩

theorem layer_distinct {l d : ℕ} (hd : 0 < d) (m : ℕ)
    (f : ℕ → ℕ → List Row) (label : Row → ℕ)
    (h : ∀ t k r, r ∈ f t k → label r = t) (hf : ∀ t k, (f t k).Nodup) :
    (layer l d m f).Nodup :=
  distinct_range _ hd _ label (fun _ _ a => h _ _ _ a) (fun _ => hf _ _)

def last (c t x y m : ℕ) : List Row :=
  let z := c * Nat.sqrt (m/(26*c*c))
  if 26*z^2 = m then signsAt t x y z else []

def third (b c t x m : ℕ) := layer 19 b m (fun y k => last c t x y k)
def second (a b c t m : ℕ) := layer 15 a m (fun x k => third b c t x k)
def rows (o a b c m : ℕ) := layer 7410 o m (fun t k => second a b c t k)

variable {o a b c : ℕ}

theorem last_iff (hc : 0 < c) (t x y m : ℕ) (u i j k : ℤ) :
    (u,i,j,k) ∈ last c t x y m ↔
      u.natAbs = t ∧ i.natAbs = x ∧ j.natAbs = y ∧ c ∣ k.natAbs ∧
      26*k.natAbs^2 = m ∧ latticeTest u.natAbs i j k = true := by
  simp only [last]
  constructor
  · split
    · rename_i he
      intro hr
      obtain ⟨hu,hi,hj,hk,hh⟩ := (sign_iff _ _ _ _ _ _ _ _).mp hr
      rw [hk]
      exact ⟨hu,hi,hj,dvd_mul_right _ _,he,hh⟩
    · simp
  · rintro ⟨hu,hi,hj,⟨s,hs⟩,rfl,hh⟩
    rw [hs,show 26*(c*s)^2=26*c*c*(s*s) by ring,
      Nat.mul_div_cancel_left _ (by positivity), Nat.sqrt_eq,
      ite_eq_left (by ring),sign_iff]
    exact ⟨hu,hi,hj,hs,hh⟩

theorem third_iff (hb : 0 < b) (hc : 0 < c) (t x m : ℕ) (u i j k : ℤ) :
    (u,i,j,k) ∈ third b c t x m ↔
      u.natAbs = t ∧ i.natAbs = x ∧ b ∣ j.natAbs ∧ c ∣ k.natAbs ∧
      19*j.natAbs^2 + 26*k.natAbs^2 = m ∧ latticeTest u.natAbs i j k = true := by
  unfold third
  rw [layer_iff (by decide) hb _ _ _ j.natAbs (fun _ _ h => ((last_iff hc _ _ _ _ _ _ _ _).mp h).2.2.1),
    last_iff hc]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,_,h₅,h₆,h₇⟩
    exact ⟨h₃,h₄,h₁,h₅,by omega,h₇⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨h₃,by omega,h₁,h₂,rfl,h₄,by omega,h₆⟩

theorem second_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t m : ℕ) (u i j k : ℤ) :
    (u,i,j,k) ∈ second a b c t m ↔
      u.natAbs = t ∧ a ∣ i.natAbs ∧ b ∣ j.natAbs ∧ c ∣ k.natAbs ∧
      15*i.natAbs^2 + (19*j.natAbs^2 + 26*k.natAbs^2) = m ∧
      latticeTest u.natAbs i j k = true := by
  unfold second
  rw [layer_iff (by decide) ha _ _ _ i.natAbs
    (fun _ _ h => ((third_iff hb hc _ _ _ _ _ _ _).mp h).2.1),third_iff hb hc]
  constructor
  · rintro ⟨h₁,h₂,h₃,_,h₄,h₅,h₆,h₇⟩
    exact ⟨h₃,h₁,h₄,h₅,by omega,h₇⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨h₂,by omega,h₁,rfl,h₃,h₄,by omega,h₆⟩

theorem rows_iff (ho : 0 < o) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (m : ℕ)
    (u i j k : ℤ) :
    (u,i,j,k) ∈ rows o a b c m ↔
      o ∣ u.natAbs ∧ a ∣ i.natAbs ∧ b ∣ j.natAbs ∧ c ∣ k.natAbs ∧
      7410*u.natAbs^2 + (15*i.natAbs^2 + (19*j.natAbs^2 + 26*k.natAbs^2)) = m ∧
      latticeTest u.natAbs i j k = true := by
  unfold rows
  rw [layer_iff (by decide) ho _ _ _ u.natAbs
      (fun _ _ h => ((second_iff ha hb hc _ _ _ _ _ _).mp h).1),second_iff ha hb hc]
  constructor
  · rintro ⟨h₁,h₂,_,h₃,h₄,h₅,h₆,h₇⟩
    exact ⟨h₁,h₃,h₄,h₅,by omega,h₇⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨h₁,by omega,rfl,h₂,h₃,h₄,by omega,h₆⟩

theorem rows_distinct (ho : 0 < o) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (m : ℕ) :
    (rows o a b c m).Nodup := by
  apply layer_distinct ho _ _ (fun r => r.1.natAbs)
  · rintro t m ⟨u,i,j,k⟩ h
    exact ((second_iff ha hb hc _ _ _ _ _ _).mp h).1
  intro t m
  apply layer_distinct ha _ _ (fun r => r.2.1.natAbs)
  · rintro x m ⟨u,i,j,k⟩ h
    exact ((third_iff hb hc _ _ _ _ _ _ _).mp h).2.1
  intro x m
  apply layer_distinct hb _ _ (fun r => r.2.2.1.natAbs)
  · rintro y m ⟨u,i,j,k⟩ h
    exact ((last_iff hc _ _ _ _ _ _ _ _).mp h).2.2.1
  intro y m
  simp only [last]
  split
  · exact sign_distinct _ _ _ _
  · exact List.nodup_nil

end Pollock.Moment.Paths
