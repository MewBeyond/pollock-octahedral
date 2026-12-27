module

public import Pollock.Waibel
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Counting primitive bottom rows. For fixed d = gcd(c,N), the first
    coordinate is d times a unit modulo N/d. Each unit modulo d has
    exactly N/d possible lifts in the second coordinate. -/
@[expose] public section
noncomputable section
namespace Pollock.Waibel

abbrev First (N d : ℕ) := {x : ℕ // x < N ∧ N.gcd x = d}
abbrev Second (N d : ℕ) := {y : ℕ // y < N ∧ d.Coprime y}
abbrev Bottom (N d : ℕ) := First N d × Second N d

variable {N d : ℕ}

theorem left_card (hN : 0 < N) (hd : d ∣ N) :
    Nat.card (First N d) = (N/d).totient := by
  have hp : 0 < d := Nat.pos_of_dvd_of_pos hd hN
  have e : d*(N/d) = N := Nat.mul_div_cancel' hd
  have e' : N/d*d = N := (Nat.mul_comm _ _).trans e
  rw [Nat.totient_eq_card_lt_and_coprime]
  let f : First N d → {x : ℕ // x < N/d ∧ (N/d).Coprime x} :=
    fun x => ⟨x.val/d,(Nat.div_lt_iff_lt_mul hp).mpr (e'.symm ▸ x.property.1 : x.val < _),by
      have t := Nat.coprime_div_gcd_div_gcd
        (Nat.gcd_pos_of_pos_left x.val hN)
      rw [x.property.2] at t
      exact t⟩
  let g : {x : ℕ // x < N/d ∧ (N/d).Coprime x} → First N d :=
    fun x => ⟨d*x.val,lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left x.property.1 hp) e,by
      apply Eq.trans (congrArg (fun n => Nat.gcd n (d*x.val)) e.symm)
      rw [Nat.gcd_mul_left,x.property.2.gcd_eq_one,Nat.mul_one]⟩
  refine Nat.card_congr (show First N d ≃ {x : ℕ // x < N/d ∧ (N/d).Coprime x} from
    ⟨f,g,?_,?_⟩)
  · intro x
    have hx := Nat.gcd_dvd_right N x.val
    rw [x.property.2] at hx
    exact Subtype.ext (Nat.mul_div_cancel' hx)
  · intro x
    exact Subtype.ext (Nat.mul_div_cancel_left _ hp)

theorem right_card (hN : 0 < N) (hd : d ∣ N) :
    Nat.card (Second N d) = d.totient*(N/d) := by
  have hp : 0 < d := Nat.pos_of_dvd_of_pos hd hN
  have e : d*(N/d) = N := Nat.mul_div_cancel' hd
  have e' : N/d*d = N := (Nat.mul_comm _ _).trans e
  rw [Nat.totient_eq_card_lt_and_coprime,← Nat.card_fin (N/d),← Nat.card_prod]
  let f : Second N d → Second d d × Fin (N/d) := fun y =>
    (⟨y.val%d,Nat.mod_lt _ hp,by
      unfold Nat.Coprime
      rw [Nat.gcd_comm,← Nat.gcd_rec]
      exact y.property.2⟩,
     ⟨y.val/d,(Nat.div_lt_iff_lt_mul hp).mpr (lt_of_lt_of_eq y.property.1 e'.symm)⟩)
  let g : Second d d × Fin (N/d) → Second N d := fun x =>
    ⟨x.1.val+d*x.2.val,by
      have a := Nat.mul_le_mul_left d x.2.isLt
      change d * (x.2.val+1) ≤ d * (N/d) at a
      rw [e,Nat.mul_add,Nat.mul_one] at a
      have b := x.1.property.1
      omega,by
      unfold Nat.Coprime
      rw [mul_comm d,Nat.gcd_add_mul_right_right]
      exact x.1.property.2⟩
  refine Nat.card_congr (show Second N d ≃ Second d d × Fin (N/d) from ⟨f,g,?_,?_⟩)
  · intro y
    exact Subtype.ext (Nat.mod_add_div y.val d)
  · intro y
    apply Prod.ext
    · apply Subtype.ext
      exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt y.1.property.1)
    · apply Fin.ext
      change (y.1.val+d*y.2.val)/d = _
      rw [add_comm,Nat.mul_add_div hp,Nat.div_eq_of_lt y.1.property.1,Nat.add_zero]

theorem primitive_rows (hN : 0 < N) (hd : d ∣ N) :
    Nat.card (Bottom N d) = (N/d).totient*(d.totient*(N/d)) := by
  rw [Nat.card_prod,left_card hN hd,right_card hN hd]

def dualIndex (j : Fin 64) := (⟨63-j.val,by omega⟩ : Fin 64)

theorem complement (j : Fin 64) :
    29640/divisor j = divisor (dualIndex j) :=
  (by decide +kernel : ∀ i : Fin 64, 29640/divisor i = divisor (dualIndex i)) j

theorem complete {d : ℕ} (hd : d ∣ 29640) : ∃ j : Fin 64, d = divisor j := by
  have small {n : ℕ} (h : n < 173) (h' : n ∣ 29640) : ∃ j : Fin 64, n = divisor j :=
    (by decide +kernel : ∀ k : Fin 173, k.val ∣ 29640 → ∃ j : Fin 64, k.val = divisor j)
      ⟨n,h⟩ h'
  by_cases a : d < 173
  · exact small a hd
  have e := Nat.mul_div_cancel' hd
  have b : 29640/d < 173 := by
    by_contra! h
    have w := Nat.mul_le_mul (le_of_not_gt a) h
    omega
  obtain ⟨j,hj⟩ := small b (Nat.div_dvd_of_dvd hd)
  exact ⟨dualIndex j,by rw [← complement,← hj,Nat.div_div_self hd (by decide)]⟩

def tot (j : Fin 64) :=
  (2^(j.val%4-1)) * 2^(j.val/4%2) * 4^(j.val/8%2) * 12^(j.val/16%2) * 18^(j.val/32)

theorem local_tot (j : Fin 64) : (divisor j).totient = tot j := by
  have split : ∀ i : Fin 64,
      (2^(i.val%4)).Coprime (3^(i.val/4%2)) ∧
      (2^(i.val%4)*3^(i.val/4%2)).Coprime (5^(i.val/8%2)) ∧
      (2^(i.val%4)*3^(i.val/4%2)*5^(i.val/8%2)).Coprime (13^(i.val/16%2)) ∧
      (2^(i.val%4)*3^(i.val/4%2)*5^(i.val/8%2)*13^(i.val/16%2)).Coprime (19^(i.val/32)) := by
    decide +kernel
  obtain ⟨a,b,c,d⟩ := split j
  have binary : ∀ i : Fin 4, (2^i.val).totient = 2^(i.val-1) := by decide +kernel
  have odd (p k : ℕ) (hp : p.Prime) (hk : k ≤ 1) :
      (p^k).totient = (p-1)^k := by
    interval_cases k <;> simp [Nat.totient_one,Nat.totient_prime hp]
  unfold divisor tot
  rw [Nat.totient_mul d,Nat.totient_mul c,Nat.totient_mul b,Nat.totient_mul a,
    binary ⟨j.val%4,by omega⟩,odd 3 _ (by decide) (by omega),
    odd 5 _ (by decide) (by omega),odd 13 _ (by decide) (by omega),
    odd 19 _ (by decide) (by omega)]

theorem local_counts (j : Fin 64) :
    Nat.card (Bottom 29640 (divisor j)) = count j * Nat.card (ZMod 29640)ˣ := by
  have base : Nat.totient 29640 = tot 63 := local_tot 63
  rw [primitive_rows (by decide) (all_rows.2.2 j),complement,local_tot,local_tot,
    Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,base]
  exact (by decide +kernel : ∀ i : Fin 64, tot (dualIndex i)*(tot i*divisor (dualIndex i)) =
    count i * tot 63) j

theorem coset_card (j : Fin 64) {ι : Type} (e : (ι × (ZMod 29640)ˣ) ≃ Bottom 29640 (divisor j)) :
    Nat.card ι = count j := by
  have a := Nat.card_congr e
  rw [Nat.card_prod,local_counts] at a
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos a

end Pollock.Waibel
