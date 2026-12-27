module

public import Pollock.Companion.Lifting
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! A constant number of residue triples, whatever the valuation of the target. -/
@[expose] public section
namespace Pollock.Table
open Companion

def Places := ([2,3,5,7] : List ℕ)

def width (p : ℕ) := if p = 2 then 3 else p/2 + 1

def orderAt (p n : ℕ) : ℕ :=
  if h : 1 < p ∧ 0 < n ∧ p ∣ n then orderAt p (n / p) + 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self h.2.1 h.1

theorem order_eq {p n : ℕ} [Fact p.Prime] (hn : n ≠ 0) :
    orderAt p n = multiplicity p n := by
  have pr := (Fact.out : p.Prime)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  rw [orderAt]
  split
  · rename_i h
    have e := Nat.mul_div_cancel' h.2.2
    have nz : n/p ≠ 0 := by intro t;rw [t,mul_zero] at e;omega
    rw [ih _ (Nat.div_lt_self h.2.1 h.1) nz]
    have H := Nat.multiplicity_mul (p:=p) pr.ne_zero nz
    rw [e,Nat.Prime.multiplicity_self] at H
    omega
  rename_i bad
  exact (multiplicity_eq_zero_of_not_dvd
    (fun t => bad ⟨pr.one_lt, Nat.pos_of_ne_zero hn, t⟩)).symm

def offset (p h a : ℕ) := (h - orderAt p a + 1)/2

def sample (p h a : ℕ) (i : Fin (width p)) := p ^ offset p h a * i.val

def Exact (p h m : ℕ) := p^h ∣ m ∧ ¬ p^(h+1) ∣ m

def Ready (p h n u v w : ℕ) :=
  u+v+w ≡ n [MOD p^(h+eps p)] ∧ (Exact p h u ∨ Exact p h v ∨ Exact p h w)

def TestAt (p n a b c : ℕ) :=
  ∃ t : Fin (eps p + 2), ∃ i j k : Fin (width p),
    let h := orderAt p n - t.val
    Ready p h n (a*(sample p h a i)^2) (b*(sample p h b j)^2) (c*(sample p h c k)^2)

instance (p n a b c : ℕ) : Decidable (TestAt p n a b c) := by
  unfold TestAt Ready Exact
  infer_instance

variable {p a b c n h u v w x y z : ℕ}

theorem width_suffices (hp : p ∈ Places) (x : ℕ) :
    ∃ i : Fin (width p), x^2 ≡ i.val^2 [MOD p^eps p] := by
  have f : ∀ j : Fin (p^eps p), ∃ i : Fin (width p), j.val^2 ≡ i.val^2 [MOD p^eps p] := by
    simp [Places] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> decide +kernel
  have pos : 0 < p := by simp [Places] at hp; omega
  obtain ⟨i,e⟩ := f ⟨x%(p^eps p),Nat.mod_lt _ (by positivity)⟩
  exact ⟨i,((Nat.mod_modEq x _).symm.pow 2).trans e⟩

theorem exact_congr (e : u ≡ v [MOD p^(h+eps p)]) (q : Exact p h u) : Exact p h v := by
  have pos : 1 ≤ eps p := by unfold eps;split <;> decide
  have d : p^(h+1) ∣ p^(h+eps p) := Nat.pow_dvd_pow p (by omega)
  have f : p^h ∣ p^(h+eps p) := Nat.pow_dvd_pow p (by omega)
  exact ⟨Nat.modEq_zero_iff_dvd.mp
    ((e.of_dvd f).symm.trans (Nat.modEq_zero_iff_dvd.mpr q.1)),
    fun t => q.2 (Nat.modEq_zero_iff_dvd.mp
      ((e.of_dvd d).trans (Nat.modEq_zero_iff_dvd.mpr t)))⟩

variable [Fact p.Prime]

theorem sample_term (hp : p ∈ Places) (d : p^h ∣ a*x^2) :
    ∃ i : Fin (width p), a*x^2 ≡ a*(sample p h a i)^2 [MOD p^(h+eps p)] := by
  by_cases zero : a=0 ∨ x=0
  · have pos : 0 < width p := by unfold width;split <;> omega
    refine ⟨⟨0,pos⟩,?_⟩
    rcases zero with rfl|rfl <;> simp [sample,Nat.ModEq]
  obtain ⟨ha,hx⟩ := not_or.mp zero
  have pos := (Fact.out : p.Prime).ne_zero
  have k : p ^ offset p h a ∣ x := by
    rw [multiplicity_dvd_iff_le hx]
    rw [multiplicity_dvd_iff_le (mul_ne_zero ha (pow_ne_zero _ hx)),
      Nat.multiplicity_mul ha (pow_ne_zero _ hx),Nat.multiplicity_pow] at d
    unfold offset
    rw [order_eq ha]
    omega
  have j : p^h ∣ a*(p ^ offset p h a)^2 := by
    rw [multiplicity_dvd_iff_le (mul_ne_zero ha
      (pow_ne_zero _ (pow_ne_zero _ pos))),Nat.multiplicity_mul ha
        (pow_ne_zero _ (pow_ne_zero _ pos)),Nat.multiplicity_pow,Nat.multiplicity_prime_pow]
    unfold offset
    rw [order_eq ha]
    omega
  obtain ⟨r,rfl⟩ := k
  obtain ⟨i,s⟩ := width_suffices hp r
  refine ⟨i,?_⟩
  rw [sample,mul_pow,mul_pow,← mul_assoc,← mul_assoc,pow_add]
  exact (s.mul_left' _).of_dvd (mul_dvd_mul_right j _)

theorem first_order (hn : n ≠ 0) (e : u+v+w=n) :
    ∃ r ≤ multiplicity p n, p^r ∣ u ∧ p^r ∣ v ∧ p^r ∣ w ∧
      (Exact p r u ∨ Exact p r v ∨ Exact p r w) := by
  let P := fun k : ℕ => ¬(p^k ∣ u ∧ p^k ∣ v ∧ p^k ∣ w)
  have m : P (multiplicity p n + 1) := by
    rintro ⟨x,y,z⟩
    have bad : p^(multiplicity p n + 1) ∣ n := by
      have dv := dvd_add (dvd_add x y) z
      rw [e] at dv
      exact dv
    have := (multiplicity_dvd_iff_le hn).mp bad
    omega
  have ex : ∃ k, P k := ⟨_,m⟩
  have s := Nat.find_spec ex
  have le := Nat.find_min' ex m
  have nz : Nat.find ex ≠ 0 := by intro t; rw [t] at s; exact s (by simp)
  obtain ⟨r,t⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have f : ¬P r := Nat.find_min ex (by omega)
  rw [t] at s
  unfold P at f s
  obtain ⟨x,y,z⟩ := not_not.mp f
  exact ⟨r,by omega,x,y,z,by unfold Exact;tauto⟩

end Pollock.Table
