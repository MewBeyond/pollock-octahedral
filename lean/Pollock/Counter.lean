module

public import Pollock.Basic

/-! Population counts by parallel additions of disjoint binary fields.
    The mask is a geometric series. Its remainder bound excludes carries. -/
@[expose] public section
noncomputable section
namespace Pollock.Counter

open Finset

def mask (s n : ℕ) : ℕ := ((1 <<< (2*s*n))-1)/((1 <<< s)+1)

def combine (s n x : ℕ) :=
  (x &&& mask s n) + ((x >>> s) &&& mask s n)

def lane (s x i : ℕ) := x / 2^(s*i) % 2^s

def mass (s x n : ℕ) := ∑ i ∈ range n, lane s x i

theorem mask_formula (s n : ℕ) :
    mask s n*(2^s+1)+1 = 2^(2*s*n) := by
  have e : ∃ t : ℕ, t*(2^s+1)+1 = 2^(2*s*n) := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨t,h⟩ := ih
      refine ⟨t+(2^s-1)*2^(2*s*n),?_⟩
      have h' : 2^(2*s) = (2^s-1)*(2^s+1) + 1 := by
        rw [mul_comm 2 s,pow_mul]
        rw [Nat.sub_mul,one_mul]
        have ee := Nat.sub_add_cancel (Nat.le_mul_of_pos_left (2^s+1) (by positivity : 0 < 2^s))
        nlinarith only [ee]
      rw [Nat.mul_succ (2*s) n,pow_add,h']
      linarith only [h]
  obtain ⟨t,h⟩ := e
  unfold mask
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,← h,Nat.add_sub_cancel,
    Nat.mul_div_cancel _ (by positivity)]

theorem mask_small (s n : ℕ) : mask s n + mask s n < 2^(2*s*n) := by
  have e := mask_formula s n
  have g := Nat.mul_le_mul_left (mask s n) (show 2 ≤ 2^s+1 by
    have : 0 < 2^s := by positivity
    omega)
  omega

theorem mask_add (s i j : ℕ) :
    mask s (i+j) = mask s i + 2^(2*s*i)*mask s j := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^s+1 by positivity)
  have a := mask_formula s (i+j)
  rw [Nat.mul_add (2*s) i j,pow_add] at a
  linarith only [a,mask_formula s i,congrArg (fun z => 2^(2*s*i)*z) (mask_formula s j)]

theorem mask_low {s n i : ℕ} (h : i ≤ n) :
    mask s n % 2^(2*s*i) = mask s i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [mask_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by have := mask_small s i; omega)]

theorem mask_lane {s n i : ℕ} (h : i < n) :
    lane (2*s) (mask s n) i = 2^s-1 := by
  have e : mask s 1 = 2^s-1 := by
    have hm := mask_formula s 1
    rw [mul_one,mul_comm 2 s,pow_mul] at hm
    have h' : mask s 1+1 = 2^s := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^s+1 by positivity)
      linarith only [hm]
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.succ_eq_add_one,add_assoc,mask_add s i]
  unfold lane
  rw [Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (by have := mask_small s i; omega),zero_add]
  have he := mask_low (s := s) (n := 1+j) (i := 1) (by omega)
  rw [mul_one,e] at he
  exact he

theorem no_carry (s n x y : ℕ) {i : ℕ} (h : i ≤ n) :
    (x &&& mask s n) % 2^(2*s*i) + (y &&& mask s n) % 2^(2*s*i) < 2^(2*s*i) := by
  rw [Nat.and_mod_two_pow,Nat.and_mod_two_pow,mask_low h]
  exact (Nat.add_le_add Nat.and_le_right Nat.and_le_right).trans_lt (mask_small s i)

theorem field_extract (s n x : ℕ) {i : ℕ} (h : i < n) :
    lane (2*s) (x &&& mask s n) i = x / 2^(2*s*i) % 2^s := by
  have e := mask_lane (s := s) h
  unfold lane at e ⊢
  rw [Nat.and_div_two_pow,Nat.and_mod_two_pow,e,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (show s ≤ 2*s by omega))

theorem pair_lanes (s n x : ℕ) {i : ℕ} (h : i < n) :
    lane (2*s) (combine s n x) i = lane s x (2*i)+lane s x (2*i+1) := by
  have hc := no_carry s n x (x >>> s) h.le
  have ha := field_extract s n x h
  have hb := field_extract s n (x >>> s) h
  have hd : lane (2*s) (x &&& mask s n) i + lane (2*s) ((x >>> s) &&& mask s n) i <
      2^(2*s) := by
    rw [ha,hb,mul_comm 2 s,pow_mul 2 s 2]
    have e₁ := Nat.mod_lt (x / 2^(s*2*i)) (show 0 < 2^s by positivity)
    have e₂ := Nat.mod_lt ((x >>> s) / 2^(s*2*i)) (show 0 < 2^s by positivity)
    by_cases hs : s = 0
    · subst s
      simp [Nat.mod_one]
    · have hq := Nat.mul_le_mul_right (2^s) (show 2 ≤ 2^s from Nat.le_self_pow hs _)
      rw [sq]
      omega
  unfold lane at hd
  unfold combine lane
  rw [Nat.add_div_eq_of_add_mod_lt hc,Nat.add_mod,Nat.mod_eq_of_lt hd]
  unfold lane at ha hb
  rw [ha,hb,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← pow_add,
    show 2*s*i = s*(2*i) by ring, show s+s*(2*i) = s*(2*i+1) by ring]

theorem split_sum (n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (2*n), f i = ∑ i ∈ range n, (f (2*i)+f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2 = 2*n+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
      ih,Finset.sum_range_succ,add_assoc]

theorem mass_combine (s n x : ℕ) :
    mass (2*s) (combine s n x) n = mass s x (2*n) := by
  unfold mass
  rw [split_sum]
  exact sum_congr rfl (fun i hi => pair_lanes s n x (mem_range.mp hi))

theorem mass_mod (s x n : ℕ) :
    mass s x n ≡ x % 2^(s*n) [MOD 2^s-1] := by
  induction n with
  | zero => simp [mass,Nat.ModEq,Nat.mod_one]
  | succ n ih =>
    have e : 2^(s*n) ≡ 1 [MOD 2^s-1] := by
      rw [pow_mul]
      simpa only [one_pow] using (Nat.modEq_sub (show 1 ≤ 2^s from Nat.one_le_pow s 2 (by decide))).pow n
    rw [mass,sum_range_succ,Nat.mul_succ,pow_add,Nat.mod_mul]
    exact ih.add (by simpa only [one_mul,lane] using (e.mul_right (lane s x n)).symm)

def count (n x : ℕ) :=
  let a := combine 1 (16*n) x
  let b := combine 2 (8*n) a
  let c := combine 4 (4*n) b
  let d := combine 8 (2*n) c
  combine 16 n d % (2^32-1)

theorem mass_one (x n : ℕ) : mass 1 x n =
    ((range n).filter fun j => x.testBit j).card := by
  unfold mass
  rw [card_filter]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  unfold lane
  rw [one_mul,pow_one]
  split <;> omega

theorem mass_total (s n x : ℕ) :
    mass s x n % (2^s-1) = x % 2^(s*n) % (2^s-1) := mass_mod s x n

theorem combine_small (s n x : ℕ) : combine s n x < 2^(2*s*n) :=
  (Nat.add_le_add Nat.and_le_right Nat.and_le_right).trans_lt (mask_small s n)

theorem count_spec {n : ℕ} (hn : 32*n < 2^32-1) (x : ℕ) :
    count n x = ((range (32*n)).filter fun j => x.testBit j).card := by
  let a := combine 1 (16*n) x
  let b := combine 2 (8*n) a
  let c := combine 4 (4*n) b
  let d := combine 8 (2*n) c
  have e := mass_total 32 n (combine 16 n d)
  rw [Nat.mod_eq_of_lt (combine_small 16 n d)] at e
  have H : mass 32 (combine 16 n d) n = mass 1 x (32*n) := by
    calc
      _ = mass 16 d (2*n) := mass_combine 16 n d
      _ = mass 8 c (4*n) := by
        rw [show 4*n = 2*(2*n) by ring]
        exact mass_combine 8 (2*n) c
      _ = mass 4 b (8*n) := by
        rw [show 8*n = 2*(4*n) by ring]
        exact mass_combine 4 (4*n) b
      _ = mass 2 a (16*n) := by
        rw [show 16*n = 2*(8*n) by ring]
        exact mass_combine 2 (8*n) a
      _ = mass 1 x (32*n) := by
        rw [show 32*n = 2*(16*n) by ring]
        exact mass_combine 1 (16*n) x
  rw [H,mass_one,Nat.mod_eq_of_lt ((card_filter_le ..).trans_lt (by rwa [card_range]))] at e
  exact e.symm

def omitted (width x : ℕ) := ((1 <<< width)-1) ^^^ (x &&& ((1 <<< width)-1))

theorem omitted_bit (w x n : ℕ) :
    (omitted w x).testBit n = true ↔ n < w ∧ x.testBit n ≠ true := by
  simp only [omitted,Nat.testBit_xor,Nat.testBit_and,Nat.shiftLeft_eq,
    one_mul,Nat.testBit_two_pow_sub_one]
  by_cases h : n < w <;> cases hx : x.testBit n <;> simp [h]

noncomputable def holes (k w : ℕ) : Finset ℕ := by
  classical
  exact (range w).filter fun n => ¬ Rep k n

theorem holes_iff {k w n : ℕ} : n ∈ holes k w ↔ n < w ∧ ¬ Rep k n := by
  classical
  simp [holes]

theorem holes_card {w x k n : ℕ} (hw : w ≤ 32*n) (hn : 32*n < 2^32-1)
    (h : ∀ m < w, x.testBit m = true ↔ Rep k m) :
    (holes k w).card = count n (omitted w x) := by
  rw [count_spec hn]
  congr 1
  ext j
  rw [holes_iff,mem_filter,mem_range,omitted_bit]
  by_cases e : j < w
  · simp [e,e.trans_le hw,h j e]
  · simp [e]

end Pollock.Counter
