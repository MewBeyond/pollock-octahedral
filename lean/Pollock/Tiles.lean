module

public import Pollock.Words

/-! Tile, bucket and storage invariants for the word verification.
    The statements allow a source to omit any number of genuine triples. -/
@[expose] public section
namespace Pollock.Words

def candidate (l r c pair : ℕ) :=
  (l+1)/2 ≤ c ∧ c < r ∧ l-c ≤ pair ∧ pair < min (c+1) (r-c)

theorem tile (l r c pair : ℕ) :
    candidate l r c pair ↔ pair ≤ c ∧ l ≤ pair+c ∧ pair+c < r := by
  unfold candidate
  omega

theorem bucket {l r c pair limit : ℕ} (h : candidate l r c pair)
    (hr : r ≤ limit+1) :
    pair ≤ limit/2 ∧ 2^27*(pair/2^27)+pair%2^27 = pair ∧
    pair%2^27 < 2^32 ∧ pair+c-l < r-l := by
  rw [tile] at h
  omega

theorem gap_index (i : ℕ) : i ≤ oct i := by
  induction i with
  | zero => simp
  | succ i ih => rw [oct_succ]; omega

theorem term_index (p : Bool) (i : ℕ) : i ≤ term p i :=
  (Nat.le_add_right i p.toNat).trans (gap_index _)

theorem term_limit {i : ℕ} (h : oct i ≤ 10^14) : i ≤ 53132 := by
  have mono : Monotone oct := by
    apply monotone_nat_of_le_succ
    intro j
    rw [oct_succ]
    omega
  by_contra! he
  have hi : 10^14 < oct 53133 := by decide +kernel
  have hu := mono (show 53133 ≤ i by omega)
  omega

theorem safe_evaluation {i : ℕ} (h : i ≤ 53133) : 2*i^3+i < 2^64 :=
  (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 3)) h).trans_lt
    (by decide +kernel)

theorem halo {i base d : ℕ} (hi : base+2^19 ≤ i) (hd : d ≤ 2^25) :
    base ≤ i-d/64 ∧ (d%64 ≠ 0 → base < i-d/64) := by omega

theorem history {a i : ℕ} (h : 10^8 ≤ a) (hi : a/64 ≤ i) :
    (a/64*64-2^25)/64 + 2^19 ≤ i := by omega

/-- Every emitted bit is indexed by a tile, one term and an eligible pair.
    The origin is expressed in words. A physical array can be zero-extended. -/
def Source (p : Bool) (base : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i j, (f i).testBit j = true → j < 64 ∧
    ∃ l r x y z, candidate l r (term p z) (term p x+term p y) ∧
      term p x+term p y+term p z-l = 64*(base+i)+j-l ∧
      l ≤ 64*(base+i)+j

variable {p : Bool} {base i j d k : ℕ} {f : ℕ → ℕ}

theorem source_bit (h : Source p base f) (e : (f i).testBit j = true) :
    (packed p (base+i)).testBit j = true := by
  obtain ⟨hj,l,r,x,y,z,t,v,w⟩ := h i j e
  rw [tile] at t
  have a := term_index p x
  have b := term_index p y
  have c := term_index p z
  rw [packed,Nat.testBit_ofBits,dite_eq_left hj,tripleBit,decide_eq_true_eq]
  dsimp
  refine ⟨⟨x,by omega⟩,⟨y,by omega⟩,⟨z,by omega⟩,t.1,?_⟩
  dsimp
  omega

private theorem read_head {i q r : ℕ} (h : Source p base f) (hi : q ≤ i)
    (e : (((f (i-q) <<< r) % (2^64))).testBit j = true) :
    (((packed p (base+i-q) <<< r) % (2^64))).testBit j = true := by
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq] at e ⊢
  rw [show base+i-q = base+(i-q) by omega]
  exact ⟨e.1,e.2.1,source_bit h e.2.2⟩

theorem shift_embedding (h : Source p base f) (e : (shifted f i d).testBit j = true) :
    (shifted (packed p) (base+i) d).testBit j = true := by
  unfold shifted at e ⊢
  dsimp only at e ⊢
  split at e
  next => simp at e
  next hg =>
    rw [ite_eq_right (by omega : ¬ base+i < d/64)]
    split at e
    next =>
      have u := read_head h (by omega : d/64 ≤ i) e
      split
      · exact u
      · rw [Nat.testBit_or,Bool.or_eq_true]
        exact Or.inl u
    next hl =>
      rw [ite_eq_right (by omega : ¬ (d%64 = 0 ∨ base+i = d/64)),Nat.testBit_or,Bool.or_eq_true]
      rw [Nat.testBit_or,Bool.or_eq_true] at e
      rcases e with e|e
      · exact Or.inl (read_head h (by omega) e)
      · right
        rw [Nat.testBit_shiftRight] at e ⊢
        rw [show base+i-d/64-1 = base+(i-d/64-1) by omega]
        exact source_bit h e

theorem early_stop (h : Source p base f) (hk : k ≤ count p)
    (e : (merge p f i k).testBit j = true) :
    (merge p (packed p) (base+i) (count p)).testBit j = true := by
  have g : (merge p (packed p) (base+i) k).testBit j = true := by
    clear hk
    induction k with
    | zero => simp [merge] at e
    | succ k ih =>
      rw [merge,Nat.testBit_or,Bool.or_eq_true] at e ⊢
      exact e.imp ih (shift_embedding h)
  clear e
  suffices ∀ n, k ≤ n → (merge p (packed p) (base+i) n).testBit j = true from this _ hk
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact g
  | succ n _ ih =>
    rw [merge,Nat.testBit_or,Bool.or_eq_true]
    exact Or.inl ih


/-- An accepting word in a local buffer. The witness k can be any prefix,
    including the fixed prefix used by the denser implementation. -/
def LocalTests (p : Bool) (a b : ℕ) : Prop :=
  ∀ i, a/64 ≤ i → i ≤ b/64 →
    ∃ base f k, base ≤ i ∧ Source p base f ∧ k ≤ count p ∧
      (merge p f (i-base) k &&& needed a b i) = needed a b i

theorem mask_bit {a b : ℕ} : (needed a b i).testBit j = true ↔
    j < 64 ∧ a ≤ 64*i+j ∧ 64*i+j ≤ b ∧ 64*i+j ≠ 172398398 := by
  by_cases e : j < 64
  · simp [needed,e]
  · simp [needed,Nat.testBit_ofBits,e]

theorem mask_accept {v mask : ℕ} : v &&& mask = mask ↔
    ∀ j : ℕ, mask.testBit j = true → v.testBit j = true := by
  constructor
  · intro h j he
    have e := congrArg (fun t : ℕ => t.testBit j) h
    simpa only [Nat.testBit_and,he,Bool.and_true] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases e : mask.testBit j with
    | false => simp
    | true => simp [h j e]

theorem local_to_global {a b : ℕ} (h : LocalTests p a b) : Tests p a b := by
  intro i hi hu
  obtain ⟨base,f,k,hb,hs,hk,hm⟩ := h i hi hu
  rw [mask_accept] at hm ⊢
  intro j hj
  have e := early_stop hs hk (hm j hj)
  rwa [Nat.add_sub_of_le hb] at e

theorem tests_iff {a b : ℕ} : Tests p a b ↔
    ∀ i j, j < 64 → a ≤ 64*i+j → 64*i+j ≤ b → 64*i+j ≠ 172398398 →
      (merge p (packed p) i (count p)).testBit j = true := by
  constructor
  · intro h i j hj ha hb e
    exact mask_accept.mp (h i (by omega) (by omega)) j
      (mask_bit.mpr ⟨hj,ha,hb,e⟩)
  · intro h i _ _
    rw [mask_accept]
    intro j he
    obtain ⟨hj,ha,hb,e⟩ := mask_bit.mp he
    exact h i j hj ha hb e

/-- Adjacent segments can share a partial word. Each test concerns its mask. -/
theorem concat {a b c : ℕ} (h₁ : Tests p a b) (h₂ : Tests p (b+1) c) :
    Tests p a c := by
  rw [tests_iff] at h₁ h₂ ⊢
  intro i j hj ha hc e
  rcases le_or_gt (64*i+j) b with t|t
  · exact h₁ i j hj ha t e
  · exact h₂ i j hj t hc e

def Transcript (p : Bool) : ℕ → List ℕ → ℕ → Prop
  | a, [], b => LocalTests p a b
  | a, x::xs, b => a ≤ x ∧ LocalTests p a x ∧ Transcript p (x+1) xs b

theorem accepted {a b : ℕ} {cuts : List ℕ} (h : Transcript p a cuts b) : Tests p a b := by
  induction cuts generalizing a with
  | nil => exact local_to_global h
  | cons x xs ih => exact concat (local_to_global h.2.1) (ih h.2.2)

end Pollock.Words
