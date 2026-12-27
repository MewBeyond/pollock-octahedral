module

public import Pollock.Hurwitz.Lifts

/-! The two dyadic shells of the unit vertex. Coordinates are doubled,
    so the parity restriction includes the half-integral units. -/
@[expose] public section
noncomputable section
namespace Pollock.Hurwitz

abbrev Digits := Fin 5 × Fin 5 × Fin 5 × Fin 5

def value (a : Fin 5) : ℤ := (a.val:ℤ) - 2

def allowed (n : ℕ) (s : Digits) : Prop :=
  let a := value s.1
  let b := value s.2.1
  let c := value s.2.2.1
  let d := value s.2.2.2
  (a-d)%2 = 0 ∧ (b-d)%2 = 0 ∧ (c-d)%2 = 0 ∧ a^2+b^2+c^2+d^2 = 4*n

instance (n : ℕ) : DecidablePred (allowed n) := fun s => by
  unfold allowed
  dsimp only
  infer_instance

def decode (s : Digits) : H :=
  let a := value s.1
  let b := value s.2.1
  let c := value s.2.2.1
  let d := value s.2.2.2
  ⟨(a-d)/2,(b-d)/2,(c-d)/2,d⟩

theorem digits (n : ℕ) (s : Digits) (hs : allowed n s) :
    let x := decode s
    (2*x.a+x.d = value s.1 ∧ 2*x.b+x.d = value s.2.1 ∧
    2*x.c+x.d = value s.2.2.1 ∧ x.d = value s.2.2.2) ∧ size x = n := by
  dsimp only [allowed] at hs
  let x := decode s
  have h : 2*x.a+x.d = value s.1 ∧ 2*x.b+x.d = value s.2.1 ∧
      2*x.c+x.d = value s.2.2.1 ∧ x.d = value s.2.2.2 := by
    dsimp only [x,decode]
    omega
  refine ⟨h,?_⟩
  have e := hs.2.2.2
  rw [← h.1,← h.2.1,← h.2.2.1,← h.2.2.2] at e
  apply Int.ofNat_inj.mp
  rw [cast_size]
  change weight x = _
  unfold weight
  linarith

abbrev Shell (n : ℕ) := {x : H // size x = n}

def readDigits (n : ℕ) (s : {s // allowed n s}) : Shell n :=
  ⟨decode s.val,(digits n s.val s.property).2⟩

theorem value_inj : Function.Injective value := by
  intro i j h
  unfold value at h
  omega

theorem unique (n : ℕ) : Function.Injective (readDigits n) := by
  rintro ⟨s,hs⟩ ⟨t,ht⟩ h
  have e : decode s = decode t := congrArg Subtype.val h
  have p := (digits _ _ hs).1
  have q := (digits _ _ ht).1
  rw [e] at p
  apply Subtype.ext
  refine Prod.ext (value_inj (p.1.symm.trans q.1)) (Prod.ext
    (value_inj (p.2.1.symm.trans q.2.1)) (Prod.ext
      (value_inj (p.2.2.1.symm.trans q.2.2.1)) (value_inj (p.2.2.2.symm.trans q.2.2.2))))

theorem bound_digit (a : ℤ) (ha : a^2 ≤ 8) : ∃ i, value i = a := by
  have h : -2 ≤ a ∧ a ≤ 2 := by
    constructor
    · by_contra! h
      nlinarith [show a ≤ -3 by omega]
    · by_contra! h
      nlinarith [show 3 ≤ a by omega]
  exact ⟨⟨(a+2).toNat,by omega⟩,by unfold value; simp; omega⟩

theorem complete (n : ℕ) (hn : n ≤ 2) : Function.Surjective (readDigits n) := by
  rintro ⟨x,hx⟩
  have e : (2*x.a+x.d)^2+(2*x.b+x.d)^2+(2*x.c+x.d)^2+x.d^2 = 4*(n:ℤ) := by
    rw [← hx,cast_size]
    unfold weight
    ring
  have h := sq_nonneg (2*x.a+x.d)
  have j := sq_nonneg (2*x.b+x.d)
  have k := sq_nonneg (2*x.c+x.d)
  have l := sq_nonneg x.d
  obtain ⟨a,ha⟩ := bound_digit (2*x.a+x.d) (by linarith)
  obtain ⟨b,hb⟩ := bound_digit (2*x.b+x.d) (by linarith)
  obtain ⟨c,hc⟩ := bound_digit (2*x.c+x.d) (by linarith)
  obtain ⟨d,hd⟩ := bound_digit x.d (by linarith)
  have hp : allowed n (a,b,c,d) := by
    dsimp only [allowed]
    rw [ha,hb,hc,hd]
    exact ⟨by omega,by omega,by omega,e⟩
  refine ⟨⟨_,hp⟩,Subtype.ext ?_⟩
  change decode (a,b,c,d) = x
  dsimp only [decode]
  apply H.ext <;> simp [ha,hb,hc,hd]

theorem small_card (n : ℕ) (hn : n ≤ 2) : Nat.card (Shell n) =
    (Finset.univ.filter (allowed n)).card := by
  rw [← Nat.card_congr (Equiv.ofBijective (readDigits n) ⟨unique n,complete n hn⟩),
    Nat.card_eq_fintype_card,Fintype.card_subtype]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem two_shells : Nat.card (Shell 1) = 24 ∧ Nat.card (Shell 2) = 24 := by
  rw [small_card 1 (by decide),small_card 2 (by decide)]
  decide +kernel

end Pollock.Hurwitz
