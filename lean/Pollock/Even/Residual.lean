module

public import Pollock.Even.Prime
public import Pollock.Sharp.Reduction

/-! A choice of three consecutive representatives removes the parity line
    without introducing an unramified quadratic algebra at two. -/
@[expose] public section
namespace Pollock.Even
open Sharp

def admissible (m : ℕ) := m%8 = 2 ∨ m%8 = 4

theorem select {a b c j k l : ℕ} (ha : a%2 = 0)
    (h : 3*a = 3*b+12*j+2+8*k) (h' : 3*b = 3*c+12*j+2+8*l) :
    admissible a ∨ admissible b ∨ admissible c := by
  unfold admissible
  omega

theorem step {n p u a b : ℕ} (hp : 0 < p)
    (hu : n = centre p + oct u + 4*p*a) (hv : n = centre p + oct (u+8*p) + 4*p*b) :
    3*a = 3*b + 12*u^2 + 2 + 8*(12*u*p + 32*p^2) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 4*p by positivity)
  have ha := triple u
  have hb := triple (u+8*p)
  unfold raw at ha hb
  linarith only [hu,hv,ha,hb]

theorem progress {p u : ℕ} (hp : p.Prime) (hl : 5 ≤ p) :
    oct (u+8*p) ≡ oct u [MOD 8*p] := by
  have c : Nat.Coprime (8*p) 3 :=
    Nat.Coprime.mul_left (by decide) ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega))
  have h : u+8*p ≡ u [MOD 8*p] := by
    simp [Nat.ModEq]
  have he := raw_congr h
  rw [← triple,← triple] at he
  exact he.cancel_left_of_coprime c

theorem lift_residual {n p u M : ℕ} (hl : 100 ≤ p)
    (lo : 46296*p^3 + 48*p + 4*p*M ≤ n) (hi : n ≤ 50580*p^3)
    (hu : u ≤ 24*p) (h : oct u ≡ n-centre p [MOD 8*p]) :
    ∃ m, n = centre p + oct u + 4*p*m ∧ m%2 = 0 ∧
      M ≤ m ∧ m < 3375*p^2 := by
  have pp : 0 < p := by omega
  have ho : 3*oct u ≤ 2*(24*p)^3+24*p := by
    rw [triple]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 3)) hu
  have hmin : centre p + oct u + 4*p*M ≤ n := by
    unfold centre
    linarith only [ho,lo,pp]
  have hw := h.add_left (centre p)
  rw [Nat.add_sub_of_le (by omega : centre p ≤ n)] at hw
  obtain ⟨w,hx⟩ := (Nat.modEq_iff_dvd' (by omega : centre p + oct u ≤ n)).mp hw
  have e : n = centre p + oct u + 4*p*(2*w) := by
    rw [show 4*p*(2*w) = 8*p*w by ring]
    omega
  have em : M ≤ 2*w := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4*p)
    omega
  have eb : 2*w < 3375*p^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4*p)
    unfold centre at e
    linarith only [e,hi,Nat.zero_le (oct u),pp]
  exact ⟨2*w,e,by omega,em,eb⟩

theorem prime_residual {n p M : ℕ} (hp : p.Prime) (hl : 100 ≤ p)
    (lo : 46296*p^3 + 48*p + 4*p*M ≤ n) (hi : n ≤ 50580*p^3)
    (ns : ¬ IsSquare (-(normD n:ZMod p))) :
    ∃ u m : ℕ, n = centre p + oct u + 4*p*m ∧ admissible m ∧
      M ≤ m ∧ m < 3375*p^2 ∧ 0 < u := by
  have hn : centre p ≤ n := by unfold centre; omega
  have hw : n-centre p ≡ n [MOD p] := by
    have hm : centre p ≡ 0 [MOD p] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨37080*p^2+40,by unfold centre; ring⟩
    have he := hm.add_right (n-centre p)
    rw [Nat.add_sub_of_le hn,zero_add] at he
    exact he.symm
  obtain ⟨u,hu0,hu,h⟩ := oct_prime hp (by omega) ns hw
  have h' := (progress (u := u) hp (by omega)).trans h
  have h'' := (progress (u := u+8*p) hp (by omega)).trans h'
  obtain ⟨a,ua,ha,la,ra⟩ := lift_residual hl lo hi (by omega : u ≤ 24*p) h
  obtain ⟨b,ub,_,lb,rb⟩ := lift_residual hl lo hi (by omega : u+8*p ≤ 24*p) h'
  obtain ⟨c,uc,_,lc,rc⟩ := lift_residual hl lo hi (by omega : u+8*p+8*p ≤ 24*p) h''
  have e := step hp.pos ub uc
  have he : 3*b = 3*c + 12*u^2 + 2 + 8*(36*u*p + 224*p^2) := by
    rw [e]
    ring
  rcases select ha (step hp.pos ua ub) he with ta | tb | tc
  · exact ⟨u,a,ua,ta,la,ra,hu0⟩
  · exact ⟨u+8*p,b,ub,tb,lb,rb,by omega⟩
  · exact ⟨u+8*p+8*p,c,uc,tc,lc,rc,by omega⟩

theorem seven_of_form {F : LFamily} (gm : PrimeIdeal) (g : SquarefreeGRH F)
    (hq : ∀ m : ℕ, admissible m → 9*10^21 ≤ m → ByForm m)
    (n : ℕ) (hn : 135*10^32 ≤ n) : PositiveSeven n := by
  obtain ⟨p,hp,hl,lo,hi,ns⟩ := scale gm g n hn
  have e : 46296*p^3 + 48*p + 4*p*(9*10^21) ≤ n := by
    have t := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hl 2)
    linarith only [lo,t,hp.pos]
  obtain ⟨u,m,h,ho,hmin,hmax,hu⟩ := prime_residual hp (by omega) e hi ns
  exact assemble h hu hmax (hq m ho hmin)

end Pollock.Even
