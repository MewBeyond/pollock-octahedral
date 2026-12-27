module

public import Pollock.Spin.Local

/-! A rational rotation stabilizes the given lattice almost
    everywhere. A finite exceptional set is constructed from the
    denominators of the nine entries and the similarity factor. -/
@[expose] public section
noncomputable section
namespace Pollock.Spin
open Pollock.Lattice Matrix Quaternion
open scoped Quaternion

variable {p : ℕ} [Fact p.Prime]

def whole (x : ℚ_[p]) := ∃ z : ℤ_[p], (z:ℚ_[p]) = x

theorem unit_int {n : ℕ} (hp : ¬ p ∣ n) : IsUnit (n:ℤ_[p]) := by
  apply unit_of_residue
  rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
  exact hp

theorem whole_rat {q : ℚ} (h : ¬p ∣ q.den) : whole (q:ℚ_[p]) := by
  obtain ⟨w,e⟩ := ((unit_int h).dvd : (q.den:ℤ_[p]) ∣ q.num)
  refine ⟨w,?_⟩
  rw [Rat.cast_def,eq_div_iff (Nat.cast_ne_zero.mpr q.den_ne_zero),mul_comm,
    ← PadicInt.coe_natCast,← PadicInt.coe_mul,← e,PadicInt.coe_intCast]

theorem lat_iff (hp : ¬p ∣ 7410) (x : E ℚ_[p]) :
    x ∈ lat p ↔ ∀ i, whole (x i) := by
  rw [lat_good]
  constructor
  · rintro ⟨w,_,rfl⟩ i
    exact ⟨arr w i,by fin_cases i <;> rfl⟩
  intro h
  choose y e using h
  have u : IsUnit (7410:ℤ_[p]) := unit_int hp
  refine ⟨point y,⟨u.dvd,u.dvd,u.dvd⟩,?_⟩
  funext i
  rw [← e]
  fin_cases i <;> rfl

theorem operates (hp : ¬p ∣ 7410) {B : A ℚ_[p]} (hw : ∀ i j, whole (B i j)) :
    ∀ x ∈ lat p, B *ᵥ x ∈ lat p := by
  intro x hx
  apply (lat_iff hp _).mpr
  intro i
  choose y e using (lat_iff hp _).mp hx
  choose v t using hw i
  refine ⟨∑ j, v j*y j,?_⟩
  simp only [PadicInt.coe_sum,PadicInt.coe_mul,e,t,mulVec,dotProduct]

variable (B : A ℚ)

def baseChange (p : ℕ) [Fact p.Prime] := (Rat.castHom ℚ_[p]).mapMatrix B

def denominator := 7410 * ∏ i, ∏ j, (B i j).den

theorem positive : 0 < denominator B := by
  have h (i : Fin 3) := Finset.prod_pos (s := Finset.univ) (fun j _ => (B i j).den_pos)
  exact Nat.mul_pos (by decide) (Finset.prod_pos fun i _ => h i)

def bad : Finset Nat.Primes :=
  (denominator B).primeFactors.preimage Subtype.val Nat.Primes.coe_nat_injective.injOn

local instance place (q : Nat.Primes) : Fact (q:ℕ).Prime := ⟨q.property⟩

theorem ordinary (h : Proper B) (v : Nat.Primes) (hv : v ∉ bad B) :
    moved (baseChange B v) (lat v) = lat v := by
  have hd : ¬(v:ℕ) ∣ denominator B := fun e => hv <| Finset.mem_preimage.mpr
    (Nat.mem_primeFactors.mpr ⟨v.property,e,(positive B).ne'⟩)
  have hp : ¬(v:ℕ) ∣ 7410 := fun e => hd (dvd_mul_of_dvd_left e _)
  have hw : ∀ i j, whole (baseChange B v i j) := by
    intro i j
    apply whole_rat (q := B i j)
    intro e
    apply hd
    apply dvd_mul_of_dvd_right
    apply dvd_trans _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact e.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  obtain ⟨a,t⟩ := h.exists_norm
  apply (t.map (Rat.castHom ℚ_[(v:ℕ)])).proper.stable (operates hp hw)
  exact operates hp (fun i j => hw j i)

end Pollock.Spin
