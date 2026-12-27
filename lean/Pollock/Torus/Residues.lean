module

public import Pollock.LocalNorm
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! The five local residue lines of the Hamilton lattice, obtained directly
    from the three dot products, including the marked line at two. -/
@[expose] public section
noncomputable section
namespace Pollock.Lattice

def lineVector (p : ℕ) : V (ZMod p) :=
  match p with
  | 2 => ⟨1,1,0⟩
  | 3 => ⟨1,1,1⟩
  | 5 => ⟨0,1,2⟩
  | 13 => ⟨1,0,8⟩
  | 19 => ⟨1,3,16⟩
  | _ => ⟨0,0,0⟩

def coord (p : ℕ) (v : V (ZMod p)) := if p = 5 then v.y else v.x

def inLine (p : ℕ) (v : V (ZMod p)) :=
  ∃ c, v = scale c (lineVector p)

private theorem check_direction (p : ℕ) (h : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 13 ∨ p = 19) :
    coord p (lineVector p) = 1 ∧ sqn (lineVector p) = 0 ∧
    di (lineVector p) = 0 ∧ dj (lineVector p) = 0 ∧ dk (lineVector p) = 0 := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 6000000 in
private theorem check_rank (p : ℕ) (h : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 13 ∨ p = 19) :
    ∀ x y z : ZMod p,
      let w := (⟨x,y,z⟩ : V (ZMod p))
      let t := scale (coord p w) (lineVector p)
      di w = 0 ∧ dj w = 0 ∧ dk w = 0 → x = t.x ∧ y = t.y ∧ z = t.z := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

variable {p : ℕ} [Fact p.Prime]

theorem ramified_primes (h : p ∣ 7410) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 13 ∨ p = 19 := by
  have g := Nat.mem_primeFactors.mpr ⟨(Fact.out : p.Prime),h,by decide⟩
  rw [show Nat.primeFactors 7410 = {2,3,5,13,19} by decide +kernel] at g
  simpa using g

theorem direction (h : p ∣ 7410) :
    coord p (lineVector p) = 1 ∧ sqn (lineVector p) = 0 ∧
    di (lineVector p) = 0 ∧ dj (lineVector p) = 0 ∧ dk (lineVector p) = 0 := by
  exact check_direction p (ramified_primes h)

theorem residue_iff (h : p ∣ 7410) (v : V (ZMod p)) :
    di v = 0 ∧ dj v = 0 ∧ dk v = 0 ↔ inLine p v := by
  constructor
  · intro e
    have u := check_rank p (ramified_primes h)
    obtain ⟨i,j,k⟩ := u v.x v.y v.z e
    exact ⟨coord p v,extV i j k⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨_,_,i,j,k⟩ := direction h
    simp only [di,dj,dk,scale] at *
    refine ⟨?_,?_,?_⟩
    · linear_combination c*i
    · linear_combination c*j
    · linear_combination c*k

def modp (v : V ℤ_[p]) : V (ZMod p) :=
  ⟨PadicInt.toZMod v.x,PadicInt.toZMod v.y,PadicInt.toZMod v.z⟩

theorem reduced_zero (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ (p:ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

theorem index_local (h : p ∣ 7410) (x : ℤ_[p]) : (7410:ℤ_[p]) ∣ x ↔ (p:ℤ_[p]) ∣ x := by
  obtain ⟨d,e⟩ := h
  have hn : ¬p ∣ d := by
    intro hd
    have hs : Squarefree (7410:ℕ) := by decide +kernel
    have ht := hs p (show p*p ∣ 7410 by rw [e];exact mul_dvd_mul (dvd_refl _) hd)
    exact (Fact.out : p.Prime).1 ht
  have hu : IsUnit (d:ℤ_[p]) := by
    apply unit_of_residue
    rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
    exact hn
  rw [show (7410:ℤ_[p]) = p*d by exact_mod_cast e]
  constructor
  · exact fun t => dvd_trans (dvd_mul_right _ _) t
  · rintro ⟨y,rfl⟩
    obtain ⟨a,rfl⟩ := (hu.dvd : (d:ℤ_[p]) ∣ y)
    exact ⟨a,mul_assoc _ _ _ |>.symm⟩

theorem local_line (h : p ∣ 7410) (v : V ℤ_[p]) :
    good v ↔ inLine p (modp v) := by
  rw [good,← residue_iff h,index_local h,index_local h,index_local h,
    ← reduced_zero,← reduced_zero,← reduced_zero]
  simp only [di,dj,dk,modp,map_add,map_mul,map_neg,map_ofNat,map_sub]

theorem unobstructed (h : ¬p ∣ 7410) (v : V ℤ_[p]) : good v := by
  have u : IsUnit (7410:ℤ_[p]) := by
    apply unit_of_residue
    rw [map_ofNat,← Nat.cast_ofNat,ne_eq,ZMod.natCast_eq_zero_iff]
    exact h
  exact ⟨u.dvd,u.dvd,u.dvd⟩

end Pollock.Lattice
