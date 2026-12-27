module

public import Pollock.Canonical.Sites

/-! An integral vector of the original norm at each translated
    vertex. This is the bounded coordinate used for finiteness. -/
@[expose] public section
noncomputable section
namespace Pollock.Toric
open Orbit Pollock.Lattice Canonical
variable {p : ℕ} [Fact p.Prime] {m N : ℕ}

theorem ordinary_integral {k : Ad} (h : k ∈ K) (y : V ℤ_[p]) :
    ∃ z : V ℤ_[p], evalAt p k (raiseV y) = raiseV z := by
  let C := catalogue Hurwitz.standard (by decide : 1 ∣ 7410)
  have t : evalAt p k ∈ C.U p := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl|o
    · rw [level_two,dyadic_iff]
      simp
    let v : Hurwitz.Place := ⟨p,Fact.out,o⟩
    rw [level_odd Hurwitz.standard C (by decide) v,ite_eq_right v.prime.not_dvd_one]
    exact inK.mp h _ o
  obtain ⟨z,_,e⟩ := C.lattice (by decide) _ _ t y
    (fun d => ((Fact.out : p.Prime).not_dvd_one d).elim)
  exact ⟨z,e⟩

variable (S : Setup m N) (t : Axis N) (g : Hurwitz.G)

theorem at_prime (p : ℕ) [Fact p.Prime] (k : embed g * (t.val * pivot S) ∈ K) :
    ∃ z : V ℤ_[p], evalAt p (embed g) (over (initial N)) = raiseV z := by
  obtain ⟨y,_,e⟩ := S.valid p
  obtain ⟨z,w⟩ := ordinary_integral k y
  refine ⟨z,?_⟩
  change evalAt p (pivot S) (raiseV y) = over (initial N) at e
  have h : evalAt p t.val (over (initial N)) = over (initial N) := t.property p
  rwa [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,e,h] at w

theorem integralized (k : embed g * (t.val * pivot S) ∈ K) :
    ∃ y : V ℤ, sqn y = N ∧ ∀ p : ℕ, ∀ [Fact p.Prime],
      evalAt p (embed g) (over (initial N)) = over y := by
  obtain ⟨r,hr⟩ := all_rational g
  have loc (p : ℕ) [Fact p.Prime] :
      Orbit.Place (nrd r.a r.w) 1 1 (turn r.a r.w (initial N)) p := by
    obtain ⟨z,e⟩ := at_prime S t g p k
    rw [hr] at e
    refine ⟨1,z,one_dvd _,r.clear _ _ _ ?_,by simp [line]⟩
    rw [PadicInt.coe_one,scaling_one]
    exact e
  obtain ⟨y,hy,_⟩ := global_clear r.nonzero loc
  rw [Nat.cast_one,scaling_one] at hy
  refine ⟨y,?_,fun p _ => ?_⟩
  · have u := congrArg sqn hy
    have scale_norm (a : ℤ) : sqn (scale a y) = a^2*sqn y := by simp [sqn,scale];ring
    rw [scale_norm,turn_norm,initial_norm S.seed] at u
    exact mul_left_cancel₀ (pow_ne_zero _ r.nonzero) u
  rw [hr]
  change rotation _ _ (r.nz p) _ = _
  have w : turn (r.a:ℚ_[p]) (over r.w) (over (initial N)) =
      scale (nrd (r.a:ℚ_[p]) (over r.w)) (over y) := by
    rw [← int_turn,← int_norm,← hy]
    apply extV <;> simp [scale,over]
  change scale _ (turn _ _ _) = _
  rw [w,scales,inv_mul_cancel₀ (r.nz p),scaling_one]

end Pollock.Toric
