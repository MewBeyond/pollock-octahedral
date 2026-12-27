module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Tactic.FieldSimp

public import Pollock.Gram.CRT

/-! Dirichlet's theorem and a simultaneous quadratic residue. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
variable {g h e k t a p m : ℕ}

theorem OddPart.prime (u : OddPart g h e k) :
    ∃ t p : ℕ, (t=1 ∨ t=2 ∧ e=1) ∧ p.Prime ∧ Odd p ∧ h*(e*k) < p ∧
      (t:ℤ)*p ≡ -(g:ℤ) [ZMOD (k:ℤ)] ∧
      (t:ℤ)*p ≡ 22*g [ZMOD (h:ℤ)] ∧
      jacobiSym (-((h:ℤ)*(e*k))) p = 1 := by
  obtain ⟨t,a,te,ra,f⟩ := u.choose
  have tt : t=1 ∨ t=2 := by tauto
  obtain ⟨x,co,α,β,γ⟩ := u.crt tt ra
  have pos := u.split.part.facts.2.1
  have pk : 0 < k := Nat.pos_of_mul_pos_left u.split.pos
  obtain ⟨p,lt,pr,v⟩ := Nat.forall_exists_prime_gt_and_zmodEq (h*(e*k)) (by positivity) co
  push_cast at v
  have hk := ((v.of_dvd ((dvd_mul_right _ _).trans (dvd_mul_right _ _))).mul_left (t:ℤ)).trans α
  have hh := ((v.of_dvd ((dvd_mul_left _ _).trans (dvd_mul_right _ _))).mul_left (t:ℤ)).trans β
  have p8 := (v.of_dvd (dvd_mul_left _ _)).trans γ
  unfold Int.ModEq at p8
  have z : p%8=a := by omega
  exact ⟨t,p,te,pr,Nat.odd_iff.mpr (by omega),lt,hk,hh,f _ z (u.symbol tt hk hh)⟩

theorem root_odd (pr : p.Prime) (op : Odd p) (hm : 0 < h*m) (lt : h*m < p)
    (j : jacobiSym (-((h:ℤ)*m)) p = 1) :
    ∃ b : ℤ, Odd b ∧ (p:ℤ) ∣ (h:ℤ)+m*b^2 := by
  have unit : ((h*m:ℕ):ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun dv => lt.not_ge (Nat.le_of_dvd hm dv)
  let : Fact p.Prime := ⟨pr⟩
  have nz : (m:ZMod p) ≠ 0 := by
    intro z
    apply unit
    rw [Nat.cast_mul,z,mul_zero]
  obtain ⟨v,w⟩ := ZMod.isSquare_of_jacobiSym_eq_one j
  push_cast at w
  have ex : ∃ a : ℤ, (p:ℤ) ∣ (h:ℤ)+m*a^2 := by
    refine ⟨((v / m).val:ℤ),?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    apply mul_right_cancel₀ nz
    rw [zero_mul]
    calc
      _ = h*m+v*v := by field_simp
      _ = 0 := by rw [← w];ring
  obtain ⟨b,hb⟩ := ex
  rcases Int.even_or_odd b with ev|od
  · refine ⟨b+p,ev.add_odd (by exact_mod_cast op),?_⟩
    rw [show (h:ℤ)+m*(b+p)^2 = (h:ℤ)+m*b^2+p*(m*(2*b+p)) by ring]
    exact dvd_add hb (dvd_mul_right _ _)
  exact ⟨b,od,hb⟩

theorem two_unit (op : Odd p) : IsCoprime 2 (p:ℤ) := by
  simpa using (Nat.coprime_two_left.mpr op).isCoprime

end Pollock.Gram
