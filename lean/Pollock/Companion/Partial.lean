module

public import Pollock.Companion.Cover

/-! Transport from partial local profiles. Every image test concerns the
    full modulus even if the low-digit condition stops early. -/
@[expose] public section
namespace Pollock.Companion

def Profile (g : Triple) (h n p m k : ℕ) : Prop :=
  let D := p^(m+1+eps p)
  ∀ r : Fin D, r.val ≡ n [MOD p^k] →
    ∃ x y z : Fin D, r.val ≡ h*g.F x.val y.val z.val [MOD D]

variable {g : Triple} {h p m k n r u : ℕ}

theorem Triple.congr {b x y z x' y' z' : ℕ} (g : Triple)
    (a : x ≡ x' [MOD b]) (d : y ≡ y' [MOD b]) (c : z ≡ z' [MOD b]) :
    g.F x y z ≡ g.F x' y' z' [MOD b] := by
  simp only [Triple.F,Nat.cast_id]
  exact (((a.pow 2).mul_left _).add ((d.pow 2).mul_left _)).add ((c.pow 2).mul_left _)

theorem rescale {D : ℕ} (hp : 0 < D) (x y z : Fin D) (u h : ℕ) (g : Triple) :
    ∃ a b c : Fin D, u^2*(h*g.F x.val y.val z.val) ≡ h*g.F a.val b.val c.val [MOD D] := by
  let reduce (d : ℕ) : Fin D := ⟨d%D,Nat.mod_lt _ hp⟩
  have red (d : ℕ) : d ≡ (reduce d).val [MOD D] := (Nat.mod_modEq ..).symm
  refine ⟨reduce (u*x.val),reduce (u*y.val),reduce (u*z.val),?_⟩
  apply Nat.ModEq.trans _ ((g.congr (red _) (red _) (red _)).mul_left h)
  unfold Nat.ModEq
  congr 1
  simp only [Triple.F,Nat.cast_id]
  ring

theorem Profile.transport (t : Profile g h n p m k) (hp : 1 < p) (hk : k ≤ m)
    (cop : u.Coprime p) (e : r ≡ u^2*n [MOD p^k]) : Check g h r p m := by
  intro i hi
  let D := p^(m+1+eps p)
  have one : 1 < D := one_lt_pow₀ hp (by omega)
  have div : p^k ∣ D := Nat.pow_dvd_pow p (by omega)
  have co : (u^2).Coprime D := (cop.pow_left 2).pow_right _
  obtain ⟨v,_,hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime co one
  have inv : u^2*v ≡ 1 [MOD D] := hv.trans (Nat.mod_eq_of_lt one).symm
  let j : Fin D := ⟨(v*i.val)%D,Nat.mod_lt _ (by omega)⟩
  have mul : u^2*j.val ≡ i.val [MOD D] := by
    apply ((Nat.mod_modEq (v*i.val) D).mul_left (u^2)).trans
    rw [← mul_assoc]
    simpa only [one_mul] using inv.mul_right i.val
  have hj : j.val ≡ n [MOD p^k] :=
    Nat.ModEq.cancel_left_of_coprime ((cop.pow_left 2).pow_right k).symm
      ((mul.of_dvd div).trans ((hi.of_dvd (Nat.pow_dvd_pow p hk)).trans e))
  obtain ⟨x,y,z,w⟩ := t j hj
  obtain ⟨a,b,c,w'⟩ := rescale (by omega : 0 < D) x y z u h g
  exact ⟨a,b,c,mul.symm.trans ((w.mul_left _).trans w')⟩

theorem Profile.direct (t : Profile g h n p m k) (hk : k ≤ m)
    (e : r ≡ n [MOD p^k]) : Check g h r p m := by
  intro i hi
  exact t i ((hi.of_dvd (Nat.pow_dvd_pow p hk)).trans e)

end Pollock.Companion
