module

public import Pollock.Gram.Prime

/-! Integral construction for a target with the small square factors removed. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
variable {g h m e k : ℕ}

theorem OddPart.params (u : OddPart g h e k) :
    ∃ a b c, Params g h (e*k) a b c := by
  obtain ⟨t,p,te,pr,op,lt,hk,hh,j⟩ := u.prime
  have pg := u.split.part.facts.1
  have ph := u.split.part.facts.2.1
  have pm := u.split.pos
  rw [← Nat.cast_mul] at j
  obtain ⟨b,ob,dv⟩ := root_odd pr op (Nat.mul_pos ph pm) lt j
  push_cast at dv
  have dm : (e:ℤ)*k ∣ (t:ℤ)*p+g := by
    have dk : (k:ℤ) ∣ (t:ℤ)*p+g := by simpa using hk.symm.dvd
    rcases u.small with rfl|rfl
    · rw [Nat.cast_one,one_mul];exact dk
    have t1 : t=1 := by omega
    rw [t1,Nat.cast_one,one_mul] at dk ⊢
    rw [Nat.cast_ofNat]
    exact (two_unit u.odd).mul_dvd
      (even_iff_two_dvd.mp ((show Odd (p:ℤ) by exact_mod_cast op).add_odd (by
        exact_mod_cast u.split.part.facts.2.2.1))) dk
  have dt : (t:ℤ)*p ∣ (h:ℤ)+(e*k)*b^2 := by
    rcases te with rfl|⟨rfl,rfl⟩
    · rw [Nat.cast_one,one_mul];exact dv
    rw [Nat.cast_ofNat]
    apply (two_unit op).mul_dvd _ dv
    rw [Nat.cast_one,one_mul]
    have oh : Odd (h:ℤ) := by exact_mod_cast u.split.part.facts.2.2.2.1
    have ok : Odd (k:ℤ) := by exact_mod_cast u.odd
    exact even_iff_two_dvd.mp (oh.add_odd (ok.mul (ob.pow)))
  obtain ⟨a,va⟩ := dm
  obtain ⟨c,vc⟩ := dt
  have ea : a*((e:ℤ)*k)-g = (t:ℤ)*p := by linarith
  have tp : 0 < t := by omega
  have pp := pr.pos
  exact ⟨a,b,c,by constructor <;> rw [ea];positivity;exact vc.symm;exact hh⟩

theorem Split.params (u : Split g h m) : ∃ a b c, Params g h m a b c := by
  rcases Nat.even_or_odd m with ⟨k,ek⟩|ok
  · rw [← two_mul] at ek
    subst m
    have odd : Odd k := Nat.odd_iff.mpr (by have := u.four;omega)
    simpa using (OddPart.params (g:=g) (h:=h) (e:=2) (k:=k) ⟨u,Or.inr rfl,odd⟩)
  simpa using (OddPart.params (g:=g) (h:=h) (e:=1) (k:=m)
    ⟨by simpa using u,Or.inl rfl,ok⟩)

theorem Split.represent (u : Split g h m) :
    ∃ v, (base ((g:ℤ)*h)).q v = (g:ℤ)*m := by
  obtain ⟨a,b,c,t⟩ := u.params
  exact t.represent u.part (by exact_mod_cast u.part.facts.1)
    (by exact_mod_cast u.part.facts.2.1) (by exact_mod_cast u.pos) u.odd

end Pollock.Gram
