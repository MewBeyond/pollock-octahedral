module

public import Pollock.Orbit.Hermite

/-! Distinct Hermite offsets give distinct right cosets, including the
    nonprimitive terms of the operator. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit.Hermite
open Split Matrix

variable {p e : ℕ} [Fact p.Prime]

theorem diag_div {i j : Index (p^e)}
    (h : (i.diag:ℤ_[p]) ∣ (j.diag:ℤ_[p])) : i.diag ∣ j.diag := by
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp i.divides
  rw [hk,Nat.cast_pow] at h
  rw [hk]
  exact natural h

theorem offset {x y : ℕ} {i : Index (p^e)}
    (hx : x < i.diag) (hy : y < i.diag)
    {c : ℤ_[p]} (h : (i.diag:ℤ_[p])*c + x = y) : x = y := by
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp i.divides
  rw [hk] at hx hy h
  have t := congrArg (PadicInt.toZModPow k) h
  simp only [map_add,map_mul,map_natCast,ZMod.natCast_self,zero_mul,zero_add] at t
  simpa only [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] using congrArg ZMod.val t

theorem unique {i j : Index (p^e)} {B : M ℤ_[p]}
    (h : i.matrix ℤ_[p]*B=j.matrix ℤ_[p]) : i=j := by
  have nz : ((p^e:ℕ):ℤ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero e (Fact.out : p.Prime).ne_zero)
  have d := congrArg Matrix.det h
  rw [det_mul,Index.determinant,Index.determinant] at d
  have db := mul_left_cancel₀ nz (d.trans (mul_one _).symm)
  have no : (i.other:ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr i.other_pos.ne'
  have nd : (i.diag:ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr i.diag_pos.ne'
  have h10 := congrFun (congrFun h 1) 0
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [Index.matrix,Matrix.mul_apply,Fin.sum_univ_two,no] at h10
  simp [Index.matrix,Matrix.mul_apply,Fin.sum_univ_two,h10] at h00 h01
  rw [det_fin_two,h10,mul_zero,sub_zero] at db
  have eq : i.diag = j.diag := by
    apply Nat.dvd_antisymm
    · exact diag_div ⟨B 0 0,h00.symm⟩
    apply diag_div (p := p) (e := e) (i := j) (j := i)
    exact ⟨B 1 1,by rw [← h00,mul_assoc,db,mul_one]⟩
  rw [← eq] at h00
  have b0 := mul_left_cancel₀ nd (h00.trans (mul_one _).symm)
  rw [b0,one_mul] at db
  rw [db,mul_one] at h01
  exact Index.equal eq (offset i.off_lt (eq.symm ▸ j.off_lt) h01)

theorem classification (A : M ℤ_[p]) (h : A.det = (p:ℤ_[p])^e) :
    ∃! i : Index (p^e), ∃ B : M ℤ_[p], B.det=1 ∧ A*B=i.matrix ℤ_[p] := by
  obtain ⟨i,B,d,b⟩ := exists_rep A h
  refine ⟨i,⟨B,d,b⟩,?_⟩
  rintro j ⟨C,f,c⟩
  apply unique (B := C.adjugate*B)
  rw [← c,← Matrix.mul_assoc,Matrix.mul_assoc A C C.adjugate,
    C.mul_adjugate,f,one_smul,Matrix.mul_one,b]

/-- No choice of local generator of the determinant ideal is required. -/
theorem cosets (A : M ℤ_[p]) (u : ℤ_[p]ˣ) (h : A.det = (p:ℤ_[p])^e*(u:ℤ_[p])) :
    ∃! i : Index (p^e), ∃ B : M ℤ_[p], IsUnit B.det ∧ A*B=i.matrix ℤ_[p] := by
  let D : M ℤ_[p] := !![↑u⁻¹,0;0,1]
  have dD : D.det = ↑u⁻¹ := by simp [D,det_fin_two]
  have d : (A*D).det = (p:ℤ_[p])^e := by rw [det_mul,h,dD,mul_assoc];simp
  obtain ⟨i,⟨B,db,b⟩,un⟩ := classification (A*D) d
  refine ⟨i,⟨D*B,by rw [det_mul,dD,db,mul_one];exact (u⁻¹).isUnit,
    by rw [← Matrix.mul_assoc,b]⟩,?_⟩
  rintro j ⟨C,_,hc⟩
  let E : M ℤ_[p] := !![↑u,0;0,1]
  have de : D*E=1 := by
    apply Matrix.ext
    intro r t
    fin_cases r <;> fin_cases t <;>
      simp [D,E,Matrix.mul_apply,Fin.sum_univ_two]
  have r : A*D*(E*C)=j.matrix ℤ_[p] := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc A D E,de,Matrix.mul_one,hc]
  have eq := congrArg Matrix.det r
  rw [det_mul,d,Index.determinant,Nat.cast_pow] at eq
  have hp : (p:ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact un j ⟨E*C,mul_left_cancel₀ (pow_ne_zero _ hp) (eq.trans (mul_one _).symm),r⟩

end Pollock.Orbit.Hermite
