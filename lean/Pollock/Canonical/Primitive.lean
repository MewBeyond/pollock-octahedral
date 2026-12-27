module

public import Pollock.Canonical.Homothety
public import Pollock.Canonical.Labels

/-! Primitive columns in each ordinary local vertex. Scaling out
    a common prime factor lowers the determinant valuation by two. -/
@[expose] public section
noncomputable section
namespace Pollock.Canonical
open Orbit Orbit.Split Hurwitz Edges Matrix
variable {v : Place} (D : Data ℤ_[v.p])

theorem red_one : Columns.red v 1 ≠ 0 := by simp [Columns.red]

theorem unit_red {X : M ℤ_[v.p]} (h : IsUnit X.det) : Columns.red v X ≠ 0 := by
  intro e
  have g : (Columns.red v X).det = PadicInt.toZMod X.det := by
    simp [Columns.red,RingHom.map_det]
  rw [e,det_zero] at g
  exact (h.map PadicInt.toZMod).ne_zero g.symm

theorem regular_matrix (X : M ℤ_[v.p]) (h : X.det ≠ 0) :
    ∃ Y : M ℤ_[v.p], ∃ k : Y.det ≠ 0, Columns.red v Y ≠ 0 ∧ D.send Y k = D.send X h := by
  induction d : X.det.valuation using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases a : Columns.red v X = 0
    · obtain ⟨Y,rfl⟩ := (Columns.zero (v := v) _).mp a
      have hn : (v.p:ℤ_[v.p]) ≠ 0 := Nat.cast_ne_zero.mpr v.prime.ne_zero
      have t : Y.det ≠ 0 := by
        rw [det_smul] at h
        exact right_ne_zero_of_mul h
      rw [det_smul,Fintype.card_fin,sq,PadicInt.valuation_mul (mul_ne_zero hn hn) t,
        PadicInt.valuation_mul hn hn,PadicInt.valuation_p] at d
      obtain ⟨Z,k,f,g⟩ := ih Y.det.valuation (by omega) Y t rfl
      exact ⟨_,k,f,g.trans (send_scalar D h t _ hn rfl).symm⟩
    exact ⟨_,h,a,rfl⟩

theorem local_matrix (x : Ad) (v : Place) (D : Data ℤ_[v.p]) :
    ∃ Y : M ℤ_[v.p], ∃ k : Y.det ≠ 0, Columns.red v Y ≠ 0 ∧ D.send Y k = evalAt v.p x := by
  obtain ⟨r,h⟩ := acts x v.p
  have t : (D.block r.a r.w).det ≠ 0 := by rw [D.determinant];exact r.nz
  obtain ⟨Y,k,e,f⟩ := regular_matrix (v := v) D _ t
  exact ⟨Y,k,e,f.trans ((congrArg Alignment.Turn.act (D.write_block r t)).trans h.symm)⟩

theorem regular_right {X B : M ℤ_[v.p]} (hx : Columns.red v X ≠ 0)
    (hb : IsUnit B.det) : Columns.red v (X*B) ≠ 0 := by
  intro e
  apply hx
  have f := congrArg (fun A => A*(Columns.red v B⁻¹)) e
  simpa only [← map_mul,mul_assoc,B.mul_nonsing_inv hb,mul_one,zero_mul] using f

end Pollock.Canonical
