module

public import Pollock.Gram.Prime

/-! An explicit order with basis 1, i, j, ij, where i² = −1 and j² = −L. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
@[ext] structure W (R : Type) where
  a : R
  b : R
  c : R
  d : R
  deriving DecidableEq

namespace W
variable {R : Type} [CommRing R]

def zero : W R := ⟨0,0,0,0⟩
def sub (q r : W R) : W R := ⟨q.a-r.a,q.b-r.b,q.c-r.c,q.d-r.d⟩
def scale (m : R) (q : W R) : W R := ⟨m*q.a,m*q.b,m*q.c,m*q.d⟩
def bar (q : W R) : W R := ⟨q.a,-q.b,-q.c,-q.d⟩

def times (L : R) (q r : W R) : W R :=
  ⟨q.a*r.a-q.b*r.b-L*(q.c*r.c+q.d*r.d), q.a*r.b+q.b*r.a+L*(q.c*r.d-q.d*r.c),
    q.a*r.c+q.c*r.a+q.d*r.b-q.b*r.d,q.a*r.d+q.d*r.a+q.b*r.c-q.c*r.b⟩

def wt (L : R) (q : W R) : R := q.a^2+q.b^2+L*(q.c^2+q.d^2)

variable (L : R) (q r s : W R)

theorem assoc : (q.times L r).times L s = q.times L (r.times L s) := by
  ext <;> simp only [times] <;> ring

theorem cancel : (q.times L r).times L r.bar = q.scale (r.wt L) := by
  ext <;> simp only [times,bar,wt,scale] <;> ring

theorem wt_times : (q.times L r).wt L = q.wt L*r.wt L := by
  simp only [wt,times];ring

theorem wt_scale (m : R) : (q.scale m).wt L = m^2*q.wt L := by
  simp only [wt,scale];ring

theorem times_sub : q.times L (r.sub s) = (q.times L r).sub (q.times L s) := by
  ext <;> simp only [times,sub] <;> ring

theorem times_scale (m : R) : q.times L (r.scale m) = (q.times L r).scale m := by
  ext <;> simp only [times,scale] <;> ring

theorem zero_times : (zero.times L q) = zero := by
  ext <;> simp [times,zero]

theorem times_zero : q.times L zero = zero := by
  ext <;> simp [times,zero]

theorem scale_eq_zero [IsDomain R] {m : R} (h : m ≠ 0) (e : q.scale m = zero) :
    q = zero := by
  have hh := W.mk.inj e
  simp [h] at hh
  exact W.ext hh.1 hh.2.1 hh.2.2.1 hh.2.2.2

def red (p : ℕ) (u : W ℤ) : W (ZMod p) :=
  ⟨(u.a : ZMod p),u.b,u.c,u.d⟩

variable (p : ℕ) (l m : ℤ) (u v : W ℤ)

theorem red_sub : (u.sub v).red p = (u.red p).sub (v.red p) := by
  ext <;> simp [red,sub]

theorem red_scale : (u.scale m).red p = (u.red p).scale (m : ZMod p) := by
  ext <;> simp [red,scale]

theorem red_times : (u.times l v).red p = (u.red p).times (l : ZMod p) (v.red p) := by
  ext <;> simp [red,times]

theorem red_wt : ((u.wt l : ℤ) : ZMod p) = (u.red p).wt (l : ZMod p) := by
  simp [wt,red]

theorem lift_zero (e : u.red p = zero) :
    ∃ v : W ℤ, u = v.scale (p : ℤ) := by
  have hh := W.mk.inj e
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,d,hd⟩ := hh
  exact ⟨⟨a,b,c,d⟩,W.ext ha hb hc hd⟩

end W

end Pollock.Switch
