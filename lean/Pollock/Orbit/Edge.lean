module

public import Pollock.Orbit.Align

/-! A direct calculation for both components of an odd edge stabilizer.
    A lift of an edge reversal has norm p times a unit, scalar part
    divisible by p, and pure part on the distinguished nilpotent line. -/
@[expose] public section
noncomputable section
namespace Pollock.Orbit.Edge
open Pollock.Lattice Alignment

variable {p m : ℕ} [Fact p.Prime]

def Vertex (m : ℕ) (r : Turn p) : Prop :=
  IsUnit (nrd r.a r.w) ∧
    (p ∣ m → inLine p (turn (PadicInt.toZMod r.a) (modp r.w) (lineVector p)))

def Switch (m : ℕ) (r : Turn p) : Prop :=
  p ∣ m ∧ (p:ℤ_[p]) ∣ r.a ∧ inLine p (modp r.w) ∧
    ∃ e : ℤ_[p], IsUnit e ∧ nrd r.a r.w = p*e

theorem reduce_scale (a : ℤ_[p]) (v : V ℤ_[p]) :
    modp (scale a v) = scale (PadicInt.toZMod a) (modp v) := by
  apply extV <;> simp [scale,modp]

theorem reduce_turn (a : ℤ_[p]) (w v : V ℤ_[p]) :
    modp (turn a w v) = turn (PadicInt.toZMod a) (modp w) (modp v) := by
  apply extV <;> simp [turn,sqn,dot,modp,map_ofNat]

theorem local_scale (a : ℤ_[p]) {y : V ℤ_[p]} (hy : Local m y) : Local m (scale a y) := by
  intro hp
  obtain ⟨c,hc⟩ := hy hp
  exact ⟨PadicInt.toZMod a*c,by rw [reduce_scale,hc,scales]⟩

theorem vertex_turn {r : Turn p} (h : Vertex m r) (x : V ℤ_[p]) (hx : Local m x) :
    Local m (turn r.a r.w x) := by
  intro hp
  obtain ⟨b,hb⟩ := hx hp
  obtain ⟨c,hc⟩ := h.2 hp
  exact ⟨b*c,by rw [reduce_turn,hb,turn_scale,hc,scales]⟩

def quotient {R : Type*} [CommRing R] (p a t e : R) (w v : V R) : V R :=
  let c := 2*p*a^2-e
  ⟨c*v.x+2*t*w.x+2*a*(w.y*v.z-w.z*v.y),
   c*v.y+2*t*w.y+2*a*(w.z*v.x-w.x*v.z),
   c*v.z+2*t*w.z+2*a*(w.x*v.y-w.y*v.x)⟩

theorem numerator (a t e : ℤ_[p]) (w x : V ℤ_[p])
    (h : nrd (p*a) w = (p:ℤ_[p])*e) (hd : dot w x = (p:ℤ_[p])*t) :
    turn (p*a) w x = scale (p:ℤ_[p]) (quotient p a t e w x) := by
  unfold nrd at h
  apply extV <;> simp only [turn,quotient,scale,hd]
  · linear_combination -x.x*h
  · linear_combination -x.y*h
  · linear_combination -x.z*h

theorem dot_empty {w x : V ℤ_[p]} (hp : p ∣ 7410)
    (hw : inLine p (modp w)) (hx : inLine p (modp x)) : (p:ℤ_[p]) ∣ dot w x := by
  obtain ⟨a,ha⟩ := hw
  obtain ⟨b,hb⟩ := hx
  have t : PadicInt.toZMod (dot w x) = dot (modp w) (modp x) := by simp [dot,modp]
  rw [← reduced_zero,t,ha,hb]
  have h := (direction hp).2.1
  simp only [dot,sqn,scale] at *
  linear_combination a*b*h

theorem reduce_quotient (a t e : ℤ_[p]) (w x : V ℤ_[p]) :
    modp (quotient p a t e w x) =
    quotient 0 (PadicInt.toZMod a) (PadicInt.toZMod t) (PadicInt.toZMod e) (modp w) (modp x) := by
  apply extV <;> simp [quotient,modp,map_ofNat]

theorem quotient_line {w x : V ℤ_[p]} (hw : inLine p (modp w)) (hx : inLine p (modp x))
    (a t e : ℤ_[p]) : inLine p (modp (quotient p a t e w x)) := by
  obtain ⟨b,hb⟩ := hw
  obtain ⟨c,hc⟩ := hx
  refine ⟨2*PadicInt.toZMod t*b-PadicInt.toZMod e*c,?_⟩
  rw [reduce_quotient,hb,hc]
  apply extV <;> simp only [quotient,scale] <;> ring

theorem clear {r : Turn p} (hm : m ∣ 7410) (h : Vertex m r ∨ Switch m r)
    (x : V ℤ_[p]) (hx : Local m x) :
    ∃ y : V ℤ_[p], Local m y ∧ scale (nrd r.a r.w) y = turn r.a r.w x := by
  rcases h with h|⟨hp,⟨a,ha⟩,hw,e,he,eq⟩
  · obtain ⟨d,hd⟩ := (h.1.dvd : nrd r.a r.w ∣ 1)
    exact ⟨_,local_scale d (vertex_turn h x hx),by rw [scales,← hd,scaling_one]⟩
  obtain ⟨d,hd⟩ := (he.dvd : e ∣ 1)
  obtain ⟨t,ht⟩ := dot_empty (hp.trans hm) hw (hx hp)
  have hl : Local m (quotient p a t e r.w x) := fun _ => quotient_line hw (hx hp) _ _ _
  refine ⟨_,local_scale d hl,?_⟩
  rw [scales,eq,mul_assoc,← hd,mul_one,ha,numerator _ _ e _ _ (by rwa [← ha]) ht]

end Pollock.Orbit.Edge
