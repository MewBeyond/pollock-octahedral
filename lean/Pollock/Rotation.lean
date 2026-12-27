module

public import Pollock.Lattice

/-! Integral quaternionic rotations. The numerator is conjugation by
    a+w times the norm of a+w. The inverse uses -a+w and the same norm. -/
@[expose] public section
namespace Pollock.Lattice
variable {R : Type*} [CommRing R]

def dot (w v : V R) := w.x*v.x + w.y*v.y + w.z*v.z

def nrd (a : R) (w : V R) := a^2 + sqn w

def turn (a : R) (w v : V R) : V R :=
  let c := a^2 - sqn w
  let k := 2*dot w v
  ⟨c*v.x+k*w.x+2*a*(w.y*v.z-w.z*v.y),
   c*v.y+k*w.y+2*a*(w.z*v.x-w.x*v.z),
   c*v.z+k*w.z+2*a*(w.x*v.y-w.y*v.x)⟩

def Stable (w : V R) : Prop := ∀ (a : R) (v : V R), good v → good (turn a w v)

theorem turn_norm (a : R) (w v : V R) :
    sqn (turn a w v) = nrd a w ^ 2 * sqn v := by
  simp only [sqn,turn,nrd,dot]
  ring

theorem turn_inverse (a : R) (w v : V R) :
    turn (-a) w (turn a w v) = scale ((nrd a w)^2) v := by
  apply extV <;> simp only [sqn,turn,nrd,dot,scale] <;> ring

theorem turn_scale (a r : R) (w v : V R) :
    turn a w (scale r v) = scale r (turn a w v) := by
  apply extV <;> simp only [sqn,turn,dot,scale] <;> ring

theorem stable_axes (x y z : R) : Stable (axes x y z) := by
  intro a v h
  let w := axes x y z
  let c := a^2 - sqn w
  let k := 2*dot w v
  have hw : 7410 ∣ k := by
    have e : dot w v = x*di v + y*dj v + z*dk v := by
      simp only [dot,w,axes,di,dj,dk]
      ring
    unfold k
    rw [e]
    exact (((h.1.mul_left x).add (h.2.1.mul_left y)).add (h.2.2.mul_left z)).mul_left 2
  have e₁ : di (turn a w v) = c*di v + k*di w + 2*a*(26*y*dk v-19*z*dj v) := by
    simp only [turn,c,k,dot,di,dj,dk,w,axes]
    ring
  have e₂ : dj (turn a w v) = c*dj v + k*dj w + 2*a*(15*z*di v-26*x*dk v) := by
    simp only [turn,c,k,dot,di,dj,dk,w,axes]
    ring
  have e₃ : dk (turn a w v) = c*dk v + k*dk w + 2*a*(19*x*dj v-15*y*di v) := by
    simp only [turn,c,k,dot,di,dj,dk,w,axes]
    ring
  change good (turn a w v)
  rw [good,e₁,e₂,e₃]
  exact ⟨((h.1.mul_left c).add (hw.mul_right _)).add
    ((dvd_sub (h.2.2.mul_left _) (h.2.1.mul_left _)).mul_left _),
    ((h.2.1.mul_left c).add (hw.mul_right _)).add
    ((dvd_sub (h.1.mul_left _) (h.2.2.mul_left _)).mul_left _),
    ((h.2.2.mul_left c).add (hw.mul_right _)).add
    ((dvd_sub (h.2.1.mul_left _) (h.1.mul_left _)).mul_left _)⟩

theorem stable_two (h : (7410 : R) ∣ 2) (w : V R) : Stable w := by
  intro a v hv
  let c := a^2 - sqn w
  have e₁ : di (turn a w v) = c*di v + 2*(dot w v*di w +
      a*(17*(w.y*v.z-w.z*v.y)+13*(w.z*v.x-w.x*v.z)+6*(w.x*v.y-w.y*v.x))) := by
    simp only [turn,c,di]
    ring
  have e₂ : dj (turn a w v) = c*dj v + 2*(dot w v*dj w +
      a*(-5*(w.y*v.z-w.z*v.y)+13*(w.z*v.x-w.x*v.z)-14*(w.x*v.y-w.y*v.x))) := by
    simp only [turn,c,dj]
    ring
  have e₃ : dk (turn a w v) = c*dk v + 2*(dot w v*dk w +
      a*(-10*(w.y*v.z-w.z*v.y)+8*(w.z*v.x-w.x*v.z)+11*(w.x*v.y-w.y*v.x))) := by
    simp only [turn,c,dk]
    ring
  rw [good,e₁,e₂,e₃]
  exact ⟨(hv.1.mul_left c).add (h.mul_right _), (hv.2.1.mul_left c).add (h.mul_right _),
    (hv.2.2.mul_left c).add (h.mul_right _)⟩

/-- A unit norm and these identities give actual mutually inverse lattice maps. -/
theorem rotate_unit (a : R) (w : V R) (st : Stable w) (r : R) (hu : r*nrd a w = 1)
    (v : V R) (hv : good v) :
    good (scale r (turn a w v)) ∧ sqn (scale r (turn a w v)) = sqn v ∧
    scale r (turn (-a) w (scale r (turn a w v))) = v := by
  refine ⟨scale_good r (st a v hv), ?_, ?_⟩
  · have eq (t : V R) : sqn (scale r t) = r^2*sqn t := by
      simp only [sqn,scale]
      ring
    rw [eq, turn_norm, ← mul_assoc, ← mul_pow, hu,one_pow,one_mul]
  · have eq (x y : R) (t : V R) : scale x (scale y t) = scale (x*y) t := by
      apply extV <;> simp only [scale,mul_assoc]
    rw [turn_scale,turn_inverse,eq,eq,← sq,← mul_pow,hu,one_pow]
    apply extV <;> simp [scale]

end Pollock.Lattice
