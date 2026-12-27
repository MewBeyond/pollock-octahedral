module

public import Pollock.Gram.Estimate
public import Pollock.Gram.Minor

/-! Classification in determinants 1, 3, 5, 15 and 21 with nonsplit binary minors. -/
@[expose] public section
noncomputable section
namespace Pollock.Gram
def Small (d : ℤ) : Prop := d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 15 ∨ d = 21

instance (d : ℤ) : Decidable (Small d) := by unfold Small;infer_instance

def base (d : ℤ) : G :=
  if d = 1 then ⟨1,1,1,0,0,0⟩ else
  if d = 3 then ⟨1,1,3,0,0,0⟩ else
  if d = 5 then ⟨1,2,3,1,0,0⟩ else
  if d = 15 then ⟨2,2,5,0,0,1⟩ else ⟨1,1,21,0,0,0⟩

def G.flip (A : G) : G := ⟨A.x,A.y,A.z,-A.u,A.v,-A.w⟩

def Candidates (x y z : ℤ) : Prop :=
  ∀ u ∈ ([-4,-3,-2,-1,0,1,2,3,4] : List ℤ), 2*|u| ≤ y →
  ∀ v ∈ ([-2,-1,0,1,2] : List ℤ), 2*|v| ≤ x →
  ∀ w ∈ ([-2,-1,0,1,2] : List ℤ), 2*|w| ≤ x →
    (u*v*w < 0 → 2*(|u|+|v|+|w|) ≤ x+y) →
    let A : G := ⟨x,y,z,u,v,w⟩
    Small A.det → (3 ∣ A.det → MinorTest A 3) → (5 ∣ A.det → MinorTest A 5) →
    (7 ∣ A.det → MinorTest A 7) →
    A = base A.det ∨ A.flip = base A.det

instance (x y z : ℤ) : Decidable (Candidates x y z) := by
  unfold Candidates
  infer_instance

set_option maxHeartbeats 12000000 in
theorem catalogue :
    ∀ i : Fin 4, ∀ j : Fin 9, i.val ≤ j.val →
    ∀ k : Fin 84, j.val ≤ k.val → (i.val+1)*(j.val+1)*(k.val+1) ≤ 84 →
    Candidates (i.val+1) (j.val+1) (k.val+1) := by
  decide +kernel

variable {d n : ℤ} {A : G}

theorem Small.le (h : Small d) : d ≤ 21 := by unfold Small at h;omega

theorem classify (hd : Small d) (h : Good d n A) (r : Reduced A) :
    A = base d ∨ A.flip = base d := by
  obtain ⟨x,y,z,u,v,w⟩ := r.bounds (h.det.le.trans hd.le)
  have hx := r.x
  have xy := r.xy
  have yz := r.yz
  have prod := r.product.trans (mul_le_mul_of_nonneg_left (h.det.le.trans hd.le) (by decide))
  let i : Fin 4 := ⟨(A.x-1).toNat,by omega⟩
  let j : Fin 9 := ⟨(A.y-1).toNat,by omega⟩
  let k : Fin 84 := ⟨(A.z-1).toNat,by omega⟩
  have hi : (i.val:ℤ) + 1 = A.x := by dsimp [i];omega
  have hj : (j.val:ℤ) + 1 = A.y := by dsimp [j];omega
  have hk : (k.val:ℤ) + 1 = A.z := by dsimp [k];omega
  have lim : (i.val+1)*(j.val+1)*(k.val+1) ≤ 84 := by
    rw [← hi,← hj,← hk] at prod
    norm_num at prod
    exact_mod_cast prod
  have l := catalogue i j (by omega) k (by omega) lim
  rw [hi,hj,hk] at l
  rw [← h.det] at hd ⊢
  have e₃ : 3 ∣ A.det → MinorTest A 3 :=
    fun t => G.mark_test (by decide) (h.mark 3 (by decide) (h.det ▸ t))
  have e₅ : 5 ∣ A.det → MinorTest A 5 :=
    fun t => G.mark_test (by decide) (h.mark 5 (by decide) (h.det ▸ t))
  have e₇ : 7 ∣ A.det → MinorTest A 7 :=
    fun t => G.mark_test (by decide) (h.mark 7 (by decide) (h.det ▸ t))
  rw [abs_eq_max_neg] at u v w
  exact l _ (by simp;omega) r.u _ (by simp;omega) r.v _ (by simp;omega) r.w r.sum hd e₃ e₅ e₇

theorem to_base (hd : Small d) (ex : ∃ A, Good d n A) :
    ∃ s, (base d).q s = n := by
  obtain ⟨A,h,r⟩ := reduction ex
  obtain ⟨s,hs⟩ := h.rep
  rcases classify hd h r with e|e
  · exact ⟨s,e ▸ hs⟩
  rw [← e,← hs]
  exact ⟨⟨s.a,-s.b,s.c⟩,by unfold G.flip G.q;dsimp;ring⟩

end Pollock.Gram
