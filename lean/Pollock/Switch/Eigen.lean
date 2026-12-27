module

public import Pollock.Switch.Box
public import Pollock.Switch.Drop1
public import Pollock.Switch.Drop2
public import Pollock.Switch.Drop3

/-! From two residual coordinates to an integral eigenvector of prime norm. -/
@[expose] public section
noncomputable section
namespace Pollock.Switch
variable {L : ℤ} {p : ℕ}

theorem remove_factor (hL : 1 ≤ L) (hL' : L ≤ 3)
    (m : ℤ) (a : 0 < m) (b : m < 2+2*L) : Drop L m := by
  by_cases h : m = 1
  · subst m
    intro p q _ _
    exact ⟨⟨1,0,0,0⟩,q,by simp [W.wt],by ext <;> simp [W.times,W.scale]⟩
  interval_cases L <;> interval_cases m <;>
    first | exact drop_1_2 | exact drop_1_3 | exact drop_2_2 | exact drop_2_3
          | exact drop_2_4 | exact drop_2_5 | exact drop_3_2 | exact drop_3_3
          | exact drop_3_4 | exact drop_3_5 | exact drop_3_6 | exact drop_3_7 | omega

section
variable {R : Type} [CommRing R] [IsDomain R] {l : R} {H q : W R}

theorem two_coordinates (det : H.a^2+H.b^2 ≠ 0) (ht : H.bar.times l q = W.zero)
    (a : q.a = 0) (b : q.b = 0) : q = W.zero := by
  have c := (W.mk.inj ht).2.2.1
  have d := (W.mk.inj ht).2.2.2
  simp only [W.bar,a,b,mul_zero,sub_zero,add_zero] at c d
  refine W.ext a b ?_ ?_
  · apply (mul_eq_zero.mp (show (H.a^2+H.b^2)*q.c = 0 from ?_)).resolve_left det
    linear_combination H.a*c - H.b*d
  · apply (mul_eq_zero.mp (show (H.a^2+H.b^2)*q.d = 0 from ?_)).resolve_left det
    linear_combination H.b*c + H.a*d

theorem isotropic (det : H.a^2+H.b^2 ≠ 0) (wt : H.wt l = 0)
    (a : (H.times l q).a = 0) (b : (H.times l q).b = 0) : H.times l q = W.zero := by
  have h : H.bar.times l H = W.zero := by
    apply W.ext
    · change _ = (0:R)
      simp only [W.bar,W.times]
      unfold W.wt at wt
      linear_combination wt
    all_goals simp only [W.bar,W.times,W.zero];ring
  exact two_coordinates det (by rw [← W.assoc,h,W.zero_times]) a b

theorem residual_norm (a : H.a ≠ 0) (e : H.times l q = W.zero) : q.wt l = 0 := by
  have h := W.cancel l H q
  rw [e,W.zero_times] at h
  exact (mul_eq_zero.mp (W.mk.inj h.symm).1).resolve_right a
end

theorem shorten (pr : p.Prime) (op : Odd p) (large : 7 < p) (hL : 1 ≤ L) (hL' : L ≤ 3)
    (H : W (ZMod p)) (q : W ℤ) (pos : 0 < q.wt L)
    (bound : q.wt L < (2+2*L)*p) (a : H.a ≠ 0)
    (e : H.times (L : ZMod p) (q.red p) = W.zero) :
    ∃ t : W ℤ, t.wt L = p ∧ H.times (L : ZMod p) (t.red p) = W.zero := by
  let : Fact p.Prime := ⟨pr⟩
  have d := residual_norm a e
  rw [← W.red_wt,ZMod.intCast_zmod_eq_zero_iff_dvd] at d
  obtain ⟨m,hm⟩ := d
  rw [mul_comm] at hm
  have pm : 0 < m := pos_of_mul_pos_left (hm ▸ pos : 0 < m*(p:ℤ)) (by positivity)
  have bm : m < 2+2*L := lt_of_mul_lt_mul_right (hm ▸ bound) (by positivity : (0:ℤ) ≤ p)
  obtain ⟨w,t,hw,eq⟩ := remove_factor hL hL' m pm bm _ q (by exact_mod_cast op) hm
  refine ⟨t,?_,?_⟩
  · have k := congrArg (W.wt L) eq
    rw [W.wt_times,W.wt_scale,hm,hw] at k
    exact mul_left_cancel₀ (by positivity : m^2 ≠ 0) (by linarith : m^2*t.wt L=m^2*(p:ℤ))
  have k : H.times (L : ZMod p) ((q.times L w).red p) = W.zero := by
    rw [W.red_times,← W.assoc,e,W.zero_times]
  rw [eq,W.red_scale,W.times_scale] at k
  apply W.scale_eq_zero _ _ k
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact fun dv => (show (m:ℤ)<p by omega).not_ge (Int.le_of_dvd pm dv)

theorem eigen (pr : p.Prime) (op : Odd p) (large : 7 < p) (hL : 1 ≤ L) (hL' : L ≤ 3)
    (H : W (ZMod p)) (a : H.a ≠ 0) (det : H.a^2+H.b^2 ≠ 0) (wt : H.wt (L:ZMod p) = 0) :
    ∃ t : W ℤ, t.wt L = p ∧ H.times (L : ZMod p) (t.red p) = W.zero := by
  let : Fact p.Prime := ⟨pr⟩
  obtain ⟨q,h,k,u,v⟩ := pairs pr (by omega : 0 < L) H
  exact shorten pr op large hL hL' H q h k a (isotropic det wt u v)

end Pollock.Switch
