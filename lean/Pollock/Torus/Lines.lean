module

public import Pollock.Torus.Dyadic
public import Mathlib.Tactic.Module

/-! A vector fixed by the stabilizer of one of the three parity lines.
    We work with an arbitrary group acting on these lines. The proof
    does not need a classification theorem for its representations. -/
@[expose] public section
noncomputable section
namespace Pollock.Torus.Lines

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

structure Action (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V] where
  σ : G →* Equiv.Perm (Fin 3)
  ρ : G →* Module.End ℂ V
  transitive : ∀ i, ∃ g, σ g 0 = i
  swap : ∃ g, σ g 0 = 0 ∧ σ g 1 = 2 ∧ σ g 2 = 1
  simple : ∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W ≠ ⊥ → W = ⊤
  v : V
  ne : v ≠ 0
  fixed : ∀ g, σ g 0 = 0 → ρ g v = v

namespace Action
variable (R : Action G V)

def Fixed (w : V) := ∀ g, R.σ g 0 = 0 → R.ρ g w = w

def orbit (i : Fin 3) := R.ρ (R.transitive i).choose R.v

theorem on_coset {a b : G} (e : R.σ a 0 = R.σ b 0) : R.ρ a R.v = R.ρ b R.v := by
  have t : R.σ (b⁻¹*a) 0 = 0 := by
    rw [map_mul,Equiv.Perm.mul_apply,e,← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one]
    rfl
  calc
    _ = R.ρ (b*(b⁻¹*a)) R.v := by rw [mul_inv_cancel_left]
    _ = _ := by rw [map_mul,mul_apply_eq_comp,R.fixed _ t]

theorem origin : R.orbit 0 = R.v := by
  have h : R.σ (R.transitive 0).choose 0 = R.σ 1 0 := by
    rw [(R.transitive 0).choose_spec,map_one]
    rfl
  rw [orbit,R.on_coset h,map_one,one_apply_eq_self]

theorem permute (g : G) (i : Fin 3) : R.ρ g (R.orbit i) = R.orbit (R.σ g i) := by
  rw [orbit,orbit,← mul_apply_eq_comp,← map_mul]
  apply R.on_coset
  rw [map_mul,Equiv.Perm.mul_apply,(R.transitive i).choose_spec,
      (R.transitive (R.σ g i)).choose_spec]

def total := ∑ i, R.orbit i

theorem add : R.total = R.v + R.orbit 1 + R.orbit 2 := by
  rw [total,Fin.sum_univ_three,R.origin]

theorem constant (g : G) : R.ρ g R.total = R.total := by
  rw [total,map_sum]
  simp_rw [R.permute]
  exact Equiv.sum_comp _ _

def Trivial := (∀ (g : G) (x : V), R.ρ g x = x) ∧ ∀ x : V, ∃ a : ℂ, a • R.v = x

def Standard := R.total = 0 ∧ LinearIndependent ℂ ![R.v,R.orbit 1] ∧
    ∀ x : V, ∃ a b : ℂ, a • R.v + b • R.orbit 1 = x

theorem trivial_case (h : R.total ≠ 0) : R.Trivial := by
  have u : Submodule.span ℂ {R.total} = ⊤ := by
    apply R.simple
    · intro g x hx
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul,R.constant]
      exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
    exact fun e => h (Submodule.span_singleton_eq_bot.mp e)
  have c (g : G) (x : V) : R.ρ g x = x := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp
      (show x ∈ Submodule.span ℂ {R.total} by rw [u]; exact Submodule.mem_top)
    rw [map_smul,R.constant]
  refine ⟨c,fun x => Submodule.mem_span_singleton.mp ?_⟩
  have e : Submodule.span ℂ {R.v} = ⊤ := R.simple _
    (fun g y hy => by rw [c]; exact hy)
    (fun z => R.ne (Submodule.span_singleton_eq_bot.mp z))
  rw [e]
  exact Submodule.mem_top

theorem separate (h : R.total = 0) : R.orbit 1 ≠ R.orbit 2 := by
  intro e
  obtain ⟨g,hg⟩ := R.transitive 1
  have t := congrArg (R.ρ g) e
  rw [R.permute,R.permute] at t
  have ne : R.σ g 1 ≠ 1 := fun u => (by decide : (1:Fin 3) ≠ 0)
    ((R.σ g).injective (u.trans hg.symm))
  have ne' : R.σ g 2 ≠ 1 := fun u => (by decide : (2:Fin 3) ≠ 0)
    ((R.σ g).injective (u.trans hg.symm))
  have diff : R.σ g 1 ≠ R.σ g 2 := fun u =>
    (by decide : (1:Fin 3) ≠ 2) ((R.σ g).injective u)
  have f : R.v = R.orbit 2 := by
    rcases (show (R.σ g 1 = 0 ∧ R.σ g 2 = 2) ∨ (R.σ g 1 = 2 ∧ R.σ g 2 = 0)
        by omega) with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b,R.origin] at t
    · exact t
    · exact t.symm
  rw [R.add,e,← f] at h
  have z : (3:ℂ) • R.v = 0 := by
    calc
      _ = R.v + R.v + R.v := by module
      _ = 0 := h
  exact R.ne ((smul_eq_zero.mp z).resolve_left (by norm_num))

theorem span : Submodule.span ℂ (Set.range R.orbit) = ⊤ := by
  apply R.simple
  · intro g x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      rw [R.permute]
      exact Submodule.subset_span ⟨_,rfl⟩
    | zero => simp
    | add x y _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
    | smul a x _ ih => rw [map_smul]; exact Submodule.smul_mem _ a ih
  exact (Submodule.ne_bot_iff _).mpr ⟨R.v,Submodule.subset_span ⟨0,R.origin⟩,R.ne⟩

theorem standard_span (h : R.total = 0) (x : V) :
    ∃ a b : ℂ, a • R.v + b • R.orbit 1 = x := by
  have hx : x ∈ Submodule.span ℂ (Set.range R.orbit) := by
    rw [R.span]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    fin_cases i
    · exact ⟨1,0,by simp [R.origin]⟩
    · exact ⟨0,1,by simp⟩
    · refine ⟨-1,-1,?_⟩
      rw [R.add] at h
      symm
      calc
        _ = -(R.v+R.orbit 1) := eq_neg_of_add_eq_zero_right h
        _ = _ := by module
  | zero => exact ⟨0,0,by simp⟩
  | add x y _ _ a b =>
    obtain ⟨s,t,rfl⟩ := a
    obtain ⟨u,v,rfl⟩ := b
    exact ⟨s+u,t+v,by module⟩
  | smul a x _ ih =>
    obtain ⟨s,t,rfl⟩ := ih
    exact ⟨a*s,a*t,by module⟩

theorem fixed_coeff (h : R.total = 0) (a b : ℂ)
    (f : R.Fixed (a • R.v + b • R.orbit 1)) : b = 0 := by
  obtain ⟨t,ht,h₁,_⟩ := R.swap
  have e := f t ht
  rw [map_add,map_smul,map_smul,R.fixed t ht,R.permute,h₁] at e
  have r : b • (R.orbit 1 - R.orbit 2) = 0 := by
    rw [smul_sub,sub_eq_zero]
    exact (add_left_cancel e).symm
  exact (smul_eq_zero.mp r).resolve_right (sub_ne_zero.mpr (R.separate h))

theorem standard_case (h : R.total = 0) : R.Standard := by
  refine ⟨h,LinearIndependent.pair_iff.mpr ?_,R.standard_span h⟩
  intro a b e
  have t : b = 0 := R.fixed_coeff h a b (by rw [e]; intro g hg; exact map_zero _)
  rw [t,zero_smul,add_zero] at e
  exact ⟨(smul_eq_zero.mp e).resolve_right R.ne,t⟩

theorem fixed_iff (x : V) : R.Fixed x ↔ ∃ a : ℂ, a • R.v = x := by
  constructor
  · intro f
    by_cases h : R.total = 0
    · obtain ⟨a,b,rfl⟩ := R.standard_span h x
      rw [R.fixed_coeff h a b f,zero_smul,add_zero]
      exact ⟨a,rfl⟩
    exact (R.trivial_case h).2 x
  · rintro ⟨a,rfl⟩ g hg
    rw [map_smul,R.fixed g hg]

theorem all_fixed (fix : ∀ g, R.ρ g R.v = R.v) : R.Trivial := by
  apply R.trivial_case
  intro e
  apply R.separate e
  unfold orbit
  rw [fix,fix]

theorem kernel (g : G) (hg : R.σ g = 1) (x : V) : R.ρ g x = x := by
  have hx : x ∈ Submodule.span ℂ (Set.range R.orbit) := by
    rw [R.span]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    rw [R.permute,hg]
    rfl
  | zero => exact map_zero _
  | add x y _ _ a b => rw [map_add,a,b]
  | smul a x _ ih => rw [map_smul,ih]

theorem either : R.Trivial ∨ R.Standard := by
  by_cases h : R.total = 0
  · exact Or.inr (R.standard_case h)
  exact Or.inl (R.trivial_case h)

theorem unique (t : R.Trivial) (s : R.Standard) : False := by
  apply R.separate s.1
  unfold orbit
  rw [t.1,t.1]

end Action
end Pollock.Torus.Lines
