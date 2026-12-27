module

public import Pollock.Table.Profiles
public import Pollock.Gram.Result

/-! A proof for one integer uses just a short list of natural numbers.
    It never takes a covering as an input. -/
@[expose] public section
namespace Pollock.Table
open Companion

/-- The ordered shape, the regular form, a reordering of the shape,
    three scale factors, and four scalar parameters. -/
structure Certificate where
  f : Triple
  g : Triple
  k : Triple
  c : Triple
  t : ℕ
  u : ℕ
  h : ℕ
  b : ℕ

def Valid (n : ℕ) (s : Certificate) : Prop :=
  s.g ∈ entries ∧ Reordered s.f s.k ∧
  s.k.a*s.c.a^2 = s.h*s.g.a ∧ s.k.b*s.c.b^2 = s.h*s.g.b ∧ s.k.c*s.c.c^2 = s.h*s.g.c ∧
  0 < s.u ∧ s.f.a ≤ s.f.b ∧ s.f.b ≤ s.f.c ∧ s.h*s.b < s.f.a^3*s.t^2 ∧
  n = leading s.f s.t s.u + 4*s.t*(s.h*s.b) ∧ pass s.g.a s.g.b s.g.c s.b

instance (n : ℕ) (s : Certificate) : Decidable (Valid n s) := by
  unfold Valid Reordered
  infer_instance

theorem triple_entry (g : Triple) (hg : g ∈ entries) : (g.a,g.b,g.c) ∈ triples :=
  List.mem_map.mpr ⟨g,hg,rfl⟩

theorem seven (n : ℕ) (s : Certificate) (ok : Valid n s) : Strict.Sum 7 n := by
  obtain ⟨hg,p,x,y,z,hu,ab,bc,lt,eq,t⟩ := ok
  apply Companion.assemble eq hu ⟨ab,bc⟩ lt
  refine substitute (g:=s.g) (h:=s.h) ?_ ⟨s.k,p,s.c.a,s.c.b,s.c.c,x,y,z⟩
  obtain ⟨i,j,k,e⟩ := (bounded _ _ _ (triple_entry s.g hg) _).mp t
  exact ⟨i,j,k,by simp only [Triple.F,Nat.cast_id,e]⟩

theorem available {pool : List Triple} (sub : pool ⊆ forms)
    (cover : Cover pool) (n : ℕ) (hn : 2^100 ≤ n) : ∃ s : Certificate, Valid n s := by
  obtain ⟨y,z,s,X,e,α,A⟩ := inputs hn
  obtain ⟨f,v,w,q,j,r,d,_,hr,hp⟩ := cover.full A.range.1 A.range.2.1 A.range.2.2 A.coprime X e
  obtain ⟨u,m,hu,eq,lt,g,hg,h,hh,compat,t2,t3,t5⟩ := Companion.residual A d hr hp
  obtain ⟨k,p,a,b,c,ha,hb,hc⟩ := compat
  have mem : g ∈ entries := by simp [entries,sub hg]
  have localRep : Represents g h m ℕ := by
    by_cases zero : m=0
    · exact ⟨0,0,0,by simp [Triple.F,zero]⟩
    exact test_regular (supported g (sub hg)) hh (Nat.pos_of_ne_zero zero) (regular g mem)
      (t2.test (by decide)) (t3.test (by decide)) (t5.test (by decide))
  obtain ⟨i,o,l,el⟩ := localRep
  simp only [Nat.cast_id] at el
  refine ⟨⟨f,g,k,⟨a,b,c⟩,q*w*s,u,h,g.F i o l⟩,mem,p,ha,hb,hc,hu,d.sorted.1,d.sorted.2,?_,?_,?_⟩
  · exact el.symm ▸ lt
  · exact el.symm ▸ eq
  · exact (bounded _ _ _ (triple_entry g mem) _).mpr ⟨i,o,l,by simp [Triple.F]⟩

theorem from_board (cover : Companion.Board ∨ Gram.Board) (n : ℕ) (hn : 2^100 ≤ n) :
    ∃ s : Certificate, Valid n s := by
  rcases cover with h|h
  · exact available (fun _ h => h) h.search.cover n hn
  · exact available Gram.selected_count.2.2 h.search.cover n hn

/- Three individual targets. The three forms use respectively the L=1,2,3
   branches of the regularity argument. No covering is involved. -/
set_option maxRecDepth 4096 in
theorem next_integer :
    Strict.Sum 7 185663897915887419770187330982843479761424499 :=
  seven _
    ⟨⟨4,9,9⟩,⟨1,16,16⟩,⟨9,4,9⟩,⟨1,6,4⟩,
     44530220924928,16017787949027,9,4035610162193287740189930929⟩
    (by decide +kernel)

set_option maxRecDepth 4096 in
theorem threshold :
    Strict.Sum 7 36799508923704415977987315493554944364400058793170402331852799 :=
  seven _
    ⟨⟨1,2,4⟩,⟨1,8,64⟩,⟨4,2,1⟩,⟨1,4,16⟩,
     63107160369505763328,263237905106316820479,4,174924514775370427623474885372157616681⟩
    (by decide +kernel)

set_option maxRecDepth 4096 in
theorem above_threshold :
    Strict.Sum 7 36799508923704415977987315493554944364400058793170402331852800 :=
  seven _
    ⟨⟨3,4,4⟩,⟨1,3,36⟩,⟨4,3,4⟩,⟨1,2,6⟩,
     56095253661782900736,29321177955204857856,4,337830753215111894840987310257096863825⟩
    (by decide +kernel)

end Pollock.Table
