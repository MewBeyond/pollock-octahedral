import Pollock
import Pollock.Conditional
import Pollock.Companion
import Pollock.Gram.Result
import Pollock.Switch.Result
import Pollock.Table.Individual
import Pollock.Moment.Result

/-! Literal result types. The two notions of a sum are repeated here
    to make accidental changes to index conventions detectable. -/
namespace Statements
open Pollock

def padded (k n : ℕ) :=
  ∃ f : Fin k → ℕ, n = ∑ i, (2*(f i)^3+f i)/3

def positive (k n : ℕ) :=
  ∃ f : Fin k → ℕ, (∀ i, 0 < f i) ∧ n = ∑ i, (2*(f i)^3+f i)/3

example : ∀ n : ℕ, (∃ x y z : ℕ, x^2+y^2+z^2 = n) ↔
    ¬∃ a b : ℕ, n = 4^a*(8*b+7) := Gram.three_squares

example : ∀ k : ℕ, ∃ x y z : ℕ,
    x*(x+1)/2+y*(y+1)/2+z*(z+1)/2 = k := gauss

example : ∀ n, 1 ≤ n → padded 8 n := theorem1
example : ∀ n, 221 ≤ n → positive 8 n := theorem1_positive
example : ∀ n, 1 ≤ n → (¬ positive 8 n ↔ n ∈ Strict.exceptions8) := theorem1_exact
example : ¬ positive 8 220 := sharp_eight
example : Strict.exceptions8.card = 68 ∧ Strict.exceptions.card = 85 ∧
    250 ∈ Strict.exceptions := by decide +kernel

example : N₀ = 46900*2^189-1 := by decide +kernel
example : ∀ F, PeriodInput F → GRH F → ∀ n, 46900*2^189-1 < n → positive 7 n :=
  theorem2_positive
example : ∀ F, PeriodInput F → GRH F → ∀ n, 46900*2^189-1 < n → padded 7 n :=
  theorem2

example : B₇ < N₀ := by decide +kernel
example : Words.PositivePassed 65285684 B₄ → ∀ n, 65285684 ≤ n → n ≤ B₄ → positive 4 n :=
  four_large
example : Words.PositivePassed 65285684 B₄ → ∀ n, 1 ≤ n → n ≤ B₇ → padded 7 n := theorem3
example : Words.PositivePassed 65285684 B₄ → ∀ n, 251 ≤ n → n ≤ B₇ → positive 7 n :=
  large_interval
example : Words.PositivePassed 65285684 B₄ → ∀ n, 1 ≤ n → n ≤ B₇ →
    (¬ positive 7 n ↔ n ∈ Strict.exceptions) := large_exact

example : ∀ n, 1 ≤ n → n ≤ 29411936678556244965131 → padded 7 n := theorem3_basic
example : ∀ n, 65285684 ≤ n → n ≤ 10^10 → positive 4 n := strictFour
example : ∀ n, 65285684 ≤ n → n ≤ 10^11 → positive 4 n := batchFour
example : ∀ n, 251 ≤ n → n ≤ 5743135375240498142992904298156 → positive 7 n := kernel_positive
example : ∀ n, 251 ≤ n → n ≤ 13892691895960432335033106033033339 → positive 7 n :=
  batch_positive
example : ∀ n, 1 ≤ n → n ≤ 5743135375240498142992904298156 → padded 7 n := theorem3_kernel
example : ∀ n, 1 ≤ n → n ≤ 13892691895960432335033106033033339 → padded 7 n :=
  theorem3_batch

example : ∀ F, Sharp.Input F → Sharp.GrenieMolteni → GRH F →
    ∀ n, 10^44-1 < n → positive 7 n := Sharp.positive
example : B₄ = oct 302 + oct 981 + oct 7184 + oct 53089 := by decide +kernel
example : B₇ = oct 302 + oct 981 + oct 7184 + oct 53089 + oct 7071066 +
    oct 10855924171 + oct 653039685519817 := by decide +kernel
example : 10^44 ≤ B₇ := Sharp.overlap
example : Words.PositivePassed 65285684 B₄ → ∀ F, Sharp.Input F →
    Sharp.GrenieMolteni → GRH F → ∀ n, 251 ≤ n → positive 7 n := Sharp.sieved_positive
example : Words.PositivePassed 65285684 B₄ → ∀ F, Sharp.Input F →
    Sharp.GrenieMolteni → GRH F → ∀ n, 1 ≤ n → padded 7 n := Sharp.sieved_seven
example : Words.PositivePassed 65285684 B₄ → ∀ F, Sharp.Input F →
    Sharp.GrenieMolteni → GRH F → ∀ n, 1 ≤ n → (¬ positive 7 n ↔ n ∈ Strict.exceptions) :=
  Sharp.sieved_exceptions
example : ∀ F, Even.Input F → Even.PrimeIdeal → SquarefreeGRH F →
    ∀ n, 135*10^32-1 < n → positive 7 n := Even.positive
example : ∀ F, Even.Input F → Even.PrimeIdeal → SquarefreeGRH F →
    ∀ n, 1 ≤ n → padded 7 n := conditional_seven
example : ∀ F, Even.Input F → Even.PrimeIdeal → SquarefreeGRH F →
    ∀ n, 251 ≤ n → positive 7 n := conditional_positive
example : ∀ F, Moment.Input F → SquarefreeGRH F →
    ∀ n, 56*10^29-1 < n → positive 7 n := Moment.large
example : ∀ F, Moment.Input F → SquarefreeGRH F →
    ∀ n, 1 ≤ n → padded 7 n := Moment.seven
example : ∀ F, Moment.Input F → SquarefreeGRH F →
    ∀ n, 251 ≤ n → positive 7 n := Moment.positive
example : ∀ F, Moment.Input F → SquarefreeGRH F →
    ∀ n, 1 ≤ n → (¬ positive 7 n ↔ n ∈ Strict.exceptions) := Moment.exceptions

example : Companion.JonesPall → Companion.Search → ∀ n, 1 ≤ n → padded 7 n :=
  Companion.search_seven
example : Companion.JonesPall → Companion.Search → ∀ n, 251 ≤ n → positive 7 n :=
  Companion.search_positive
example : Companion.JonesPall → Companion.Search → ∀ n, 1 ≤ n →
    (¬ positive 7 n ↔ n ∈ Strict.exceptions) := Companion.search_exceptions

example : Companion.JonesPall → Companion.Board → ∀ n, 1 ≤ n → padded 7 n :=
  Companion.board_seven
example : Companion.JonesPall → Companion.Board → ∀ n, 251 ≤ n → positive 7 n :=
  Companion.board_positive
example : Companion.JonesPall → Companion.Board → ∀ n, 1 ≤ n →
    (¬ positive 7 n ↔ n ∈ Strict.exceptions) := Companion.board_exceptions

example : Gram.selected.length = 81 ∧ Gram.selected.Nodup ∧ Gram.selected ⊆ Companion.forms :=
  Gram.selected_count
example : ∀ f ∈ Gram.selected, ∀ n : ℕ, 0 < n →
    (∀ p : ℕ, ∀ [Fact p.Prime], Companion.Represents f 1 n ℤ_[p]) →
      Companion.Represents f 1 n ℤ := Gram.verified
example : Gram.Search → ∀ n, 1 ≤ n → padded 7 n := Gram.search_seven
example : Gram.Search → ∀ n, 251 ≤ n → positive 7 n := Gram.search_positive
example : Gram.Search → ∀ n, 1 ≤ n → (¬ positive 7 n ↔ n ∈ Strict.exceptions) :=
  Gram.search_exceptions
example : Gram.Board → ∀ n, 1 ≤ n → padded 7 n := Gram.board_seven
example : Gram.Board → ∀ n, 251 ≤ n → positive 7 n := Gram.board_positive
example : Gram.Board → ∀ n, 1 ≤ n → (¬ positive 7 n ↔ n ∈ Strict.exceptions) :=
  Gram.board_exceptions

example : Companion.forms.length = 95 ∧ Companion.forms.Nodup := Companion.form_count
example : ∀ f ∈ Companion.forms, ∀ n : ℕ, 0 < n →
    (∀ p : ℕ, ∀ [Fact p.Prime], Companion.Represents f 1 n ℤ_[p]) →
      Companion.Represents f 1 n ℤ := Switch.jonesPall
example : Companion.Search → ∀ n, 1 ≤ n → padded 7 n := Switch.search_seven
example : Companion.Search → ∀ n, 251 ≤ n → positive 7 n := Switch.search_positive
example : Companion.Search → ∀ n, 1 ≤ n → (¬ positive 7 n ↔ n ∈ Strict.exceptions) :=
  Switch.search_exceptions
example : Companion.Board → ∀ n, 1 ≤ n → padded 7 n := Switch.board_seven
example : Companion.Board → ∀ n, 251 ≤ n → positive 7 n := Switch.board_positive
example : Companion.Board → ∀ n, 1 ≤ n → (¬ positive 7 n ↔ n ∈ Strict.exceptions) :=
  Switch.board_exceptions
example : ∀ {L x y z n : ℤ}, x^2+y^2+L*z^2=n →
    ((L=1 ∨ L=2) ∧ n%8=1 ∨ L=3 ∧ n%4=1 ∧ n%3=1) →
    ¬ IsSquare n → x ≠ 0 → ∃ t : Switch.Turn L x y z n, Switch.Target L t.p :=
  Switch.take_turn

example : Switch.triples = [
  (1,1,1),(1,1,2),(1,1,3),(1,1,4),(1,1,5),(1,1,6),(1,1,8),
  (1,1,9),(1,1,12),(1,1,16),(1,1,24),(1,2,2),(1,2,3),(1,2,4),
  (1,2,5),(1,2,6),(1,2,8),(1,2,10),(1,2,16),(1,2,32),(1,3,3),
  (1,3,4),(1,3,6),(1,3,9),(1,3,10),(1,3,12),(1,3,18),(1,3,30),
  (1,3,36),(1,4,4),(1,4,6),(1,4,8),(1,4,12),(1,4,16),(1,4,24),
  (1,4,36),(1,5,5),(1,5,8),(1,5,10),(1,5,25),(1,5,40),(1,6,6),
  (1,6,9),(1,6,16),(1,6,18),(1,6,24),(1,8,8),(1,8,16),(1,8,24),
  (1,8,32),(1,8,40),(1,8,64),(1,9,9),(1,9,12),(1,9,24),(1,10,30),
  (1,12,12),(1,16,16),(1,16,24),(1,16,48),(1,24,24),(1,24,72),(1,40,120),
  (1,48,144),(2,2,3),(2,3,3),(2,3,6),(2,3,8),(2,3,9),(2,3,12),
  (2,3,18),(2,3,48),(2,5,6),(2,5,10),(2,5,15),(2,6,9),(2,6,15),
  (3,3,4),(3,3,8),(3,4,4),(3,4,12),(3,4,36),(3,8,8),(3,8,12),
  (3,8,24),(3,8,48),(3,8,72),(3,10,30),(3,16,48),(3,40,120),(5,6,15),
  (5,8,24),(5,8,40),(8,9,24),(8,15,24)] := by decide +kernel

example : ∀ a b c : ℕ, (a,b,c) ∈ Switch.triples → ∀ n : ℕ,
    (∀ d : ℕ, 0 < d → ∃ x y z : ℕ, a*x^2+b*y^2+c*z^2 ≡ n [MOD d]) →
    ∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2 := Switch.congruences

example : ∀ a b c : ℕ, (a,b,c) ∈ Switch.triples → ∀ n : ℕ,
    (∀ p ∈ ([2,3,5] : List ℕ), ∀ k : ℕ, ∃ x y z : ℕ, a*x^2+b*y^2+c*z^2 ≡ n [MOD p^k]) →
    ∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2 := Switch.at_powers

example : ∀ a b c : ℕ, (a,b,c) ∈ Switch.triples → ∀ n : ℕ,
    (∃ x y z : ℕ, a*x^2+b*y^2+c*z^2 ≡ n [MOD 120*n]) ↔
    (∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2) := Switch.single

example : ∀ C : ℕ, (∀ a b c : ℕ, (a,b,c) ∈ Switch.triples → ∀ n : ℕ, 0 < n →
    (∃ x y z : ℕ, a*x^2+b*y^2+c*z^2 ≡ n [MOD C*n]) →
    ∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2) ↔ 120 ∣ C := Switch.optimal

example : Table.triples = Switch.triples ++
    [(1,12,36),(1,1,21),(1,21,21),(1,9,21),(3,7,63),(3,3,7),(3,7,7)] := by
  decide +kernel

example : Table.entries.length = 102 ∧ Table.entries.Nodup := Table.count
example : ∀ f ∈ Table.entries, ∀ n : ℕ, 0 < n →
    (∀ p : ℕ, ∀ [Fact p.Prime], Companion.Represents f 1 n ℤ_[p]) →
      Companion.Represents f 1 n ℤ := Table.regular

example : ∀ a b c : ℕ, (a,b,c) ∈ Table.triples → ∀ n : ℕ,
    (∀ d : ℕ, 0 < d → ∃ x y z : ℕ, a*x^2+b*y^2+c*z^2 ≡ n [MOD d]) ↔
    (∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2) := Table.equivalent

example : ∀ a b c : ℕ, (a,b,c) ∈ Table.triples → ∀ n : ℕ,
    (∀ p ∈ ([2,3,5,7] : List ℕ), ∀ k : ℕ, ∃ x y z : ℕ, a*x^2+b*y^2+c*z^2 ≡ n [MOD p^k]) →
    ∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2 := Table.at_powers

example : ∀ a b c : ℕ, (a,b,c) ∈ Table.triples → ∀ n : ℕ,
    (∃ x y z : ℕ, a*x^2+b*y^2+c*z^2 ≡ n [MOD 840*n]) ↔
    (∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2) := Table.single

example : ∀ C : ℕ, (∀ a b c : ℕ, (a,b,c) ∈ Table.triples → ∀ n : ℕ, 0 < n →
    (∃ x y z : ℕ, a*x^2+b*y^2+c*z^2 ≡ n [MOD C*n]) →
    ∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2) ↔ 840 ∣ C := Table.optimal

example : ∀ a b c : ℕ, (a,b,c) ∈ Table.triples → ∀ n : ℕ,
    Table.pass a b c n ↔ ∃ x y z : ℕ, n = a*x^2+b*y^2+c*z^2 := Table.bounded

example : ∀ a b c n : ℕ, Table.pass a b c n ↔
    n = 0 ∨ ∀ p ∈ ([2,3,5,7] : List ℕ), Table.TestAt p n a b c := by intros; rfl

example : ∀ {p n a b c : ℕ} [Fact p.Prime], p ∈ ([2,3,5,7] : List ℕ) → n ≠ 0 →
    (Table.TestAt p n a b c ↔ Companion.Represents ⟨a,b,c⟩ 1 n ℤ_[p]) :=
  Table.local_iff

example : (Table.Places.map fun p => (Companion.eps p+2)*(Table.width p)^3).sum = 432 :=
  Table.count_bound

example : ∀ {g : Companion.Triple} {h n p m k : ℕ} [Fact p.Prime],
    p ∈ ([2,3,5,7] : List ℕ) → k ≤ m →
    (Companion.Profile g h n p m k ↔
      ∀ r : Fin (p^(m+1+Companion.eps p)), r.val ≡ n [MOD p^k] → r.val ≠ 0 →
        Table.TestAt p r.val (h*g.a) (h*g.b) (h*g.c)) := Table.profile_iff

set_option maxRecDepth 4096 in
example : ¬ Table.pass 1 21 21 241 := by decide +kernel

set_option maxRecDepth 4096 in
example : Table.pass 1 1 1 (8*10^100+3) := by decide +kernel

set_option maxRecDepth 4096 in
example : ¬ Table.pass 1 1 1 (4^20*7) := by decide +kernel

/-! Endpoints and intermediate statements used to interpret the results. -/

example : ∀ n, padded 8 n := fun n => (rep_iff 8 n).mp (eight n)
example : padded 7 0 := (rep_iff 7 0).mp (seven_kernel 0 (by decide) (by decide +kernel))
example : ¬ positive 7 250 := (kernel_exact 250 (by decide) (by decide +kernel)).mpr
    (by decide +kernel)
example : padded 7 17 ∧ ¬ padded 6 17 := by
  have a : 17 ∈ needs 7 := by rw [exactly_seven.1]; decide +kernel
  obtain ⟨_,h,g⟩ := needs_iff.mp a
  exact ⟨(rep_iff 7 _).mp h, fun b => g ((rep_iff 6 _).mpr b)⟩

example : Projective.Hasse → Projective.Bombieri → PrimeBox.Dusart → ∀ n, padded 8 n :=
  fun a b c n => (rep_iff 8 _).mp (Projective.eight a b c n)
example : Projective.Hasse → Projective.Bombieri → PrimeBox.Dusart → ∀ n, padded 8 n :=
  fun a b c n => (rep_iff 8 _).mp (Projective.weighted a b c n)
example : Projective.Hasse → Projective.Bombieri → PrimeBox.Dusart →
    ∀ n, 10^13 ≤ n → positive 8 n := fun a b c _ => Projective.large a b c
example : Projective.Hasse → Projective.Bombieri → PrimeBox.Dusart →
    ∀ n, 221 ≤ n → positive 8 n := Projective.positive
example : Projective.Bombieri → ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ l : ℕ,
    ∀ z w : ZMod p, ¬ (z=0 ∧ w=0) → ‖PrimeBox.S l z w‖ ≤ 6*Real.sqrt p :=
  fun b _ _ => Projective.exp_bound b

example : PrimeBox.GenusOne → PrimeBox.Additive → PrimeBox.Dusart →
    ∀ n, padded 8 n :=
  fun a b c n => (rep_iff 8 _).mp (PrimeBox.components a b c n)
example : ∀ n, 65285684 ≤ n → n ≤ 1188910550135063535623538391963875 → padded 8 n :=
  fun n h g => (rep_iff 8 _).mp (raw_finite n h g)
example : ∀ n, 65285684 ≤ n → n ≤ 100000000 → padded 4 n :=
  fun n h g => (rep_iff 4 _).mp (four_hundred n h g)
example : ∀ a : Waibel.Average, Waibel.petersson a < 1890000000 := Waibel.petersson_bound
example : ∀ n, Waibel.clears n ↔ 29640 ∣ n := Waibel.least_level
example : (CongruenceSubgroup.Gamma0 29640).index = 80640 := Waibel.Row.index
example : ∀ q, Waibel.Genus q → q.gram.det = 59280 := fun _ h => h.determinant

example : ∀ (d : ℕ) (hd : 0 < d), Squarefree d → (d%4 = 1 ∨ d%4 = 2) →
    (Kronecker.symbol hd).conductor = 4*d := fun _ hd => Kronecker.full hd
example : ∀ {D q qt qa}, Artin.Data D q qt qa → qt = D^2 := Artin.twist_eq
example : ∀ {D q qt qa}, Artin.Data D q qt qa → 0 < q → qa ∣ q^2 := Artin.adj_dvd
example : ∀ {D q qt qa}, Artin.Data D q qt qa → 0 < q →
    qa = (∏ p ∈ q.primeFactors, p)^2 := Artin.adj_exact
example : ∀ {A D q} (B : Chandee.LocalData A D q),
    B.qa = (2*B.twoData.oddLevel)^2 ∧ B.qa.factorization 2 = 2 ∧ B.qa ∣ 7410^2 :=
  fun B => ⟨B.qa_exact,B.qa_two,B.qa_small⟩
example : ∀ {A D q} (B : Chandee.LocalData A D q),
    (B.twoData.τ = .steinberg ∧ B.qa = q^2) ∨ (B.twoData.τ = .tame ∧ 4*B.qa = q^2) :=
  fun B => Artin.adj_type B.artin B.twoData B.level
example : ∀ {A d f} (M : Mass A d f), A ∣ 3705 → ∀ x, 2^flag A 19 * M.stab x ≤ 8 :=
  Mass.stabilizer
example : ∀ {A d f} (M : Even.Volume A d f), A ∣ 3705 →
    ∀ x, 2^flag A 19 * M.stab x * 3^flag A 5 ≤ 24 := Even.Volume.stabilizer
example : ∀ {F : LFamily} {m} {s : Shape m} (P : Packet F s) (i : Fin P.d),
    (P.data i).qt.factorization 2 = 6 ∧
    ∀ p, p.Prime → 2 < p → p ∣ Delta s → (P.data i).qt.factorization p = 2 :=
    Packet.exponents
example : ∀ {F : LFamily} {m b} {s : Shape m} [NeZero b] (P : Even.Family F b s),
    Even.choice b m → ∀ i : Fin P.d, (P.data i).qt.factorization 2 = 2*b+2 ∧
    ∀ p, p.Prime → 2 < p → p ∣ Even.disc b s → (P.data i).qt.factorization p = 2 :=
    Even.Family.exponents

open Pollock.Orbit Pollock.Lattice in
example : ∀ {p : ℕ} [Fact p.Prime], p % 2 = 1 → Nonempty (Split.Data ℤ_[p]) :=
  fun {_} _ => Split.exists_at

open Pollock.Orbit in
example : ∀ {p e : ℕ} [Fact p.Prime] (A : Split.M ℤ_[p]) (u : ℤ_[p]ˣ),
    A.det = (p:ℤ_[p])^e*(u:ℤ_[p]) →
    ∃! i : Index (p^e), ∃ B : Split.M ℤ_[p], IsUnit B.det ∧ A*B=i.matrix ℤ_[p] :=
  Hermite.cosets

open Pollock.Orbit in
example : ∀ {s : ℕ}, 0 < s → Fintype.card (Translations s) = ∑ a ∈ s.divisors, a :=
  Translations.sum_divisors

open Pollock.Orbit in
example : ∀ {p : ℕ} [Fact p.Prime] {z : ℂ} {f : Split.M ℤ_[p] → ℂ},
    Powers.LocalEigen p z f → ∀ e, ∑ i : Index (p^e), f (i.matrix ℤ_[p]) =
    Powers.poly p z e * f 1 := Powers.LocalEigen.all

open Pollock.Orbit in
example : ∀ {s : ℕ} {x : ℂ} {y : Translations s → ℂ} {z : ℕ → ℂ},
    Eigen s z x y → ∑ i, y i =
    (∏ p ∈ s.primeFactors, Powers.poly p (z p) (s.factorization p)) * x := Eigen.evaluate

open Pollock.Orbit Pollock.Lattice in
example : ∀ {m s} (C : Compact m) (v : Valid m s) {t h : Action} {ξ : V ℤ},
    Fixes t ξ → Aligned h ξ m → ∀ i : Translations s,
    C.same (t*h*move v i) 1 → FromVector ξ m s := recover

open Pollock.Orbit Pollock.Lattice in
example : ∀ {m N : ℕ}, m ∣ 7410 → m ∣ N → 0 < N → ∀ {ξ : V ℤ},
    sqn ξ = N → Aligned (Alignment.align ξ m) ξ m := Alignment.aligned

open Pollock.Torus in
example : ∀ {p D : ℕ} [Fact p.Prime] (R : Haar.Ramified p D),
    R.ν.real Set.univ = 2 * (Real.sqrt ((p:ℝ)^D.factorization p))⁻¹ := Haar.Ramified.volume

open Pollock.Orbit Pollock.Lattice Pollock.Torus in
example : ∀ {p : ℕ} [Fact p.Prime] {m N D : ℕ} {C : Catalogue m} {y : V ℤ_[p]}
    (T : CST.Test C D y), m ∣ N → Squarefree N → (p = 2 ∨ p ∣ m) →
    Local m y → sqn y = N → T.integral = 2 * part D p := CST.Test.evaluate

open Pollock.Torus in
example : ∀ {A D q} (B : Chandee.LocalData A D q),
    Factors.raw B 2 (2*part D 2) = part D 2 := by
  intro A D q B
  have n : 2 ∉ removed A := fun g => lt_irrefl _ (Chandee.four_primes g).1
  rw [Factors.multiplier B (Or.inl rfl),beta,ite_eq_left rfl,ite_eq_right n,
    dyadicFactor,mul_one,mul_one]

example : ∀ {K : Type} [Field K] [CharZero K] {B : Spin.A K},
    Spin.Proper B → ∃ a, Spin.Word B a := by
  intros K _ _ B h
  exact Spin.decomposition h

example : ∀ {K : Type} [Field K] [CharZero K] {B : Spin.A K} {a : K},
    Spin.DiagNorm B a ↔ Spin.SpinNorm B a := by
  intros K _ _ B a
  exact Spin.diagonal_iff

example : ∀ L : Spin.Family, Spin.Genus L ↔ Spin.SpinorGenus L := Spin.genus_iff_spinor

open Pollock.Orbit in
example : ∀ {m s d p : ℕ} [Fact p.Prime] {v : Valid m s}
    (X : Chart v d) (D : Split.Data ℤ_[p]) (f : Fin (d+1) → ℂ) (z : ℂ),
    p%2=1 → ¬p ∣ m → X.Equation D f z → ∀ {x}, Action.Restricted x →
    ∑ i : Index p, f (X.label (x*hop D i)) = z*f (X.label x) := by
  intro m s d p _ v X D
  exact X.extend D

open Pollock.Orbit in
attribute [local instance] Pollock.Orbit.pr in
example : ∀ {m s d : ℕ} {v : Valid m s} (X : Chart v d) (f : Fin (d+1) → ℂ)
    (x : Action), Action.Restricted x → ∀ z : ℕ → ℂ,
    (∀ p : ↥s.primeFactors, X.Equation (Bundle.data v p) f (z p.val)) →
    ∑ i : Translations s, f (X.label (x*move v i)) =
      (∏ p ∈ s.primeFactors, Powers.poly p (z p) (s.factorization p)) * f (X.label x) := by
  intro m s d v X f x hx z h
  exact (X.eigen f x hx z h).evaluate

example : ∀ {r D l : ℕ} (q : Shape r) (B : Chandee.LocalData q.A D l)
    {p : ℕ}, p ∈ q.s.primeFactors →
    (Chandee.Tower.action q B).alpha p + ((Chandee.Tower.action q B).alpha p)⁻¹ =
      ((2*B.c p 1:ℝ):ℂ) := Chandee.Tower.same_root

noncomputable section
open Pollock.Canonical

example : ∀ z : Cosets K, ∃ g : Hurwitz.G, g • point K 1 = z := class_one

example : {g : Hurwitz.G // g • point K 1 = point K 1} ≃ Fin 24 := base_equiv

example : ∀ {A s : ℕ}, A ∣ 3705 → ∀ v : Orbit.Valid A s,
    ∃ d, Nonempty (Orbit.Chart v d) := plain_exists

example : ∀ {A s : ℕ}, A ∣ 3705 → ∀ v : Orbit.Valid (2*A) s,
    ∃ d, Nonempty (Orbit.Chart v d) := marked_exists

example : ∀ {m A r : ℕ} (_D : Hurwitz.Base), Level m A r → ∀ C : Orbit.Catalogue m,
    m ∣ 7410 → Slice K (U C) (Stabilizer.Directions A r) := direct

example : ∀ {m A r : ℕ} (_D : Hurwitz.Base), Level m A r → ∀ C : Orbit.Catalogue m,
    m ∣ 7410 → Slice (U C) K (Stabilizer.Choices A) := Canonical.reverse

example : ∀ {A s d : ℕ} {v : Orbit.Valid A s} {f : Fin d → ℝ} (ha : A ∣ 3705)
    (X : Orbit.Chart v d) (F : Orbit.Frame (plainMass ha X) f),
    View X (volume ha X F) := fun ha X F => realization ha X F

example : ∀ {F : LFamily} {r b : ℕ} {q : Shape r} [NeZero b] (P : Even.Family F b q),
    Moment.Geometry P := Moment.geometry

example : ∀ F, Moment.Input F = Even.Input F := fun _ => rfl

end

noncomputable section
open Pollock.Toric MeasureTheory

example : ∀ {m N : ℕ} (S : Setup m N) (C : Orbit.Catalogue m), Finite (Site S C) :=
  finite_sites

example : ∀ {m N : ℕ} (S : Setup m N) (C : Orbit.Catalogue m) (x y : Site S C),
    ∃ t : Axis N, t • x = y := moves

example : ∀ {m N : ℕ} (S : Setup m N) (C : Orbit.Catalogue m) (z : Site S C),
    ∃ t : Axis N, t.val.val.Restricted ∧ site S C t = z := finite_lift

example : ∀ {m N : ℕ} {S : Setup m N} {C : Orbit.Catalogue m}
    [MeasurableSpace (Domain N)] {ν : Measure (Domain N)} [IsProbabilityMeasure ν],
    Law S C ν → ∀ f, (∫ ω, f (projection S C ω) ∂ν) = mean S C f := haar_mean

example : ∀ {F : LFamily} {m : ℕ} {q : Shape m} (P : Packet F q),
    P.period = Toric.period (Toric.odd q) P.X P.frame := fun _ => rfl

example : ∀ {F : LFamily} {r b : ℕ} {q : Shape r} [NeZero b] (P : Even.Family F b q),
    P.period = Toric.period (Toric.even q (Even.ramified q P.valid)) P.X P.frame := fun _ => rfl

end

noncomputable section
open Pollock.Explicit Pollock.Poisson

example : ∀ F, Sharp.Input F = PeriodInput F := fun _ => rfl

example : ∀ {I J : Type} [Countable I] [Countable J] {D : Data I J},
    D.Ray → ∀ H : Profile, ∀ {L : ℝ}, 0 < L → D.Identity (H.window L) :=
  fun R H _ h => R.formula H h

example : ∀ {s : Side} {A : Arch s} {C : ℝ} {F : ℂ → ℂ} {c : ℕ → ℕ → ℝ}
    (T : Source A C F c), CriticalLine F → ∀ {X : ℕ}, 1 < X → Formula T.spectrum X c :=
  Source.poisson

example : ∀ {q X : ℕ} {c : Chandee.Coeff} {F : ℂ → ℂ},
    Source .standard (L q/2) F (fun p k => 2*c p k) → CriticalLine F →
    1 < X → Chandee.Contour.Formula q X F c := fun T g h => T.contour g h

example : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    Explicit.Derivative χ.LFunction (fun n => (χ n).re) := Explicit.dirichlet

example : ∀ {F : ℂ → ℂ} {c : ℕ → ℝ}, Regular F → Explicit.Derivative F c →
    Edge.Expansions F c := Explicit.Derivative.expansions

example : ∀ {F : ℂ → ℂ}, Jensen.Aligned F → ∀ {b c : ℝ}, 0 < b → 0 < c →
    HasSum (Jensen.target F b c) (Jensen.height F b - Jensen.height F c) :=
  fun h _ _ hb hc => h.sum_inc hb hc

example : ∀ {F : ℂ → ℂ}, Jensen.Aligned F → ∀ {u : ℝ}, 0 < u →
    HasSum (fun y => Jensen.terms F y u) (deriv (Jensen.height F) u) :=
  fun h _ hu => h.fractions hu

example : ∀ {s : Side} {A : Arch s} {C : ℝ} {F : ℂ → ℂ},
    Jensen.Completed A C F → CriticalLine F → Nonempty (Spectrum A C F) :=
  Jensen.Completed.spectrum

example : ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
    χ.IsPrimitive → χ.IsQuadratic → Jensen.Slow (Jensen.Chi.whole χ) := Jensen.Chi.slow

example : (∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), CriticalLine χ.LFunction) →
    Explicit.Character.Hadamard := Jensen.Chi.hadamard

example : (∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), CriticalLine χ.LFunction) →
    Moment.Tent.GuinandWeil := fun g => Explicit.Character.Hadamard.tents (Jensen.Chi.hadamard g) g

example : Explicit.Character.Hadamard →
    (∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), CriticalLine χ.LFunction) →
    Moment.Tent.GuinandWeil := Explicit.Character.Hadamard.tents

example : ∀ {m : ℕ} {F : LFamily} {q : Shape m} (P : Packet F q),
    Sharp.ExplicitFormula Sharp.Series.concrete P := Sharp.Identities.formula

example : ∀ {r b : ℕ} [NeZero b] {F : LFamily} {q : Shape r} (P : Even.Family F b q),
    Even.Formula Sharp.Series.concrete P := Even.Identities.formula

end

def form (m : ℕ) := ∃ x y z : ℕ, m = 15*x^2 + 19*y^2 + 26*z^2

example : ∀ F, PeriodInput F → GRH F → ∀ m, m%2 = 1 → 10^40 ≤ m → form m :=
  conditional_form
example : ∀ F, Sharp.Input F → GRH F → ∀ m, m%2 = 1 → 3*10^29 ≤ m → form m :=
  Sharp.conditional_form
example : ∀ F, Even.Input F → SquarefreeGRH F →
    ∀ m, (m%8 = 2 ∨ m%8 = 4) → 9*10^21 ≤ m → form m :=
  Even.conditional_form
example : ∀ F, Moment.Input F → SquarefreeGRH F →
    ∀ m, (m%8 = 2 ∨ m%8 = 4) → 10^20 ≤ m → form m :=
  Moment.conditional_form

example : N₀ = 36799508923704415977987315493554944364400058793170402331852799 := by
  decide +kernel
example : B₄ = 100000000000000 := by decide +kernel
example : B₇ = 185663897915887419770187330982843479761424498 := by decide +kernel

example : ∀ (n : ℕ) (s : Table.Certificate), Table.Valid n s →
    ∃ f : Fin 7 → ℕ, (∀ i, 0 < f i) ∧ n = ∑ i, (2*(f i)^3+f i)/3 := Table.seven

example : Companion.Board ∨ Gram.Board → ∀ n : ℕ, 2^100 ≤ n →
    ∃ s : Table.Certificate, Table.Valid n s := Table.from_board

example : positive 7 (B₇+1) := Table.next_integer
example : positive 7 N₀ := Table.threshold
example : positive 7 (N₀+1) := Table.above_threshold

end Statements
