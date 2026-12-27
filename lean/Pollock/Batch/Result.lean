module

public import Pollock.Batch.Four44
public import Pollock.StrictSmall

/-! Extended kernel computation. No external coverage assumption is used.
    Keeping this module separate makes the larger proof an optional build. -/
@[expose] public section
namespace Pollock

theorem batchFour : Strict.Range 4 65285684 100000000000 := by
  have h0 := batchFour01
  have h1 := Strict.join 4 65285684 2372152883 4679020083 h0 batchFour02
  have h2 := Strict.join 4 65285684 4679020083 6985887283 h1 batchFour03
  have h3 := Strict.join 4 65285684 6985887283 9292754483 h2 batchFour04
  have h4 := Strict.join 4 65285684 9292754483 11599621683 h3 batchFour05
  have h5 := Strict.join 4 65285684 11599621683 13906488883 h4 batchFour06
  have h6 := Strict.join 4 65285684 13906488883 16213356083 h5 batchFour07
  have h7 := Strict.join 4 65285684 16213356083 18520223283 h6 batchFour08
  have h8 := Strict.join 4 65285684 18520223283 20827090483 h7 batchFour09
  have h9 := Strict.join 4 65285684 20827090483 23133957683 h8 batchFour10
  have h10 := Strict.join 4 65285684 23133957683 25440824883 h9 batchFour11
  have h11 := Strict.join 4 65285684 25440824883 27747692083 h10 batchFour12
  have h12 := Strict.join 4 65285684 27747692083 30054559283 h11 batchFour13
  have h13 := Strict.join 4 65285684 30054559283 32361426483 h12 batchFour14
  have h14 := Strict.join 4 65285684 32361426483 34668293683 h13 batchFour15
  have h15 := Strict.join 4 65285684 34668293683 36975160883 h14 batchFour16
  have h16 := Strict.join 4 65285684 36975160883 39282028083 h15 batchFour17
  have h17 := Strict.join 4 65285684 39282028083 41588895283 h16 batchFour18
  have h18 := Strict.join 4 65285684 41588895283 43895762483 h17 batchFour19
  have h19 := Strict.join 4 65285684 43895762483 46202629683 h18 batchFour20
  have h20 := Strict.join 4 65285684 46202629683 48509496883 h19 batchFour21
  have h21 := Strict.join 4 65285684 48509496883 50816364083 h20 batchFour22
  have h22 := Strict.join 4 65285684 50816364083 53123231283 h21 batchFour23
  have h23 := Strict.join 4 65285684 53123231283 55430098483 h22 batchFour24
  have h24 := Strict.join 4 65285684 55430098483 57736965683 h23 batchFour25
  have h25 := Strict.join 4 65285684 57736965683 60043832883 h24 batchFour26
  have h26 := Strict.join 4 65285684 60043832883 62350700083 h25 batchFour27
  have h27 := Strict.join 4 65285684 62350700083 64657567283 h26 batchFour28
  have h28 := Strict.join 4 65285684 64657567283 66964434483 h27 batchFour29
  have h29 := Strict.join 4 65285684 66964434483 69271301683 h28 batchFour30
  have h30 := Strict.join 4 65285684 69271301683 71578168883 h29 batchFour31
  have h31 := Strict.join 4 65285684 71578168883 73885036083 h30 batchFour32
  have h32 := Strict.join 4 65285684 73885036083 76191903283 h31 batchFour33
  have h33 := Strict.join 4 65285684 76191903283 78498770483 h32 batchFour34
  have h34 := Strict.join 4 65285684 78498770483 80805637683 h33 batchFour35
  have h35 := Strict.join 4 65285684 80805637683 83112504883 h34 batchFour36
  have h36 := Strict.join 4 65285684 83112504883 85419372083 h35 batchFour37
  have h37 := Strict.join 4 65285684 85419372083 87726239283 h36 batchFour38
  have h38 := Strict.join 4 65285684 87726239283 90033106483 h37 batchFour39
  have h39 := Strict.join 4 65285684 90033106483 92339973683 h38 batchFour40
  have h40 := Strict.join 4 65285684 92339973683 94646840883 h39 batchFour41
  have h41 := Strict.join 4 65285684 94646840883 96953708083 h40 batchFour42
  have h42 := Strict.join 4 65285684 96953708083 99260575283 h41 batchFour43
  have h43 := Strict.join 4 65285684 99260575283 100000000000 h42 batchFour44
  exact h43

def batchLimit : ℕ := 13892691895960432335033106033033339

theorem batch_positive : Strict.Range 7 251 batchLimit :=
  Strict.positive_seven (i := 223534) (j := 61017958) (l := 275185716287) batchFour
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem batch_exact (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ batchLimit) :
    ¬ Strict.Sum 7 n ↔ n ∈ Strict.exceptions :=
  Strict.characterize batch_positive n hn hu

theorem theorem3_batch (n : ℕ) (_lo : 1 ≤ n) (hi : n ≤ batchLimit) :
    ∃ f : Fin 7 → ℕ, n = ∑ i, oct (f i) :=
  Strict.at_most batch_positive n hi

end Pollock
