module

public import Pollock.Projective.Grid

/-! A finite multiplicative cover below the threshold of Dusart's
    inequality. Primality and all gap tests reduce in the kernel. -/
@[expose] public section
noncomputable section
namespace Pollock.Projective
open PrimeBox

def primeTest (b : ℕ) : Prop := 2 ≤ b ∧ b ≤ 400000 ∧ Nat.gcd b (Nat.factorial 640) = 1
instance (b : ℕ) : Decidable (primeTest b) := by unfold primeTest;infer_instance

theorem prime_sound {b : ℕ} (h : primeTest b) : b.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1,?_⟩
  intro d hd hb hdv
  have hs : b.sqrt < 641 := Nat.sqrt_lt.mpr (by linarith only [h.2.1])
  have hh := Nat.dvd_gcd hdv (Nat.dvd_factorial (by omega) (show d ≤ 640 by omega))
  rw [h.2.2,Nat.dvd_one] at hh
  omega

def test : ℕ → List ℕ → Bool
  | a, [] => decide (396738 < a)
  | a, b::bs => decide (primeTest b ∧ 100*b ≤ 101*a) && test b bs

def chain : List ℕ :=
  [
    21713,21929,22147,22367,22573,22787,23011,23227,23459,23689,23917,
    24151,24391,24631,24877,25121,25367,25609,25849,26107,26357,26597,
    26861,27127,27397,27653,27919,28183,28463,28729,29009,29297,29587,
    29881,30169,30469,30773,31079,31387,31699,32009,32327,32647,32971,
    33289,33619,33941,34273,34613,34949,35291,35617,35969,36319,36677,
    37039,37409,37783,38153,38501,38873,39251,39631,40013,40387,40787,
    41189,41597,41999,42409,42829,43237,43669,44101,44537,44971,45413,
    45863,46309,46771,47237,47701,48163,48623,49109,49597,50087,50587,
    51071,51581,52081,52583,53101,53629,54163,54679,55219,55763,56311,
    56873,57427,57991,58567,59149,59729,60317,60919,61519,62131,62743,
    63367,63997,64633,65269,65921,66571,67231,67901,68567,69247,69931,
    70627,71333,72043,72763,73483,74209,74941,75689,76441,77201,77969,
    78737,79493,80287,81083,81883,82699,83497,84319,85159,85999,86857,
    87721,88591,89459,90353,91253,92153,93059,93983,94907,95819,96769,
    97729,98689,99667,100649,101653,102667,103687,104723,105769,106823,107881,
    108959,110039,111127,112237,113359,114487,115631,116747,117911,119089,120277,
    121469,122663,123887,125119,126359,127609,128879,130147,131447,132761,134087,
    135427,136777,138143,139511,140897,142297,143719,145139,146581,148021,149497,
    150991,152461,153953,155473,157019,158581,160163,161761,163367,164999,166643,
    168293,169957,171653,173359,175081,176819,178571,180347,182141,183959,185797,
    187651,189523,191413,193327,195259,197207,199153,201139,203141,205171,207199,
    209269,211349,213461,215587,217739,219911,222109,224327,226553,228799,231079,
    233371,235699,238039,240379,242779,245183,247633,250109,252607,255133,257671,
    260231,262819,265427,268069,270749,273433,276151,278911,281683,284489,287333,
    290201,293099,296027,298943,301927,304943,307969,311041,314137,317269,320431,
    323623,326831,330097,333397,336727,340079,343433,346867,350293,353783,357319,
    360869,364471,368111,371779,375481,379207,382999,386809,390673,394579,398509]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem verified : test 21500 chain = true := by decide +kernel

theorem chain_sound {x : ℝ} (hx : x ≤ 396738) {a : ℕ} {bs : List ℕ}
    (ha : a ≤ x) (ok : test a bs = true) : ∃ p : ℕ, p.Prime ∧ x < p ∧ 100*(p:ℝ) ≤ 101*x := by
  induction bs generalizing a with
  | nil =>
    have he := of_decide_eq_true ok
    have e : (396738:ℝ) < a := by exact_mod_cast (show 396738 < a from he)
    linarith
  | cons b bs ih =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases lt_or_ge x b with e|e
    · have h : 100*(b:ℝ) ≤ 101*a := by exact_mod_cast ok.1.2
      exact ⟨b,prime_sound ok.1.1,e,by linarith⟩
    exact ih e ok.2

theorem bridge (d : Dusart) {x : ℝ} (hx : 21500 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 100*(p:ℝ) ≤ 101*x := by
  rcases le_or_gt x 396738 with h|h
  · exact chain_sound h (by norm_num; exact hx) verified
  have e : (2:ℝ) ≤ Real.log x := by
    have hl := lowLog (x := 10) (y := 1) (k := 2) (n := 1)
      (by decide) (by decide) (by decide +kernel)
    norm_num [L] at hl
    exact hl.trans (Real.log_le_log (by norm_num) (by linarith))
  have he : 1/(25*(Real.log x)^2) ≤ 1/100 := by
    have hh := pow_le_pow_left₀ (by norm_num) e 2
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  obtain ⟨p,hp,hxp,hpx⟩ := d x h
  exact ⟨p,hp,hxp,by linarith only [hpx,mul_le_mul_of_nonneg_left he (show 0 ≤ x by linarith)]⟩

theorem short (d : Dusart) {n : ℕ} (hn : 10^13 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 21500 ≤ p ∧ n ≤ p^3 ∧ 100^3*p^3 ≤ 101^3*n := by
  let x := (n:ℝ) ^ ((↑(3:ℕ):ℝ)⁻¹)
  have hx : 0 ≤ x := by unfold x; positivity
  have ec : x^3 = (n:ℝ) := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hn' : (10:ℝ)^13 ≤ n := by exact_mod_cast hn
  have xbig : (21500:ℝ) ≤ x := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) hx (show (3:ℕ) ≠ 0 by decide),ec]
    linarith
  obtain ⟨p,hp,hxp,hpx⟩ := bridge d xbig
  refine ⟨p,hp,?_,?_,?_⟩
  · exact_mod_cast xbig.trans hxp.le
  · have h := pow_le_pow_left₀ hx hxp.le 3
    rw [ec] at h
    exact_mod_cast h
  · have h' := pow_le_pow_left₀ (by positivity) hpx 3
    rw [mul_pow,mul_pow,ec] at h'
    exact_mod_cast h'

end Pollock.Projective
