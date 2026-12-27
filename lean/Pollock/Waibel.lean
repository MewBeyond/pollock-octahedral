module

public import Pollock.Basic

/-! Exact finite constants in the independent Petersson norm estimate.
    A local row consists of a coset multiplicity and a Gauss kernel size. -/
@[expose] public section
namespace Pollock.Waibel

def mult (p e i : ℕ) : ℕ :=
  if i = 0 then p^e else if i = e then 1 else (p-1)*p^(e-i-1)

def radical (d : ℕ) : ℕ := d.gcd 30 * d.gcd 38 * d.gcd 52

def divisor (j : Fin 64) : ℕ :=
  2^(j.val%4) * 3^(j.val/4%2) * 5^(j.val/8%2) * 13^(j.val/16%2) * 19^(j.val/32)

def count (j : Fin 64) : ℕ :=
  mult 2 3 (j.val%4) * mult 3 1 (j.val/4%2) * mult 5 1 (j.val/8%2) *
  mult 13 1 (j.val/16%2) * mult 19 1 (j.val/32)

def rows : List (Fin 64) := List.finRange 64

theorem all_rows : rows.length = 64 ∧
    (rows.map divisor).Nodup ∧ ∀ j : Fin 64, divisor j ∣ 29640 := by
  decide +kernel

theorem cusp_totals : (rows.map count).sum = 80640 ∧
    (rows.map (fun j => count j * radical (divisor j))).sum = 56*59280 := by
  decide +kernel

theorem gaussian_constants :
    4*43^2 < 3*50^2 ∧ 50*27*1400*1401 < 1399^3 ∧ 29640 < 4*87^2 ∧
      4*56*59280*50^3*51^2*87 < 1890000000*43^3*50^2 := by
  decide +kernel

end Pollock.Waibel
