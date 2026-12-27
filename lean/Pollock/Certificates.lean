module

public import Pollock.Seven

/-! Finite certificates. All examples below have positive indices.
    The logarithmic estimates and GRH are not imported. -/
@[expose] public section
namespace Pollock.Certificate

abbrev Check (n a b u m x y z : ℕ) : Prop :=
  let t := 2^a*3^b
  2^63 ≤ t ∧ 46900*t^3 ≤ n ∧ n ≤ 50580*t^3 ∧
  0 < u ∧ u ≤ 24*t ∧ m%2 = 1 ∧ 10^40 ≤ m ∧ m < 3375*t^2 ∧
  n = centre t + oct u + 4*t*m ∧ m = ternary x y z

theorem seven {n a b u m x y z : ℕ} (h : Check n a b u m x y z) :
    PositiveSeven n := by
  obtain ⟨_,_,_,hu,_,_,_,hm,e,q⟩ := h
  exact assemble e hu hm ⟨x,y,z,q⟩

theorem first : PositiveSeven threshold :=
  seven (show Check threshold 63 0 110680464442257309696
    184347972279418412581283193576160428556277
    110859662721063212692 571973118867 817508226601 by decide +kernel)

theorem next : PositiveSeven (threshold+1) :=
  seven (show Check (threshold+1) 63 0 36893488147419103233
    207940883052603479381336712715134853010761
    117740076171370939978 654398860223 475890359055 by decide +kernel)

theorem forty : PositiveSeven (10^80) :=
  seven (show Check (10^80) 20 40 103143728164417779837960192
    440172248745038107297890039286627687703899001989136181
    171303288301779369218688876 467814529638835 290927112482921 by decide +kernel)

theorem hundred : PositiveSeven (10^100) :=
  seven (show Check (10^100) 58 30 1203917750281472728923907452567552
    4580119509629037974006820976320938344663227693067101951202653957701
    552576963546197666618483490827032 1270448958153485133 2724109085010881575 by decide +kernel)

end Pollock.Certificate
