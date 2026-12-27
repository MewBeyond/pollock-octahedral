import Pollock.Explicit.PrimeTest
import Pollock.Explicit.Integration
import Pollock.Explicit.Contour

open Pollock
#print Explicit.Profile
#print Explicit.Data
#print Explicit.Data.Ray
#print Explicit.Data.Identity
#print Explicit.Euler
#print Explicit.Derivative
#print Explicit.Source
#print Explicit.Character.Zeros
#print Explicit.Character.Hadamard

#print axioms Pollock.Explicit.polynomial_test
#print axioms Pollock.Explicit.probe_bound
#print axioms Pollock.Explicit.probe_continuous
#print axioms Pollock.Explicit.test_zero
#print axioms Pollock.Explicit.uniqueness
#print axioms Pollock.Explicit.weight_le
#print axioms Pollock.Explicit.integrable_weight
#print axioms Pollock.Explicit.Envelope.summable
#print axioms Pollock.Explicit.Envelope.estimate
#print axioms Pollock.Explicit.Envelope.continuous
#print axioms Pollock.Explicit.Envelope.transform
#print axioms Pollock.Explicit.Profile.raw
#print axioms Pollock.Explicit.Profile.slope
#print axioms Pollock.Explicit.Profile.continuous
#print axioms Pollock.Explicit.Profile.right
#print axioms Pollock.Explicit.Profile.left
#print axioms Pollock.Explicit.Profile.nonneg
#print axioms Pollock.Explicit.Profile.bound
#print axioms Pollock.Explicit.Profile.difference
#print axioms Pollock.Explicit.Profile.weighted
#print axioms Pollock.Explicit.Profile.shifted
#print axioms Pollock.Explicit.Profile.compact
#print axioms Pollock.Explicit.Profile.product_bound
#print axioms Pollock.Explicit.Profile.product_ok
#print axioms Pollock.Explicit.Profile.conv_bound
#print axioms Pollock.Explicit.Profile.conv_continuous
#print axioms Pollock.Explicit.Profile.absolute
#print axioms Pollock.Explicit.Profile.transmute
#print axioms Pollock.Explicit.mild_wave
#print axioms Pollock.Explicit.Profile.oscillation_deriv
#print axioms Pollock.Explicit.Profile.parts
#print axioms Pollock.Explicit.Profile.rest
#print axioms Pollock.Explicit.Profile.decay
#print axioms Pollock.Explicit.mild_radius
#print axioms Pollock.Explicit.radius_weight
#print axioms Pollock.Explicit.Profile.arch_ok
#print axioms Pollock.Explicit.Profile.arch_eq
#print axioms Pollock.Explicit.Profile.arch_bound
#print axioms Pollock.Explicit.Profile.arch_continuous
#print axioms Pollock.Explicit.Profile.arch_eval
#print axioms Pollock.Explicit.wave_eval
#print axioms Pollock.Explicit.mild_pole
#print axioms Pollock.Explicit.pole_eval
#print axioms Pollock.Explicit.Data.Ray.pos
#print axioms Pollock.Explicit.Data.Ray.zeros
#print axioms Pollock.Explicit.Data.Ray.archimedean
#print axioms Pollock.Explicit.Data.Ray.primes
#print axioms Pollock.Explicit.Data.Ray.prime_eval
#print axioms Pollock.Explicit.Data.Ray.continuous_defect
#print axioms Pollock.Explicit.Data.Ray.vanishing
#print axioms Pollock.Explicit.Data.Ray.formula
#print axioms Pollock.Explicit.Data.Identity.congr
#print axioms Pollock.Explicit.Data.Identity.scale
#print axioms Pollock.Explicit.Data.Identity.add
#print axioms Pollock.Explicit.cosh_upper
#print axioms Pollock.Explicit.increase
#print axioms Pollock.Explicit.comparison
#print axioms Pollock.Explicit.prime_eq
#print axioms Pollock.Explicit.shifts
#print axioms Pollock.Explicit.time_pos
#print axioms Pollock.Explicit.gamma_sum
#print axioms Pollock.Explicit.Source.ray
#print axioms Pollock.Explicit.comparison_wave
#print axioms Pollock.Explicit.Source.poisson
#print axioms Pollock.Explicit.reindex
#print axioms Pollock.Explicit.weight_eq
#print axioms Pollock.Explicit.powers_iff
#print axioms Pollock.Explicit.Derivative.euler
#print axioms Pollock.Explicit.dirichlet
#print axioms Pollock.Explicit.LogSeries.lower
#print axioms Pollock.Explicit.LogSeries.center
#print axioms Pollock.Explicit.LogSeries.at_start
#print axioms Pollock.Explicit.LogSeries.zero
#print axioms Pollock.Explicit.LogSeries.factor
#print axioms Pollock.Explicit.LogSeries.bound
#print axioms Pollock.Explicit.LogSeries.evaluate
#print axioms Pollock.Explicit.LogSeries.integrable
#print axioms Pollock.Explicit.LogSeries.summable
#print axioms Pollock.Explicit.LogSeries.exists_slope
#print axioms Pollock.Explicit.LogSeries.term_sum
#print axioms Pollock.Explicit.LogSeries.integrable_slope
#print axioms Pollock.Explicit.Derivative.expansions
#print axioms Pollock.Explicit.Character.step
#print axioms Pollock.Explicit.Character.gamma
#print axioms Pollock.Explicit.Character.Zeros.ray
#print axioms Pollock.Explicit.Triangle.tip
#print axioms Pollock.Explicit.Triangle.pair
#print axioms Pollock.Explicit.Triangle.tent
#print axioms Pollock.Explicit.Triangle.fold
#print axioms Pollock.Explicit.Character.base_corr
#print axioms Pollock.Explicit.Character.prime_terms
#print axioms Pollock.Explicit.Character.Zeros.formula
#print axioms Pollock.Explicit.Character.Hadamard.tents
#print axioms Pollock.Explicit.Resolvent.distinct
#print axioms Pollock.Explicit.Resolvent.slope
#print axioms Pollock.Explicit.Resolvent.norm_bound
#print axioms Pollock.Explicit.Resolvent.vertical
#print axioms Pollock.Explicit.Resolvent.vertical_le
#print axioms Pollock.Explicit.Resolvent.negative
#print axioms Pollock.Explicit.Resolvent.real_le
#print axioms Pollock.Explicit.Resolvent.axis
#print axioms Pollock.Explicit.Resolvent.imag
#print axioms Pollock.Explicit.Resolvent.rate
#print axioms Pollock.Explicit.Resolvent.rate_le
#print axioms Pollock.Explicit.Resolvent.major_sum
#print axioms Pollock.Explicit.Resolvent.value
#print axioms Pollock.Explicit.Resolvent.derivative_sum
#print axioms Pollock.Explicit.Resolvent.test_eq
#print axioms Pollock.Explicit.Resolvent.test_zero
#print axioms Pollock.Explicit.Resolvent.identity
#print axioms Pollock.Explicit.Resolvent.primitive
#print axioms Pollock.Explicit.Resolvent.integral
#print axioms Pollock.Explicit.Resolvent.compact
#print axioms Pollock.Explicit.Resolvent.complex_integrand
#print axioms Pollock.Explicit.Resolvent.eval_complex
#print axioms Pollock.Explicit.Resolvent.eval_real
#print axioms Pollock.Explicit.Resolvent.eval_shift
#print axioms Pollock.Explicit.Resolvent.prime
#print axioms Pollock.Explicit.Resolvent.shifts_sum
#print axioms Pollock.Explicit.Resolvent.pair
#print axioms Pollock.Explicit.Resolvent.sum
#print axioms Pollock.Explicit.Source.residues
#print axioms Pollock.Explicit.Source.contour
#print axioms Pollock.Explicit.Source.trace
#print axioms Pollock.Explicit.Character.Zeros.odd
