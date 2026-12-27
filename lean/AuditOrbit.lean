import Pollock.Even.Packet

/-! The integral splitting, right cosets, Hecke action and orbit support. -/

#print Pollock.Orbit.Split.Data
#print Pollock.Orbit.Index.matrix
#print Pollock.Orbit.Translations
#print Pollock.Orbit.Powers.Rules
#print Pollock.Orbit.Powers.LocalEigen
#print Pollock.Orbit.Eigen
#print Pollock.Orbit.Action
#print Pollock.Orbit.Alignment.Turn
#print Pollock.Orbit.Centralizer.Inside
#print Pollock.Orbit.Catalogue
#print Pollock.Orbit.Compact
#print Pollock.Orbit.Compact.same
#print Pollock.Orbit.Aligned
#print Pollock.Orbit.Chart
#print Pollock.Orbit.Placement
#print Pollock.Orbit.Average

#print axioms Pollock.Orbit.Split.exists_at
#print axioms Pollock.Orbit.Split.Data.determinant
#print axioms Pollock.Orbit.Split.Data.prod
#print axioms Pollock.Orbit.Split.Data.entry_left
#print axioms Pollock.Orbit.Split.Data.entry_right
#print axioms Pollock.Orbit.Split.Data.recover
#print axioms Pollock.Orbit.Split.Data.norm
#print axioms Pollock.Orbit.Split.Data.scale_scalar
#print axioms Pollock.Orbit.Split.Data.scale_vector
#print axioms Pollock.Orbit.Split.Data.conjugate

#print axioms Pollock.Orbit.Index.diag_pos
#print axioms Pollock.Orbit.Index.divides
#print axioms Pollock.Orbit.Index.positive
#print axioms Pollock.Orbit.Index.product
#print axioms Pollock.Orbit.Index.other_pos
#print axioms Pollock.Orbit.Index.off_lt
#print axioms Pollock.Orbit.Index.equal
#print axioms Pollock.Orbit.Index.determinant
#print axioms Pollock.Orbit.Index.norm
#print axioms Pollock.Orbit.Index.count
#print axioms Pollock.Orbit.Index.geom_eq
#print axioms Pollock.Orbit.Index.decomposition
#print axioms Pollock.Orbit.Index.card_pos

#print axioms Pollock.Orbit.Hermite.natural
#print axioms Pollock.Orbit.Hermite.triangular
#print axioms Pollock.Orbit.Hermite.reduce_off
#print axioms Pollock.Orbit.Hermite.diagonal
#print axioms Pollock.Orbit.Hermite.normalized
#print axioms Pollock.Orbit.Hermite.exists_rep

#print axioms Pollock.Orbit.Hermite.diag_div
#print axioms Pollock.Orbit.Hermite.offset
#print axioms Pollock.Orbit.Hermite.unique
#print axioms Pollock.Orbit.Hermite.classification
#print axioms Pollock.Orbit.Hermite.cosets

#print axioms Pollock.Orbit.Translations.prime_count
#print axioms Pollock.Orbit.Translations.count
#print axioms Pollock.Orbit.Translations.sum_divisors
#print axioms Pollock.Orbit.Translations.card_pos
#print axioms Pollock.Orbit.Translations.odd_prime
#print axioms Pollock.Orbit.Translations.norm
#print axioms Pollock.Orbit.Translations.divides

#print axioms Pollock.Orbit.scales
#print axioms Pollock.Orbit.scaling_one
#print axioms Pollock.Orbit.interchange
#print axioms Pollock.Orbit.opposite
#print axioms Pollock.Orbit.int_turn
#print axioms Pollock.Orbit.int_norm
#print axioms Pollock.Orbit.reverse_turn
#print axioms Pollock.Orbit.scaled
#print axioms Pollock.Orbit.scaled_inv
#print axioms Pollock.Orbit.homogeneous
#print axioms Pollock.Orbit.preserves
#print axioms Pollock.Orbit.raise_inj
#print axioms Pollock.Orbit.raise_scale
#print axioms Pollock.Orbit.raise_turn
#print axioms Pollock.Orbit.raise_norm
#print axioms Pollock.Orbit.raise_over

#print axioms Pollock.Orbit.marked
#print axioms Pollock.Orbit.unmarked
#print axioms Pollock.Orbit.local_iff
#print axioms Pollock.Orbit.Translations.nonzero
#print axioms Pollock.Orbit.Translations.clear_step

#print axioms Pollock.Orbit.Representative.nz
#print axioms Pollock.Orbit.Representative.clear
#print axioms Pollock.Orbit.recover_place
#print axioms Pollock.Orbit.recover

#print axioms Pollock.Orbit.Alignment.root_one
#print axioms Pollock.Orbit.Alignment.residue
#print axioms Pollock.Orbit.Alignment.lift_first
#print axioms Pollock.Orbit.Alignment.lift_line
#print axioms Pollock.Orbit.Alignment.at_two
#print axioms Pollock.Orbit.Alignment.target

#print axioms Pollock.Orbit.Alignment.opposite_norm
#print axioms Pollock.Orbit.Alignment.bisect
#print axioms Pollock.Orbit.Alignment.choose_sign
#print axioms Pollock.Orbit.Alignment.signed
#print axioms Pollock.Orbit.Alignment.send
#print axioms Pollock.Orbit.Alignment.exists_turn
#print axioms Pollock.Orbit.Alignment.away
#print axioms Pollock.Orbit.Alignment.aligned

#print axioms Pollock.Orbit.Edge.reduce_scale
#print axioms Pollock.Orbit.Edge.reduce_turn
#print axioms Pollock.Orbit.Edge.local_scale
#print axioms Pollock.Orbit.Edge.vertex_turn
#print axioms Pollock.Orbit.Edge.numerator
#print axioms Pollock.Orbit.Edge.dot_empty
#print axioms Pollock.Orbit.Edge.reduce_quotient
#print axioms Pollock.Orbit.Edge.quotient_line
#print axioms Pollock.Orbit.Edge.clear

#print axioms Pollock.Orbit.Alignment.Turn.apply
#print axioms Pollock.Orbit.Alignment.Turn.linear
#print axioms Pollock.Orbit.preserve_two
#print axioms Pollock.Orbit.Catalogue.linear
#print axioms Pollock.Orbit.Catalogue.lattice

#print axioms Pollock.Orbit.Centralizer.parallel
#print axioms Pollock.Orbit.Centralizer.fixed
#print axioms Pollock.Orbit.Centralizer.fixes
#print axioms Pollock.Orbit.Centralizer.valuation_one
#print axioms Pollock.Orbit.Centralizer.vector_norm
#print axioms Pollock.Orbit.Centralizer.odd_edge
#print axioms Pollock.Orbit.Centralizer.line_nonzero
#print axioms Pollock.Orbit.Centralizer.two_mark
#print axioms Pollock.Orbit.Centralizer.four
#print axioms Pollock.Orbit.Centralizer.member
#print axioms Pollock.Orbit.Centralizer.norm_seed
#print axioms Pollock.Orbit.Centralizer.matched

#print axioms Pollock.Orbit.Powers.rectangles
#print axioms Pollock.Orbit.Powers.Rules.repeats
#print axioms Pollock.Orbit.Powers.Rules.right_layer
#print axioms Pollock.Orbit.Powers.Rules.recursion
#print axioms Pollock.Orbit.Powers.Rules.first
#print axioms Pollock.Orbit.Powers.Rules.evaluate

#print axioms Pollock.Orbit.Powers.expand
#print axioms Pollock.Orbit.Powers.extend
#print axioms Pollock.Orbit.Powers.descend
#print axioms Pollock.Orbit.Powers.LocalEigen.toRules
#print axioms Pollock.Orbit.Powers.LocalEigen.all

#print axioms Pollock.Orbit.Tensor.twice
#print axioms Pollock.Orbit.Tensor.multiplicity
#print axioms Pollock.Orbit.Tensor.insert_place
#print axioms Pollock.Orbit.Tensor.outside
#print axioms Pollock.Orbit.Tensor.partial_sum
#print axioms Pollock.Orbit.Tensor.combine

#print axioms Pollock.Orbit.Eigen.evaluate

#print axioms Pollock.Orbit.Average.normalization
#print axioms Pollock.Orbit.Average.eigen
#print axioms Pollock.Orbit.Average.eigen_real
#print axioms Pollock.Orbit.Average.prob_pos
#print axioms Pollock.Orbit.Average.prob_total
#print axioms Pollock.Orbit.Average.moment
#print axioms Pollock.Orbit.Average.vector

#print axioms Pollock.Orbit.initial_norm
#print axioms Pollock.Orbit.Chart.C
#print axioms Pollock.HeckeAction.trivial
#print axioms Pollock.HeckeAction.first
#print axioms Pollock.HeckeAction.step
#print axioms Pollock.HeckeAction.action
#print axioms Pollock.HeckeAction.coefficient
#print axioms Pollock.HeckeAction.local_bound
#print axioms Pollock.HeckeAction.bound
#print axioms Pollock.Orbit.Average.samples
#print axioms Pollock.Packet.samples
#print axioms Pollock.Even.Family.samples
