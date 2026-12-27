import Pollock.Stabilizer.Transport

/-! Principality, transitivity, stabilizer normalization and mass. -/
open Pollock
#print Hurwitz.Chart
#print Hurwitz.At
#print Hurwitz.Model
#print Hurwitz.Diagram
#print Stabilizer.Transport

#print axioms Pollock.Hurwitz.no_square
#print axioms Pollock.Hurwitz.ratio
#print axioms Pollock.Hurwitz.unique_min
#print axioms Pollock.Hurwitz.unit_at
#print axioms Pollock.Hurwitz.Model.transitive
#print axioms Pollock.Hurwitz.Model.at_home
#print axioms Pollock.Hurwitz.Model.norms
#print axioms Pollock.Hurwitz.Model.faithful
#print axioms Pollock.Hurwitz.Model.all_rotations
#print axioms Pollock.Hurwitz.smaller
#print axioms Pollock.Hurwitz.odd_content
#print axioms Pollock.Hurwitz.dyadic
#print axioms Pollock.Hurwitz.even_of_twice
#print axioms Pollock.Hurwitz.two_content
#print axioms Pollock.Hurwitz.small
#print axioms Pollock.Hurwitz.normalized
#print axioms Pollock.Hurwitz.close_quarter
#print axioms Pollock.Hurwitz.half_coord
#print axioms Pollock.Hurwitz.approximate
#print axioms Pollock.Hurwitz.divide
#print axioms Pollock.Hurwitz.principal
#print axioms Pollock.Hurwitz.Chart.assemble
#print axioms Pollock.Hurwitz.Chart.test
#print axioms Pollock.Hurwitz.Chart.split_spec
#print axioms Pollock.Hurwitz.Chart.matrix_spec
#print axioms Pollock.Hurwitz.Chart.det
#print axioms Pollock.Hurwitz.Chart.residue
#print axioms Pollock.Hurwitz.Diagram.based
#print axioms Pollock.Hurwitz.Diagram.push_obj
#print axioms Pollock.Hurwitz.block_prod
#print axioms Pollock.Hurwitz.block_sub
#print axioms Pollock.Hurwitz.image_scalar
#print axioms Pollock.Hurwitz.image_det
#print axioms Pollock.Hurwitz.image_prod
#print axioms Pollock.Hurwitz.image_sub
#print axioms Pollock.Hurwitz.onto
#print axioms Pollock.Hurwitz.Vertex.closed
#print axioms Pollock.Hurwitz.Vertex.central
#print axioms Pollock.Hurwitz.Vertex.divisible
#print axioms Pollock.Hurwitz.Vertex.generator
#print axioms Pollock.Hurwitz.divide_matrix
#print axioms Pollock.Hurwitz.adjusted
#print axioms Pollock.Hurwitz.Chart.bad
#print axioms Pollock.Hurwitz.Chart.good
#print axioms Pollock.Hurwitz.Chart.all_places
#print axioms Pollock.Hurwitz.Chart.class_one
#print axioms Pollock.Hurwitz.eval_grid
#print axioms Pollock.Hurwitz.eval_scalar
#print axioms Pollock.Hurwitz.eval_sub
#print axioms Pollock.Hurwitz.eval_prod
#print axioms Pollock.Hurwitz.eval_norm
#print axioms Pollock.Hurwitz.rat_injective
#print axioms Pollock.Hurwitz.rat_sub
#print axioms Pollock.Hurwitz.rat_prod
#print axioms Pollock.Hurwitz.rat_scalar
#print axioms Pollock.Hurwitz.rat_grid
#print axioms Pollock.Hurwitz.weight_nonneg
#print axioms Pollock.Hurwitz.cast_size
#print axioms Pollock.Hurwitz.eval_size
#print axioms Pollock.Hurwitz.rat_size
#print axioms Pollock.Hurwitz.size_prod
#print axioms Pollock.Hurwitz.size_scalar
#print axioms Pollock.Hurwitz.size_zero
#print axioms Pollock.Hurwitz.change_ring
#print axioms Pollock.Hurwitz.image_injective
#print axioms Pollock.Hurwitz.Chart.covers
#print axioms Pollock.Hurwitz.proj_eq
#print axioms Pollock.Hurwitz.proj_opposite
#print axioms Pollock.Hurwitz.clear
#print axioms Pollock.Hurwitz.integral
#print axioms Pollock.Hurwitz.minimal
#print axioms Pollock.Hurwitz.twice
#print axioms Pollock.Hurwitz.sign
#print axioms Pollock.Hurwitz.size_opposite
#print axioms Pollock.Hurwitz.Vertex.lift_card
#print axioms Pollock.Hurwitz.Vertex.signed_card
#print axioms Pollock.Hurwitz.Vertex.nz
#print axioms Pollock.Hurwitz.Vertex.flip_twice
#print axioms Pollock.Hurwitz.Vertex.flip_sign
#print axioms Pollock.Hurwitz.Vertex.rotations
#print axioms Pollock.Hurwitz.digits
#print axioms Pollock.Hurwitz.value_inj
#print axioms Pollock.Hurwitz.unique
#print axioms Pollock.Hurwitz.bound_digit
#print axioms Pollock.Hurwitz.complete
#print axioms Pollock.Hurwitz.small_card
#print axioms Pollock.Hurwitz.two_shells
#print axioms Pollock.Stabilizer.Transport.identify
#print axioms Pollock.Stabilizer.Transport.weight
#print axioms Pollock.Stabilizer.Transport.positive
#print axioms Pollock.Stabilizer.Transport.total
#print axioms Pollock.Stabilizer.Transport.atom
#print axioms Pollock.Stabilizer.Transport.trace_eq
