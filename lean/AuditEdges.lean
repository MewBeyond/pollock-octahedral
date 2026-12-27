import Pollock.Even.Volume

/-! Local endpoint equivalences and the signed stabilizer trace. -/
open Pollock
#print Edges.Scene
#print Edges.lattices
#print Edges.Columns.pair
#print Edges.Columns.related
#print Even.Based.Labeling
#print Even.Volume

#print axioms Pollock.Edges.Columns.det
#print axioms Pollock.Edges.Columns.reduction
#print axioms Pollock.Edges.Columns.zero
#print axioms Pollock.Edges.Columns.divisible
#print axioms Pollock.Edges.Columns.ker
#print axioms Pollock.Edges.Columns.into
#print axioms Pollock.Edges.Columns.keep
#print axioms Pollock.Edges.Columns.columns
#print axioms Pollock.Edges.Columns.invariant
#print axioms Pollock.Edges.Columns.killed
#print axioms Pollock.Edges.dilate_inj
#print axioms Pollock.Edges.dilate_norm
#print axioms Pollock.Edges.sphere_mem
#print axioms Pollock.Edges.Slice.nonzero
#print axioms Pollock.Edges.Slice.ok
#print axioms Pollock.Edges.Slice.halve
#print axioms Pollock.Edges.Slice.build_vec
#print axioms Pollock.Edges.oSlice
#print axioms Pollock.Edges.tSlice
#print axioms Pollock.Edges.fSlice
#print axioms Pollock.Edges.sSlice
#print axioms Pollock.Edges.aSlice
#print axioms Pollock.Edges.norm
#print axioms Pollock.Edges.two_trace
#print axioms Pollock.Edges.oppose
#print axioms Pollock.Edges.unique_coordinates
#print axioms Pollock.Edges.matched
#print axioms Pollock.Edges.back
#print axioms Pollock.Edges.sq_nonnegative
#print axioms Pollock.Edges.bound
#print axioms Pollock.Edges.trace_image
#print axioms Pollock.Edges.scalar_image
#print axioms Pollock.Edges.Columns.regular
#print axioms Pollock.Edges.Columns.at_base
#print axioms Pollock.Edges.Columns.at_source
#print axioms Pollock.Edges.Columns.factor
#print axioms Pollock.Edges.Columns.return_base
#print axioms Pollock.Edges.Columns.mod_mat
#print axioms Pollock.Edges.Columns.nonzero
#print axioms Pollock.Edges.Columns.iff_fixes
#print axioms Pollock.Edges.root_iff
#print axioms Pollock.Edges.nilpotent
#print axioms Pollock.Edges.zero_map
#print axioms Pollock.Edges.singular
#print axioms Pollock.Edges.eval_eigen
#print axioms Pollock.Edges.unique_root
#print axioms Pollock.Edges.unique_line
#print axioms Pollock.Edges.eigen_zero
#print axioms Pollock.Edges.scalar
#print axioms Pollock.Edges.unit
#print axioms Pollock.Edges.simple
#print axioms Pollock.Edges.tr_dvd
#print axioms Pollock.Edges.trigger
#print axioms Pollock.Edges.reduce_edge
#print axioms Pollock.Edges.lattices_iff
#print axioms Pollock.Edges.different
#print axioms Pollock.Edges.choose_sign
#print axioms Pollock.Edges.Scene.local_action
#print axioms Pollock.Edges.Scene.injective
#print axioms Pollock.Edges.Scene.surjective
#print axioms Pollock.Edges.Scene.labeling
#print axioms Pollock.Edges.admits
#print axioms Pollock.Edges.join_inj
#print axioms Pollock.Edges.join_surj
#print axioms Pollock.Edges.point_zero
#print axioms Pollock.Edges.has_primitive
#print axioms Pollock.Edges.size_common
#print axioms Pollock.Edges.primitive_of_squarefree
#print axioms Pollock.Edges.prime_test
#print axioms Pollock.Edges.squarefree_ratio
#print axioms Pollock.Edges.same
#print axioms Pollock.Edges.squarefree_level
#print axioms Pollock.Edges.sf
#print axioms Pollock.Edges.vector_zero
#print axioms Pollock.Edges.zero_of_trivial
#print axioms Pollock.Edges.identity
#print axioms Pollock.Edges.trace_cases
#print axioms Pollock.Edges.disc
#print axioms Pollock.Edges.nonscalar
#print axioms Pollock.Edges.odd_spec
#print axioms Pollock.Edges.odd_ne
#print axioms Pollock.Edges.flag_eq
#print axioms Pollock.Edges.distinct
#print axioms Pollock.Edges.div_three
#print axioms Pollock.Edges.allowed
#print axioms Pollock.Edges.axis
#print axioms Pollock.Edges.cover_tags
#print axioms Pollock.Edges.prime_cases
#print axioms Pollock.Edges.active
#print axioms Pollock.Edges.restrict_odd
#print axioms Pollock.Edges.restrict
#print axioms Pollock.Edges.criteria
#print axioms Pollock.Even.Volume.trace
