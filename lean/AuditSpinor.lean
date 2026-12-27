import Pollock.Spin.Genus

/-! Reflection words, quaternion lifts and the proper spinor genus. -/
open Pollock
#print Spin.Word
#print Spin.SpinNorm
#print Spin.DiagWord
#print Spin.DiagNorm
#print Spin.Genus
#print Spin.SpinorGenus

#print axioms Pollock.Spin.separation
#print axioms Pollock.Spin.send
#print axioms Pollock.Spin.flip
#print axioms Pollock.Spin.align
#print axioms Pollock.Spin.unit
#print axioms Pollock.Spin.diff
#print axioms Pollock.Spin.Proper.preserves
#print axioms Pollock.Spin.Proper.basis
#print axioms Pollock.Spin.first_two
#print axioms Pollock.Spin.undo
#print axioms Pollock.Spin.decomposition
#print axioms Pollock.Spin.DiagNorm.change
#print axioms Pollock.Spin.DiagNorm.mul
#print axioms Pollock.Spin.Word.diagonal
#print axioms Pollock.Spin.DiagWord.norm
#print axioms Pollock.Spin.diagonal_iff
#print axioms Pollock.Spin.scaled
#print axioms Pollock.Spin.polar
#print axioms Pollock.Spin.scale_embed
#print axioms Pollock.Spin.sub_embed
#print axioms Pollock.Spin.recover
#print axioms Pollock.Spin.inject
#print axioms Pollock.Spin.rebuild
#print axioms Pollock.Spin.conjugates
#print axioms Pollock.Spin.SpinorGenus.genus
#print axioms Pollock.Spin.transport
#print axioms Pollock.Spin.at_place
#print axioms Pollock.Spin.Genus.spinor
#print axioms Pollock.Spin.genus_iff_spinor
#print axioms Pollock.Spin.neg_mem
#print axioms Pollock.Spin.raise_incl
#print axioms Pollock.Spin.lat_good
#print axioms Pollock.Spin.local_norm
#print axioms Pollock.Spin.arr_scale
#print axioms Pollock.Spin.local_preserves
#print axioms Pollock.Spin.local_stable
#print axioms Pollock.Spin.gets_unit
#print axioms Pollock.Spin.SpinNorm.map
#print axioms Pollock.Spin.moved_one
#print axioms Pollock.Spin.moved_mul
#print axioms Pollock.Spin.Proper.right
#print axioms Pollock.Spin.Proper.transpose
#print axioms Pollock.Spin.Proper.stable
#print axioms Pollock.Spin.Proper.stable_inverse
#print axioms Pollock.Spin.orient
#print axioms Pollock.Spin.arr_point
#print axioms Pollock.Spin.point_arr
#print axioms Pollock.Spin.length
#print axioms Pollock.Spin.pack_norm
#print axioms Pollock.Spin.pure_norm
#print axioms Pollock.Spin.on_pure
#print axioms Pollock.Spin.with_axis
#print axioms Pollock.Spin.adjugate_action
#print axioms Pollock.Spin.num_scalar
#print axioms Pollock.Spin.pure_inj
#print axioms Pollock.Spin.num_mul
#print axioms Pollock.Spin.determinant
#print axioms Pollock.Spin.Word.norm
#print axioms Pollock.Spin.SpinNorm.lift
#print axioms Pollock.Spin.SpinNorm.proper
#print axioms Pollock.Spin.SpinNorm.mul
#print axioms Pollock.Spin.SpinNorm.change
#print axioms Pollock.Spin.norm_one
#print axioms Pollock.Spin.SpinNorm.independent
#print axioms Pollock.Spin.quaternion
#print axioms Pollock.Spin.lift_iff
#print axioms Pollock.Spin.Proper.exists_norm
#print axioms Pollock.Spin.SpinNorm.inverse
#print axioms Pollock.Spin.formula
#print axioms Pollock.Spin.fix
#print axioms Pollock.Spin.rev
#print axioms Pollock.Spin.cancel
#print axioms Pollock.Spin.det_reflect
#print axioms Pollock.Spin.paired
#print axioms Pollock.Spin.Proper.mul
#print axioms Pollock.Spin.Word.lift
#print axioms Pollock.Spin.unit_int
#print axioms Pollock.Spin.whole_rat
#print axioms Pollock.Spin.lat_iff
#print axioms Pollock.Spin.operates
#print axioms Pollock.Spin.positive
#print axioms Pollock.Spin.ordinary
#print axioms Pollock.Spin.rot_mul
#print axioms Pollock.Spin.rot_star
#print axioms Pollock.Spin.rot_smul
#print axioms Pollock.Spin.rot_scalar
#print axioms Pollock.Spin.rot_one
#print axioms Pollock.Spin.proper
#print axioms Pollock.Spin.scalar
#print axioms Pollock.Spin.same_rotation
#print axioms Pollock.spinor_factorization
