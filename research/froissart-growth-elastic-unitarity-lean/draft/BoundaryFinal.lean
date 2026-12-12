import Froissart.BoundaryEnergy
import Froissart.BoundarySeed

open Froissart.Reconstruction Froissart.Background

#check @Density.bank_zero
#check @Density.norm_twiceBank_le
#check @TailEstimate.density
#check @Rows.reconstruct
#check @Family.oriented_integral
#check @Family.reconstruction
#check @Family.feedback
#check @Family.high_absorption
#check @Family.compact_absorption
#check @Family.compact_feedback
#check @Family.light_double_jump
#check @transferJump_cauchy
#check @Family.double_jump
#check @Family.ofSeparate
#check @product_block
#check @positive_below
#check @absorption
#check @product_jump
#check @smallRoot_block

#print axioms Density.bank_zero
#print axioms Density.agree
#print axioms Density.agree_of_offSpectrum
#print axioms Density.integral_of_offSpectrum
#print axioms Density.twice_eq_integral
#print axioms Density.norm_twiceBank_le
#print axioms Density.twiceBank_dist
#print axioms twiceBank_sub
#print axioms Rows.holder
#print axioms Rows.differentiableOn_oriented
#print axioms Rows.star_oriented
#print axioms Rows.pair
#print axioms Rows.reconstruct
#print axioms reconstructed_crossing
#print axioms TailEstimate.raised
#print axioms TailEstimate.density
#print axioms Density.eq_energy_integral
#print axioms Density.integrable_energy
#print axioms Family.oriented_integral
#print axioms Family.reconstruction
#print axioms conjugate_bank
#print axioms physical_tJump
#print axioms Density.jump
#print axioms Family.feedback
#print axioms Family.high_absorption
#print axioms Family.transfer_density
#print axioms Family.compact_absorption
#print axioms Family.compact_feedback
#print axioms Family.gap_feedback
#print axioms Family.light_double_jump
#print axioms transferJump_cauchy
#print axioms Family.double_jump
#print axioms TailEstimate.of_log_power
#print axioms TailEstimate.difference
#print axioms Family.ofSeparate
#print axioms Complex.sq_sqrt
#print axioms Complex.sqrt_re_nonneg
#print axioms Complex.sqrt_im_nonneg
#print axioms root_holder
#print axioms chart_holder
#print axioms block
#print axioms product_block
#print axioms positive_below
#print axioms positive_threshold
#print axioms absorption
#print axioms product_jump
#print axioms product_gap

#print axioms smallRoot_norm
#print axioms smallRoot_holder
#print axioms smallRoot_block
