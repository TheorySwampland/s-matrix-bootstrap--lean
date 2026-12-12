import Froissart.Profile
import Froissart.ScalarCompletion
import Froissart.ScalarCoupled
import Froissart.ScalarSubtraction
import Froissart.KernelTail

open Froissart
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

-- Profile
#check @Profile.state_complete
#check @Profile.input_complete
#check @Profile.dist_pair
#check @Profile.point
#check @Profile.evaluation
#check @Profile.space
#check @Profile.time
#print Profile.Bounds
#check @Profile.Bounds.joint
#check @Profile.Bounds.unpack
#check @Profile.Bounds.norm
#check @Profile.bounds
#check @Profile.read_ext
#check @Profile.rectangular
#check @Profile.rowDifference_bound
#check @Profile.variableTime_val
#check @Profile.energy_variableTime
#check @Profile.energy_ge
#check @Profile.zero_mem_cone
#check @Profile.isClosed_cone
#check @Profile.vanishing
#check @Profile.ofTransfer_eq
#check @Profile.variableTime_dist
#check @Profile.ofTransfer_space
#check @Profile.ofTransfer_time
#check @Profile.ofTransfer_dormant
#check @Profile.ofTransfer_at_edge
#check @Profile.ofTransfer_nonneg
#print axioms Profile.state_complete
#print axioms Profile.input_complete
#print axioms Profile.dist_pair
#print axioms Profile.point
#print axioms Profile.evaluation
#print axioms Profile.space
#print axioms Profile.time
#print axioms Profile.Bounds.joint
#print axioms Profile.Bounds.unpack
#print axioms Profile.Bounds.norm
#print axioms Profile.bounds
#print axioms Profile.read_ext
#print axioms Profile.rectangular
#print axioms Profile.rowDifference_bound
#print axioms Profile.variableTime_val
#print axioms Profile.energy_variableTime
#print axioms Profile.energy_ge
#print axioms Profile.zero_mem_cone
#print axioms Profile.isClosed_cone
#print axioms Profile.vanishing
#print axioms Profile.ofTransfer_eq
#print axioms Profile.variableTime_dist
#print axioms Profile.ofTransfer_space
#print axioms Profile.ofTransfer_time
#print axioms Profile.ofTransfer_dormant
#print axioms Profile.ofTransfer_at_edge
#print axioms Profile.ofTransfer_nonneg

-- ScalarCompletion
#check @Scalar.Window.amplitude_spec
#check @Scalar.Window.sample_im
#check @Scalar.Window.upperTrace_im
#check @Scalar.Window.im_formula
#check @Scalar.Window.im_higher
#check @Scalar.Window.im_sWave
#check @Scalar.Window.re_sWave
#check @Scalar.Window.high_no_absorption
#check @Scalar.Window.high_crossSection
#print Scalar.Window.Background
#check @Scalar.Window.corrected_defect
#check @Scalar.Window.complete
#check @Scalar.Window.mass_nonneg
#check @Scalar.Window.dispersive_left
#check @Scalar.Window.dispersive_right
#check @Scalar.Window.wave_tail
#check @Scalar.exists_real_profile
#print axioms Scalar.Window.amplitude_spec
#print axioms Scalar.Window.sample_im
#print axioms Scalar.Window.upperTrace_im
#print axioms Scalar.Window.im_formula
#print axioms Scalar.Window.im_higher
#print axioms Scalar.Window.im_sWave
#print axioms Scalar.Window.re_sWave
#print axioms Scalar.Window.high_no_absorption
#print axioms Scalar.Window.high_crossSection
#print axioms Scalar.Window.corrected_defect
#print axioms Scalar.Window.complete
#print axioms Scalar.Window.mass_nonneg
#print axioms Scalar.Window.dispersive_left
#print axioms Scalar.Window.dispersive_right
#print axioms Scalar.Window.wave_tail
#print axioms Scalar.exists_real_profile

-- ScalarCoupled
#check @Scalar.Coupled.cutoff_pos
#check @Scalar.Coupled.diagonal_bound
#check @Scalar.Coupled.diagonal_sub_le
#check @Scalar.Coupled.exists_unique_coupled
#print axioms Scalar.Coupled.cutoff_pos
#print axioms Scalar.Coupled.diagonal_bound
#print axioms Scalar.Coupled.diagonal_sub_le
#print axioms Scalar.Coupled.exists_unique_coupled

-- ScalarSubtraction
#check @Scalar.Subtraction.kernel_subtracted
#check @Scalar.Subtraction.kernel_neg
#check @Scalar.Subtraction.intervalIntegrable_moment
#check @Scalar.Subtraction.kernel_integral
#check @Scalar.Subtraction.paired_integral
#check @Scalar.Subtraction.J₂_log
#check @Scalar.Subtraction.moment_bounds
#check @Scalar.Subtraction.J₂_bounds
#check @Scalar.Subtraction.J₂_zero
#check @Scalar.Subtraction.J₂_tendsto
#check @Scalar.Subtraction.moment_diff
#check @Scalar.Subtraction.normalized_identity
#check @Scalar.Subtraction.moment_continuous
#print Scalar.Subtraction.RowBound
#check @Scalar.Subtraction.RowBound.row_integrable
#check @Scalar.Subtraction.RowBound.integrated
#check @Scalar.Subtraction.RowBound.seminorm_nonneg
#check @Scalar.Subtraction.RowBound.profile_value
#check @Scalar.Subtraction.RowBound.profile_norm
#check @Scalar.Subtraction.RowBound.profile_zero
#check @Scalar.Subtraction.RowBound.profile_formula
#check @Scalar.Subtraction.RowBound.profile_sub
#check @Scalar.Subtraction.kernel_bound
#check @Scalar.Subtraction.average
#check @Scalar.Subtraction.im_of_row
#check @Scalar.Subtraction.RowBound.im_profile
#print axioms Scalar.Subtraction.kernel_subtracted
#print axioms Scalar.Subtraction.kernel_neg
#print axioms Scalar.Subtraction.intervalIntegrable_moment
#print axioms Scalar.Subtraction.kernel_integral
#print axioms Scalar.Subtraction.paired_integral
#print axioms Scalar.Subtraction.J₂_log
#print axioms Scalar.Subtraction.moment_bounds
#print axioms Scalar.Subtraction.J₂_bounds
#print axioms Scalar.Subtraction.J₂_zero
#print axioms Scalar.Subtraction.J₂_tendsto
#print axioms Scalar.Subtraction.moment_diff
#print axioms Scalar.Subtraction.normalized_identity
#print axioms Scalar.Subtraction.moment_continuous
#print axioms Scalar.Subtraction.RowBound.row_integrable
#print axioms Scalar.Subtraction.RowBound.integrated
#print axioms Scalar.Subtraction.RowBound.seminorm_nonneg
#print axioms Scalar.Subtraction.RowBound.profile_value
#print axioms Scalar.Subtraction.RowBound.profile_norm
#print axioms Scalar.Subtraction.RowBound.profile_zero
#print axioms Scalar.Subtraction.RowBound.profile_formula
#print axioms Scalar.Subtraction.RowBound.profile_sub
#print axioms Scalar.Subtraction.kernel_bound
#print axioms Scalar.Subtraction.average
#print axioms Scalar.Subtraction.im_of_row
#print axioms Scalar.Subtraction.RowBound.im_profile

-- KernelTail
#check @Kernel.k_nonneg
#check @Kernel.k_zero
#check @Kernel.k_antitone
#check @Kernel.mass_continuous
#check @Kernel.mass_tendsto
#check @Kernel.mass_deriv
#check @Kernel.mass_le
#check @Kernel.integral_positive
#check @Kernel.integral_k
#check @Kernel.integrable_k
#check @Kernel.shift_identity
#check @Kernel.shift_integral
#check @Kernel.shift_bound
#check @Kernel.envelope_integrable
#check @Kernel.envelope_bound
#check @Kernel.cost_exp
#check @Kernel.cost_decay
#check @Kernel.cost_shift
#print axioms Kernel.k_nonneg
#print axioms Kernel.k_zero
#print axioms Kernel.k_antitone
#print axioms Kernel.mass_continuous
#print axioms Kernel.mass_tendsto
#print axioms Kernel.mass_deriv
#print axioms Kernel.mass_le
#print axioms Kernel.integral_positive
#print axioms Kernel.integral_k
#print axioms Kernel.integrable_k
#print axioms Kernel.shift_identity
#print axioms Kernel.shift_integral
#print axioms Kernel.shift_bound
#print axioms Kernel.envelope_integrable
#print axioms Kernel.envelope_bound
#print axioms Kernel.cost_exp
#print axioms Kernel.cost_decay
#print axioms Kernel.cost_shift
