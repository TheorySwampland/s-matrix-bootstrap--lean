import Froissart.SeedTransferLogPoint
import Froissart.SeedTransferLog
import Froissart.SeedTransferScale
import Froissart.SeedTransferTag
import Froissart.SeedNeighborhood
import Froissart.SeedNeighborhoodKernel
import Froissart.SeedTransferFit
import Froissart.SeedTransfer
import Froissart.SeedSectorScalar
import Froissart.SeedSectorCone
import Froissart.SeedSector
import Froissart.SeedSectorSum
import Froissart.SeedSectorFormula
import Froissart.SeedSectorLevy
import Froissart.SeedSectorPrimitive
import Froissart.SeedSectorWave
import Froissart.SeedDamping
import Froissart.SeedDampingValue
import Froissart.SeedL1Real
import Froissart.SeedL1
import Froissart.SeedDirectBound
import Froissart.SeedHigh
import Froissart.Solution

open Froissart
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

-- SeedTransferLogPoint
#check @SeedTransfer.delta_nonneg
#check @SeedTransfer.delta_comm
#check @SeedTransfer.space_le_delta
#check @SeedTransfer.time_le_delta
#check @SeedTransfer.energy_pos
#check @SeedTransfer.log_energy_nonneg
#check @SeedTransfer.energy_dist
#check @SeedTransfer.energy_le
#check @SeedTransfer.coordinate_s
#check @SeedTransfer.coordinate_t
#check @SeedTransfer.coordinate_u
#check @SeedTransfer.coordinate_onSide
#check @SeedTransfer.coordinate_s_dist
#check @SeedTransfer.coordinate_t_dist
#check @SeedTransfer.point_dist
#check @SeedTransfer.coordinate_dist
#check @SeedTransfer.coordinate_s_norm
#check @SeedTransfer.coordinate_t_norm
#check @SeedTransfer.coordinate_u_norm
#check @SeedTransfer.coordinate_norm_le
#check @SeedTransfer.energy_le_coordinate
#check @SeedTransfer.L_re_ge
#check @SeedTransfer.L_re_le
#check @SeedTransfer.H_re_le
#check @SeedTransfer.H_re_ge
#check @SeedTransfer.H_im_le
#check @SeedTransfer.H_norm_le_sharp
#check @SeedTransfer.H_norm_le
#print axioms SeedTransfer.delta_nonneg
#print axioms SeedTransfer.delta_comm
#print axioms SeedTransfer.space_le_delta
#print axioms SeedTransfer.time_le_delta
#print axioms SeedTransfer.energy_pos
#print axioms SeedTransfer.log_energy_nonneg
#print axioms SeedTransfer.energy_dist
#print axioms SeedTransfer.energy_le
#print axioms SeedTransfer.coordinate_s
#print axioms SeedTransfer.coordinate_t
#print axioms SeedTransfer.coordinate_u
#print axioms SeedTransfer.coordinate_onSide
#print axioms SeedTransfer.coordinate_s_dist
#print axioms SeedTransfer.coordinate_t_dist
#print axioms SeedTransfer.point_dist
#print axioms SeedTransfer.coordinate_dist
#print axioms SeedTransfer.coordinate_s_norm
#print axioms SeedTransfer.coordinate_t_norm
#print axioms SeedTransfer.coordinate_u_norm
#print axioms SeedTransfer.coordinate_norm_le
#print axioms SeedTransfer.energy_le_coordinate
#print axioms SeedTransfer.L_re_ge
#print axioms SeedTransfer.L_re_le
#print axioms SeedTransfer.H_re_le
#print axioms SeedTransfer.H_re_ge
#print axioms SeedTransfer.H_im_le
#print axioms SeedTransfer.H_norm_le_sharp
#print axioms SeedTransfer.H_norm_le

-- SeedTransferLog
#check @SeedTransfer.L_dist_of_scale
#check @SeedTransfer.L_im_eq
#check @SeedTransfer.logArg_sq_floor
#check @SeedTransfer.L_dist_large
#check @SeedTransfer.L_dist
#check @SeedTransfer.H_dist
#check @SeedTransfer.H_holder
#print axioms SeedTransfer.L_dist_of_scale
#print axioms SeedTransfer.L_im_eq
#print axioms SeedTransfer.logArg_sq_floor
#print axioms SeedTransfer.L_dist_large
#print axioms SeedTransfer.L_dist
#print axioms SeedTransfer.H_dist
#print axioms SeedTransfer.H_holder

-- SeedTransferScale
#check @SeedTransfer.weight_pos
#check @SeedTransfer.log_energy
#check @SeedTransfer.weight_ratio
#check @SeedTransfer.ratio_dist
#check @SeedTransfer.norm_normalized
#check @SeedTransfer.normalized_dist
#check @SeedTransfer.restore
#print axioms SeedTransfer.weight_pos
#print axioms SeedTransfer.log_energy
#print axioms SeedTransfer.weight_ratio
#print axioms SeedTransfer.ratio_dist
#print axioms SeedTransfer.norm_normalized
#print axioms SeedTransfer.normalized_dist
#print axioms SeedTransfer.restore

-- SeedTransferTag
#check @SeedTransfer.cost_ge
#check @SeedTransfer.cost_pos
#check @SeedTransfer.cost_norm
#check @SeedTransfer.sqrt_delta
#check @SeedTransfer.coord_delta
#check @SeedTransfer.sheet_delta
#check @SeedTransfer.tag_dist
#print axioms SeedTransfer.cost_ge
#print axioms SeedTransfer.cost_pos
#print axioms SeedTransfer.cost_norm
#print axioms SeedTransfer.sqrt_delta
#print axioms SeedTransfer.coord_delta
#print axioms SeedTransfer.sheet_delta
#print axioms SeedTransfer.tag_dist

-- SeedNeighborhood
#check @SeedNeighborhood.S_lower
#check @SeedNeighborhood.S_le
#check @SeedNeighborhood.one_le_norm_s
#check @SeedNeighborhood.s_ne
#check @SeedNeighborhood.shift_norm
#check @SeedNeighborhood.root_norm
#check @SeedNeighborhood.coord_norm
#check @SeedNeighborhood.coord_le
#check @SeedNeighborhood.damp_le_pow
#check @SeedNeighborhood.K_pos
#check @SeedNeighborhood.damp_le
#check @SeedNeighborhood.beta_le
#check @SeedNeighborhood.nearby_root
#check @SeedNeighborhood.shift_diff
#check @SeedNeighborhood.shift_re
#check @SeedNeighborhood.shift_abs_re
#check @SeedNeighborhood.V_le
#check @SeedNeighborhood.value_le
#check @SeedNeighborhood.expDiv_le
#print axioms SeedNeighborhood.S_lower
#print axioms SeedNeighborhood.S_le
#print axioms SeedNeighborhood.one_le_norm_s
#print axioms SeedNeighborhood.s_ne
#print axioms SeedNeighborhood.shift_norm
#print axioms SeedNeighborhood.root_norm
#print axioms SeedNeighborhood.coord_norm
#print axioms SeedNeighborhood.coord_le
#print axioms SeedNeighborhood.damp_le_pow
#print axioms SeedNeighborhood.K_pos
#print axioms SeedNeighborhood.damp_le
#print axioms SeedNeighborhood.beta_le
#print axioms SeedNeighborhood.nearby_root
#print axioms SeedNeighborhood.shift_diff
#print axioms SeedNeighborhood.shift_re
#print axioms SeedNeighborhood.shift_abs_re
#print axioms SeedNeighborhood.V_le
#print axioms SeedNeighborhood.value_le
#print axioms SeedNeighborhood.expDiv_le

-- SeedNeighborhoodKernel
#check @SeedNeighborhood.primitive_le
#check @SeedNeighborhood.integral_le
#check @SeedNeighborhood.kernel_norm
#check @SeedNeighborhood.absorb_half
#check @SeedNeighborhood.exp_budget
#check @SeedNeighborhood.boundCost_pos
#check @SeedNeighborhood.C_pos
#check @SeedNeighborhood.coordinates
#check @SeedNeighborhood.ball_regular
#check @SeedNeighborhood.kernel_bound
#check @SeedNeighborhood.kernel_le
#check @SeedNeighborhood.kernel_dist_le
#print axioms SeedNeighborhood.primitive_le
#print axioms SeedNeighborhood.integral_le
#print axioms SeedNeighborhood.kernel_norm
#print axioms SeedNeighborhood.absorb_half
#print axioms SeedNeighborhood.exp_budget
#print axioms SeedNeighborhood.boundCost_pos
#print axioms SeedNeighborhood.C_pos
#print axioms SeedNeighborhood.coordinates
#print axioms SeedNeighborhood.ball_regular
#print axioms SeedNeighborhood.kernel_bound
#print axioms SeedNeighborhood.kernel_le
#print axioms SeedNeighborhood.kernel_dist_le

-- SeedTransferFit
#check @SeedTransfer.row_size
#check @SeedTransfer.row_bound
#check @SeedTransfer.row_far
#check @SeedTransfer.row_near
#check @SeedTransfer.row_dist
#check @SeedTransfer.row_fits
#print axioms SeedTransfer.row_size
#print axioms SeedTransfer.row_bound
#print axioms SeedTransfer.row_far
#print axioms SeedTransfer.row_near
#print axioms SeedTransfer.row_dist
#print axioms SeedTransfer.row_fits

-- SeedTransfer
#check @SeedTransfer.bank_fits
#check @SeedTransfer.jump_fits
#check @SeedTransfer.identifies
#check @SeedWitness.profile
#print axioms SeedTransfer.bank_fits
#print axioms SeedTransfer.jump_fits
#print axioms SeedTransfer.identifies
#print axioms SeedWitness.profile

-- SeedSectorScalar
#print SeedSector.Small
#check @SeedSector.Small.of_parameters
#check @SeedSector.Small.one
#check @SeedSector.Small.product
#check @SeedSector.test_mul_real
#check @SeedSector.test_real_mul
#check @SeedSector.test_sub
#check @SeedSector.test_hasSum
#check @SeedSector.test_abs
#check @SeedSector.anchor_re
#check @SeedSector.anchor_im
#check @SeedSector.anchor_norm
#check @SeedSector.allowed
#check @SeedSector.allowed_shift
#check @SeedSector.Allowed.norm
#check @SeedSector.Allowed.test_ge
#check @SeedSector.Small.step_norm
#check @SeedSector.Small.phase_error
#check @SeedSector.Small.phase_norm
#check @SeedSector.Small.lead
#check @SeedSector.Small.coeff_norm
#check @SeedSector.Small.coeff_test
#check @SeedSector.Small.coeff_zero
#check @SeedSector.share_sum
#check @SeedSector.succ_le_pow_two
#check @SeedSector.Small.coeff_share
#print axioms SeedSector.Small.of_parameters
#print axioms SeedSector.Small.one
#print axioms SeedSector.Small.product
#print axioms SeedSector.test_mul_real
#print axioms SeedSector.test_real_mul
#print axioms SeedSector.test_sub
#print axioms SeedSector.test_hasSum
#print axioms SeedSector.test_abs
#print axioms SeedSector.anchor_re
#print axioms SeedSector.anchor_im
#print axioms SeedSector.anchor_norm
#print axioms SeedSector.allowed
#print axioms SeedSector.allowed_shift
#print axioms SeedSector.Allowed.norm
#print axioms SeedSector.Allowed.test_ge
#print axioms SeedSector.Small.step_norm
#print axioms SeedSector.Small.phase_error
#print axioms SeedSector.Small.phase_norm
#print axioms SeedSector.Small.lead
#print axioms SeedSector.Small.coeff_norm
#print axioms SeedSector.Small.coeff_test
#print axioms SeedSector.Small.coeff_zero
#print axioms SeedSector.share_sum
#print axioms SeedSector.succ_le_pow_two
#print axioms SeedSector.Small.coeff_share

-- SeedSectorCone
#print SeedSector.Modes
#print SeedSector.Sector
#check @SeedSector.Modes.nonneg
#check @SeedSector.Modes.pair
#check @SeedSector.Modes.series
#check @SeedSector.Sector.mono
#check @SeedSector.Sector.congr
#check @SeedSector.Sector.of_test
#check @SeedSector.Sector.add
#check @SeedSector.Sector.mul
#check @SeedSector.Sector.bound
#check @SeedSector.Sector.summable
#check @SeedSector.Sector.of_hasSum
#check @SeedSector.Sector.tsum
#print axioms SeedSector.Modes.nonneg
#print axioms SeedSector.Modes.pair
#print axioms SeedSector.Modes.series
#print axioms SeedSector.Sector.mono
#print axioms SeedSector.Sector.congr
#print axioms SeedSector.Sector.of_test
#print axioms SeedSector.Sector.add
#print axioms SeedSector.Sector.mul
#print axioms SeedSector.Sector.bound
#print axioms SeedSector.Sector.summable
#print axioms SeedSector.Sector.of_hasSum
#print axioms SeedSector.Sector.tsum

-- SeedSector
#check @SeedSector.row_factor
#check @SeedSector.degree_le
#check @SeedSector.Modes.shifted_summable
#check @SeedSector.Modes.shifted_test
#check @SeedSector.Modes.shifted_sector
#check @SeedSector.Modes.row_zero
#check @SeedSector.Modes.row_sector
#print axioms SeedSector.row_factor
#print axioms SeedSector.degree_le
#print axioms SeedSector.Modes.shifted_summable
#print axioms SeedSector.Modes.shifted_test
#print axioms SeedSector.Modes.shifted_sector
#print axioms SeedSector.Modes.row_zero
#print axioms SeedSector.Modes.row_sector

-- SeedSectorSum
#check @SeedSector.Modes.combination_sector
#check @SeedSector.Small.power_positive
#check @SeedSector.Modes.term_sector
#check @SeedSector.major_sum
#check @SeedSector.Modes.term_summable
#check @SeedSector.Modes.outer_sector
#check @SeedSector.Small.prefactor_positive
#check @SeedSector.Modes.direct_sector
#print SeedSector.Absorptive
#check @SeedSector.Sector.rotate
#check @SeedSector.Modes.absorptive
#print axioms SeedSector.Modes.combination_sector
#print axioms SeedSector.Small.power_positive
#print axioms SeedSector.Modes.term_sector
#print axioms SeedSector.major_sum
#print axioms SeedSector.Modes.term_summable
#print axioms SeedSector.Modes.outer_sector
#print axioms SeedSector.Small.prefactor_positive
#print axioms SeedSector.Modes.direct_sector
#print axioms SeedSector.Sector.rotate
#print axioms SeedSector.Modes.absorptive

-- SeedSectorFormula
#check @SeedSector.H_eq
#check @SeedSector.power_series
#check @SeedSector.power_cast
#check @SeedSector.row_quotient
#check @SeedSector.term_quotient
#check @SeedSector.merge_exp
#check @SeedSector.direct_quotient
#check @SeedSector.delta_add
#check @SeedSector.delta_series
#check @SeedSector.row_diagonal
#check @SeedSector.term_diagonal
#check @SeedSector.direct_diagonal
#check @SeedSector.Modes.formula_sector
#print axioms SeedSector.H_eq
#print axioms SeedSector.power_series
#print axioms SeedSector.power_cast
#print axioms SeedSector.row_quotient
#print axioms SeedSector.term_quotient
#print axioms SeedSector.merge_exp
#print axioms SeedSector.direct_quotient
#print axioms SeedSector.delta_add
#print axioms SeedSector.delta_series
#print axioms SeedSector.row_diagonal
#print axioms SeedSector.term_diagonal
#print axioms SeedSector.direct_diagonal
#print axioms SeedSector.Modes.formula_sector

-- SeedSectorLevy
#check @SeedSector.mode_pos_index
#check @SeedSector.mass_unit
#check @SeedSector.mode_positive
#check @SeedSector.mode_dominated
#check @SeedSector.mode_data
#check @SeedSector.mode_quotient
#check @SeedSector.W_base
#check @SeedSector.mode_diagonal
#check @SeedSector.small_parameter
#check @SeedSector.levy_sector
#print axioms SeedSector.mode_pos_index
#print axioms SeedSector.mass_unit
#print axioms SeedSector.mode_positive
#print axioms SeedSector.mode_dominated
#print axioms SeedSector.mode_data
#print axioms SeedSector.mode_quotient
#print axioms SeedSector.W_base
#print axioms SeedSector.mode_diagonal
#print axioms SeedSector.small_parameter
#print axioms SeedSector.levy_sector

-- SeedSectorPrimitive
#check @SeedSector.physical_nonpos
#check @SeedSector.point_sq
#check @SeedSector.exp_H
#check @SeedSector.primitive_ordinary
#check @SeedSector.primitive_forward
#check @SeedSector.sample_eq
#check @SeedSector.Absorptive.congr
#check @SeedSector.sample_absorptive
#check @SeedSector.averaged_eq
#check @SeedSector.averaged_piece
#check @SeedSector.damping_continuous
#check @SeedSector.parameters_regular
#check @SeedSector.parameters_continuous
#check @SeedSector.sample_continuous
#check @SeedSector.averaged_continuous
#print axioms SeedSector.physical_nonpos
#print axioms SeedSector.point_sq
#print axioms SeedSector.exp_H
#print axioms SeedSector.primitive_ordinary
#print axioms SeedSector.primitive_forward
#print axioms SeedSector.sample_eq
#print axioms SeedSector.Absorptive.congr
#print axioms SeedSector.sample_absorptive
#print axioms SeedSector.averaged_eq
#print axioms SeedSector.averaged_piece
#print axioms SeedSector.damping_continuous
#print axioms SeedSector.parameters_regular
#print axioms SeedSector.parameters_continuous
#print axioms SeedSector.sample_continuous
#print axioms SeedSector.averaged_continuous

-- SeedSectorWave
#check @SeedSector.WaveSector.scale
#check @SeedSector.WaveSector.integral
#check @SeedSector.project_components
#check @SeedSector.Absorptive.project_sector
#check @SeedSector.weighted_integrable
#check @SeedSector.projected_integral
#check @SeedSector.averaged_sector
#check @SeedSector.project_symmetric
#check @SeedSector.wave_sector
#print axioms SeedSector.WaveSector.scale
#print axioms SeedSector.WaveSector.integral
#print axioms SeedSector.project_components
#print axioms SeedSector.Absorptive.project_sector
#print axioms SeedSector.weighted_integrable
#print axioms SeedSector.projected_integral
#print axioms SeedSector.averaged_sector
#print axioms SeedSector.project_symmetric
#print axioms SeedSector.wave_sector

-- SeedDamping
#check @SeedDamping.root_re
#check @SeedDamping.height_mono
#check @SeedDamping.height_zero
#check @SeedDamping.height_gt
#check @SeedDamping.W_zero
#check @SeedDamping.norm_W
#check @SeedDamping.norm_W_le
#check @SeedDamping.gap_pos
#check @SeedDamping.gap_zero
#check @SeedDamping.re_le_gap
#check @SeedDamping.re_le
#check @SeedDamping.norm_le
#check @SeedDamping.gap_le
#check @SeedDamping.lower_near_zero
#check @SeedDamping.norm_iw
#check @SeedDamping.iw_neg
#check @SeedDamping.exists_lower
#check @SeedDamping.exists_product_lower
#check @SeedDamping.product_re_le_gap
#check @SeedDamping.product_re_le
#check @SeedDamping.scaled_re_le
#check @SeedDamping.physical_re_le
#print axioms SeedDamping.root_re
#print axioms SeedDamping.height_mono
#print axioms SeedDamping.height_zero
#print axioms SeedDamping.height_gt
#print axioms SeedDamping.W_zero
#print axioms SeedDamping.norm_W
#print axioms SeedDamping.norm_W_le
#print axioms SeedDamping.gap_pos
#print axioms SeedDamping.gap_zero
#print axioms SeedDamping.re_le_gap
#print axioms SeedDamping.re_le
#print axioms SeedDamping.norm_le
#print axioms SeedDamping.gap_le
#print axioms SeedDamping.lower_near_zero
#print axioms SeedDamping.norm_iw
#print axioms SeedDamping.iw_neg
#print axioms SeedDamping.exists_lower
#print axioms SeedDamping.exists_product_lower
#print axioms SeedDamping.product_re_le_gap
#print axioms SeedDamping.product_re_le
#print axioms SeedDamping.scaled_re_le
#print axioms SeedDamping.physical_re_le

-- SeedDampingValue
#check @SeedDamping.value_eq_trajectory
#check @SeedDamping.iw_im
#check @SeedDamping.norm_eq_im
#check @SeedDamping.value_eq_iw
#check @SeedDamping.value_re_le
#check @SeedDamping.exists_value_lower
#check @SeedDamping.exists_value_product_lower
#check @SeedDamping.value_product_re_le
#check @SeedDamping.param_re_le
#check @SeedDamping.param_exp_le
#check @SeedDamping.iw_sqrt_sq
#check @SeedDamping.exists_physical_lower
#print axioms SeedDamping.value_eq_trajectory
#print axioms SeedDamping.iw_im
#print axioms SeedDamping.norm_eq_im
#print axioms SeedDamping.value_eq_iw
#print axioms SeedDamping.value_re_le
#print axioms SeedDamping.exists_value_lower
#print axioms SeedDamping.exists_value_product_lower
#print axioms SeedDamping.value_product_re_le
#print axioms SeedDamping.param_re_le
#print axioms SeedDamping.param_exp_le
#print axioms SeedDamping.iw_sqrt_sq
#print axioms SeedDamping.exists_physical_lower

-- SeedL1Real
#check @SeedL1.integral_three
#print axioms SeedL1.integral_three

-- SeedL1
#print SeedL1.Bounds
#check @SeedL1.Bounds.of_physical
#check @SeedL1.Bounds.of_envelope
#check @SeedL1.Bounds.integral_le
#check @SeedL1.wave_transfer
#check @SeedL1.norm_wave_le_integral
#check @SeedL1.Bounds.wave_le
#check @SeedL1.symmetric_row
#check @SeedL1.wave_pair
#check @SeedL1.Bounds.wave_pair_le
#check @SeedL1.Bounds.wave_pair_sector
#print axioms SeedL1.Bounds.of_physical
#print axioms SeedL1.Bounds.of_envelope
#print axioms SeedL1.Bounds.integral_le
#print axioms SeedL1.wave_transfer
#print axioms SeedL1.norm_wave_le_integral
#print axioms SeedL1.Bounds.wave_le
#print axioms SeedL1.symmetric_row
#print axioms SeedL1.wave_pair
#print axioms SeedL1.Bounds.wave_pair_le
#print axioms SeedL1.Bounds.wave_pair_sector

-- SeedDirectBound
#check @SeedDirect.direct_small
#print SeedDirect.InverseEstimate
#check @SeedDirect.exists_inverse
#check @SeedDirect.InverseEstimate.middle
#check @SeedDirect.InverseEstimate.tail_power
#check @SeedDirect.InverseEstimate.large
#check @SeedDirect.totalCost_nonneg
#check @SeedDirect.InverseEstimate.bounds
#check @SeedDirect.exists_bounds
#print axioms SeedDirect.direct_small
#print axioms SeedDirect.exists_inverse
#print axioms SeedDirect.InverseEstimate.middle
#print axioms SeedDirect.InverseEstimate.tail_power
#print axioms SeedDirect.InverseEstimate.large
#print axioms SeedDirect.totalCost_nonneg
#print axioms SeedDirect.InverseEstimate.bounds
#print axioms SeedDirect.exists_bounds

-- SeedHigh
#check @SeedWitness.excess_continuous
#check @SeedWitness.crossed_transfer
#check @SeedWitness.transfer_eq
#check @SeedWitness.transfer_mem
#check @SeedWitness.excess_positive
#check @SeedWitness.direct_eq
#check @SeedWitness.pair_eq
#check @SeedWitness.direct_sector
#check @SeedWitness.high
#print axioms SeedWitness.excess_continuous
#print axioms SeedWitness.crossed_transfer
#print axioms SeedWitness.transfer_eq
#print axioms SeedWitness.transfer_mem
#print axioms SeedWitness.excess_positive
#print axioms SeedWitness.direct_eq
#print axioms SeedWitness.pair_eq
#print axioms SeedWitness.direct_sector
#print axioms SeedWitness.high

-- Solution
#check @ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.exists_froissart_amplitude
#print axioms ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.exists_froissart_amplitude
