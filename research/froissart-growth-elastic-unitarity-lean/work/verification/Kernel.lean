import Froissart.RateGlobalLight
import Froissart.RateGlobalMoment
import Froissart.RateGlobalModes
import Froissart.RateGlobal
import Froissart.RateSlice
import Froissart.RateExtend
import Froissart.Rebuild
import Froissart.State
import Froissart.KernelThreshold
import Froissart.KernelOutput
import Froissart.KernelTransport
import Froissart.KernelParameter
import Froissart.KernelPhysical
import Froissart.KernelPacket
import Froissart.KernelResult
import Froissart.KernelLinear
import Froissart.KernelRealization

open Froissart
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

-- RateGlobalLight
#print Rate.Spatial
#check @Rate.one_le_D_light
#check @Rate.power_slope
#check @Rate.damping_derivative_cost
#check @Rate.Deweighted.weighted_size
#check @Rate.Spatial.weighted_holder
#check @Rate.Spatial.light_clamp
#check @Rate.Spatial.light_holder
#check @Rate.Spatial.light_regular
#check @Rate.Spatial.regularRows
#check @Rate.Spatial.change_size
#check @Rate.two_ratio_power
#check @Rate.interpolate_eighth
#check @Rate.Spatial.change_regular
#print axioms Rate.one_le_D_light
#print axioms Rate.power_slope
#print axioms Rate.damping_derivative_cost
#print axioms Rate.Deweighted.weighted_size
#print axioms Rate.Spatial.weighted_holder
#print axioms Rate.Spatial.light_clamp
#print axioms Rate.Spatial.light_holder
#print axioms Rate.Spatial.light_regular
#print axioms Rate.Spatial.regularRows
#print axioms Rate.Spatial.change_size
#print axioms Rate.two_ratio_power
#print axioms Rate.interpolate_eighth
#print axioms Rate.Spatial.change_regular

-- RateGlobalMoment
#check @Rate.bankCost_nonneg
#check @Rate.bank_fixed_bound
#check @Rate.Spatial.bank_size
#check @Rate.Spatial.bank_relative
#check @Rate.inBudget_neighbor
#check @Rate.inBudget_self
#check @Rate.degree_count
#check @Rate.momentScale_pos
#check @Rate.momentCost_nonneg
#check @Rate.coefficient_le
#check @Rate.matched_moment_power
#check @Rate.moment_point
#check @Rate.moment_bound
#check @Rate.Deweighted.moment_size
#check @Rate.Deweighted.moment_relative
#print axioms Rate.bankCost_nonneg
#print axioms Rate.bank_fixed_bound
#print axioms Rate.Spatial.bank_size
#print axioms Rate.Spatial.bank_relative
#print axioms Rate.inBudget_neighbor
#print axioms Rate.inBudget_self
#print axioms Rate.degree_count
#print axioms Rate.momentScale_pos
#print axioms Rate.momentCost_nonneg
#print axioms Rate.coefficient_le
#print axioms Rate.matched_moment_power
#print axioms Rate.moment_point
#print axioms Rate.moment_bound
#print axioms Rate.Deweighted.moment_size
#print axioms Rate.Deweighted.moment_relative

-- RateGlobalModes
#check @Rate.range_bound
#check @Rate.power_difference
#check @Rate.mode_term_bound
#check @Rate.modeMix_compare
#check @Rate.modeMix_affine
#check @Rate.modeMix_step
#check @Rate.modeMix_weight
#check @Rate.InBudget.count
#check @Rate.InBudget.cost
#check @Rate.InBudget.cost_sq
#check @Rate.Deweighted.modeMix_size
#check @Rate.Deweighted.modeMix_shift
#check @Rate.Deweighted.modeMix_relative
#check @Rate.Deweighted.modeMix_transfer
#print axioms Rate.range_bound
#print axioms Rate.power_difference
#print axioms Rate.mode_term_bound
#print axioms Rate.modeMix_compare
#print axioms Rate.modeMix_affine
#print axioms Rate.modeMix_step
#print axioms Rate.modeMix_weight
#print axioms Rate.InBudget.count
#print axioms Rate.InBudget.cost
#print axioms Rate.InBudget.cost_sq
#print axioms Rate.Deweighted.modeMix_size
#print axioms Rate.Deweighted.modeMix_shift
#print axioms Rate.Deweighted.modeMix_relative
#print axioms Rate.Deweighted.modeMix_transfer

-- RateGlobal
#check @Rate.chartCost_nonneg
#check @Rate.holderCost_nonneg
#check @Rate.chartCost_mul
#check @Rate.conformal_holder
#check @Rate.normalized_dist
#check @Rate.Spatial.global_size
#check @Rate.Spatial.global_relative
#check @Rate.Spatial.global_holder
#check @Rate.Spatial.global_tail
#check @Rate.Spatial.family
#check @Rate.Spatial.rows
#check @Rate.Spatial.analytic
#check @Rate.Spatial.crossing
#check @Rate.Spatial.high_row
#check @Rate.Spatial.high_projection
#check @Rate.Spatial.light_double_jump
#print axioms Rate.chartCost_nonneg
#print axioms Rate.holderCost_nonneg
#print axioms Rate.chartCost_mul
#print axioms Rate.conformal_holder
#print axioms Rate.normalized_dist
#print axioms Rate.Spatial.global_size
#print axioms Rate.Spatial.global_relative
#print axioms Rate.Spatial.global_holder
#print axioms Rate.Spatial.global_tail
#print axioms Rate.Spatial.family
#print axioms Rate.Spatial.rows
#print axioms Rate.Spatial.analytic
#print axioms Rate.Spatial.crossing
#print axioms Rate.Spatial.high_row
#print axioms Rate.Spatial.high_projection
#print axioms Rate.Spatial.light_double_jump

-- RateSlice
#print Rate.Slice
#check @Rate.Slice.continuous
#check @Rate.Slice.clamp
#check @Rate.Slice.regular
#check @Rate.Slice.mono
#check @Rate.Slice.add
#check @Rate.Slice.scale
#check @Rate.gate_mem
#check @Rate.gate_left
#check @Rate.gate_right
#check @Rate.gate_holder
#check @Rate.switch_mem
#check @Rate.switch_gap
#check @Rate.switch_low
#check @Rate.switch_high
#check @Rate.taper_mem
#check @Rate.taper_one
#check @Rate.taper_zero
#check @Rate.bump_mem
#check @Rate.bump_left
#check @Rate.bump_right
#check @Rate.bump_plateau
#check @Rate.cusp_mem
#check @Rate.cusp_zero
#check @Rate.cusp_holder
#print Rate.MaskBound
#check @Rate.MaskBound.energy
#check @Rate.exists_maskBound
#print axioms Rate.Slice.continuous
#print axioms Rate.Slice.clamp
#print axioms Rate.Slice.regular
#print axioms Rate.Slice.mono
#print axioms Rate.Slice.add
#print axioms Rate.Slice.scale
#print axioms Rate.gate_mem
#print axioms Rate.gate_left
#print axioms Rate.gate_right
#print axioms Rate.gate_holder
#print axioms Rate.switch_mem
#print axioms Rate.switch_gap
#print axioms Rate.switch_low
#print axioms Rate.switch_high
#print axioms Rate.taper_mem
#print axioms Rate.taper_one
#print axioms Rate.taper_zero
#print axioms Rate.bump_mem
#print axioms Rate.bump_left
#print axioms Rate.bump_right
#print axioms Rate.bump_plateau
#print axioms Rate.cusp_mem
#print axioms Rate.cusp_zero
#print axioms Rate.cusp_holder
#print axioms Rate.MaskBound.energy
#print axioms Rate.exists_maskBound

-- RateExtend
#print Rate.Auxiliary
#check @Rate.corePoint_mem
#check @Rate.corePoint_band
#check @Rate.corePoint_eq
#check @Rate.corePoint_right
#check @Rate.Auxiliary.dormant
#check @Rate.Auxiliary.switch_exact
#check @Rate.Auxiliary.affine
#check @Rate.Auxiliary.difference
#check @Rate.Auxiliary.agree
#check @Rate.Auxiliary.majorant
#check @Rate.Auxiliary.base_positive
#check @Rate.Auxiliary.extended_positive
#check @Rate.Auxiliary.weighted_agree
#check @Rate.Auxiliary.weighted_majorant
#check @Rate.Auxiliary.weighted_positive
#check @Rate.delay_extended
#check @Rate.delay_target
#check @Rate.MaskBound.baseCost_nonneg
#check @Rate.MaskBound.extensionCost_ge
#check @Rate.Auxiliary.base_size
#check @Rate.Auxiliary.base_slice
#check @Rate.Auxiliary.extended_slice
#check @Rate.CoreQuarter.relative
#check @Rate.Auxiliary.extended_modulus
#check @Rate.Auxiliary.extended_relative
#check @Rate.Auxiliary.extended_quarter
#check @Rate.Auxiliary.spatial
#print axioms Rate.corePoint_mem
#print axioms Rate.corePoint_band
#print axioms Rate.corePoint_eq
#print axioms Rate.corePoint_right
#print axioms Rate.Auxiliary.dormant
#print axioms Rate.Auxiliary.switch_exact
#print axioms Rate.Auxiliary.affine
#print axioms Rate.Auxiliary.difference
#print axioms Rate.Auxiliary.agree
#print axioms Rate.Auxiliary.majorant
#print axioms Rate.Auxiliary.base_positive
#print axioms Rate.Auxiliary.extended_positive
#print axioms Rate.Auxiliary.weighted_agree
#print axioms Rate.Auxiliary.weighted_majorant
#print axioms Rate.Auxiliary.weighted_positive
#print axioms Rate.delay_extended
#print axioms Rate.delay_target
#print axioms Rate.MaskBound.baseCost_nonneg
#print axioms Rate.MaskBound.extensionCost_ge
#print axioms Rate.Auxiliary.base_size
#print axioms Rate.Auxiliary.base_slice
#print axioms Rate.Auxiliary.extended_slice
#print axioms Rate.CoreQuarter.relative
#print axioms Rate.Auxiliary.extended_modulus
#print axioms Rate.Auxiliary.extended_relative
#print axioms Rate.Auxiliary.extended_quarter
#print axioms Rate.Auxiliary.spatial

-- Rebuild
#check @signed_double
#check @stJump_add
#check @transferJump_scale_add
#print Model.Input
#check @Model.Input.amplitude
#check @Model.Input.identify
#check @Model.Input.row
#print Model.Fixed
#check @Model.Input.coupled
#print axioms signed_double
#print axioms stJump_add
#print axioms transferJump_scale_add
#print axioms Model.Input.amplitude
#print axioms Model.Input.identify
#print axioms Model.Input.row
#print axioms Model.Input.coupled

-- State
#check @Profile.coreQuarter
#check @Profile.auxiliary
#check @Profile.corePositive
#check @Profile.spatial
#check @Profile.stronger
#check @Profile.reconstruct
#check @Profile.weight_pos
#print Profile.Realizes
#check @Profile.variableTime_energy
#check @Profile.Realizes.support
#check @Profile.Realizes.maps
#check @Profile.quadratic_congr
#check @Profile.Realizes.fixed
#print axioms Profile.coreQuarter
#print axioms Profile.auxiliary
#print axioms Profile.corePositive
#print axioms Profile.spatial
#print axioms Profile.stronger
#print axioms Profile.reconstruct
#print axioms Profile.weight_pos
#print axioms Profile.variableTime_energy
#print axioms Profile.Realizes.support
#print axioms Profile.Realizes.maps
#print axioms Profile.quadratic_congr
#print axioms Profile.Realizes.fixed

-- KernelThreshold
#check @Kernel.allowance_pos
#check @Kernel.damp_pos
#check @Kernel.damp_cubic
#check @Kernel.cost_translate
#check @Kernel.damp_cost_mul
#check @Kernel.damp_cost
#check @Kernel.damp_delay
#check @Kernel.damp_power_ordered
#check @Kernel.damp_power
#check @Kernel.damp_change
#check @Kernel.damp_sqrt
#print axioms Kernel.allowance_pos
#print axioms Kernel.damp_pos
#print axioms Kernel.damp_cubic
#print axioms Kernel.cost_translate
#print axioms Kernel.damp_cost_mul
#print axioms Kernel.damp_cost
#print axioms Kernel.damp_delay
#print axioms Kernel.damp_power_ordered
#print axioms Kernel.damp_power
#print axioms Kernel.damp_change
#print axioms Kernel.damp_sqrt

-- KernelOutput
#check @Kernel.cost_mono
#check @Kernel.ShapeBound.ordered
#check @Kernel.ShapeBound.both
#print Kernel.Site
#check @Kernel.Site.q_pos
#check @Kernel.Site.q_le
#check @Kernel.Site.pref_pos
#check @Kernel.Site.slide
#check @Kernel.Site.pref_le
#check @Kernel.Site.val_le
#check @Kernel.Site.basic
#check @Kernel.Site.result_le
#print Kernel.Site.Near
#check @Kernel.Site.Near.symm
#check @Kernel.Site.Near.dz
#check @Kernel.Site.Near.cost
#check @Kernel.Site.Near.translate
#check @Kernel.Site.Near.pref_min
#print axioms Kernel.cost_mono
#print axioms Kernel.ShapeBound.ordered
#print axioms Kernel.ShapeBound.both
#print axioms Kernel.Site.q_pos
#print axioms Kernel.Site.q_le
#print axioms Kernel.Site.pref_pos
#print axioms Kernel.Site.slide
#print axioms Kernel.Site.pref_le
#print axioms Kernel.Site.val_le
#print axioms Kernel.Site.basic
#print axioms Kernel.Site.result_le
#print axioms Kernel.Site.Near.symm
#print axioms Kernel.Site.Near.dz
#print axioms Kernel.Site.Near.cost
#print axioms Kernel.Site.Near.translate
#print axioms Kernel.Site.Near.pref_min

-- KernelTransport
#check @Kernel.transportCost_pos
#check @Kernel.Site.Near.vary
#check @Kernel.Site.Near.pref_change
#check @Kernel.Site.coeff_bound
#check @Kernel.Site.Near.result_of_le
#check @Kernel.Site.Near.bound
#check @Kernel.Site.result_decay
#print axioms Kernel.transportCost_pos
#print axioms Kernel.Site.Near.vary
#print axioms Kernel.Site.Near.pref_change
#print axioms Kernel.Site.coeff_bound
#print axioms Kernel.Site.Near.result_of_le
#print axioms Kernel.Site.Near.bound
#print axioms Kernel.Site.result_decay

-- KernelParameter
#print Kernel.ParameterBound
#check @Kernel.parameter_power
#check @Kernel.exists_parameterBound
#print axioms Kernel.parameter_power
#print axioms Kernel.exists_parameterBound

-- KernelPhysical
#check @Kernel.transfer_strictMonoOn
#check @Kernel.angle_transfer
#check @Kernel.radial_transfer
#check @Kernel.edge_transfer
#check @Kernel.edge_lt_iff
#check @Kernel.coord_transfer
#check @Kernel.rapidity_density
#check @Kernel.physical_density
#check @Kernel.transfer_image
#check @Kernel.hasDerivAt_transfer
#check @Kernel.jac_pos
#check @Kernel.transfer_integral
#check @Kernel.transfer_integrable_iff
#check @Kernel.physical_integrable_iff
#check @Kernel.projection_scale
#check @Kernel.physical
#print axioms Kernel.transfer_strictMonoOn
#print axioms Kernel.angle_transfer
#print axioms Kernel.radial_transfer
#print axioms Kernel.edge_transfer
#print axioms Kernel.edge_lt_iff
#print axioms Kernel.coord_transfer
#print axioms Kernel.rapidity_density
#print axioms Kernel.physical_density
#print axioms Kernel.transfer_image
#print axioms Kernel.hasDerivAt_transfer
#print axioms Kernel.jac_pos
#print axioms Kernel.transfer_integral
#print axioms Kernel.transfer_integrable_iff
#print axioms Kernel.physical_integrable_iff
#print axioms Kernel.projection_scale
#print axioms Kernel.physical

-- KernelPacket
#check @Kernel.PacketCoordinate.position_mem
#check @Kernel.PacketCoordinate.position_dist
#check @Kernel.PacketCoordinate.continuous_position
#check @Kernel.PacketCoordinate.translate_eq
#check @Kernel.PacketCoordinate.translate_nonneg
#check @Kernel.PacketCoordinate.translate_smooth
#check @Kernel.PacketCoordinate.power_smooth
#check @Kernel.PacketCoordinate.multiplier_smooth
#print Kernel.PacketCoordinate.Control
#check @Kernel.PacketCoordinate.exists_control
#check @Kernel.continuous_pullTime
#check @Kernel.continuous_pull
#check @Kernel.pull_of_nonneg
#check @Kernel.pull_add
#check @Kernel.pull_smul
#check @Kernel.pullTime_transfer
#check @Kernel.pull_transfer
#check @Kernel.PacketCoordinate.Control.pullCost_ge
#check @Kernel.PacketCoordinate.Control.pullCost_pos
#check @Kernel.PacketCoordinate.Control.time_dist
#check @Kernel.PacketCoordinate.Control.read_change
#check @Kernel.PacketCoordinate.Control.pull_size
#check @Kernel.PacketCoordinate.Control.pull_change
#check @Kernel.packet_apply
#check @Kernel.packet_diagonal
#check @Kernel.packet_measurable
#check @Kernel.packet_add_left
#check @Kernel.packet_add_right
#check @Kernel.packet_smul_left
#check @Kernel.packet_smul_right
#check @Kernel.packet_transfer
#print Kernel.PacketBound
#check @Kernel.exists_packetBound
#print axioms Kernel.PacketCoordinate.position_mem
#print axioms Kernel.PacketCoordinate.position_dist
#print axioms Kernel.PacketCoordinate.continuous_position
#print axioms Kernel.PacketCoordinate.translate_eq
#print axioms Kernel.PacketCoordinate.translate_nonneg
#print axioms Kernel.PacketCoordinate.translate_smooth
#print axioms Kernel.PacketCoordinate.power_smooth
#print axioms Kernel.PacketCoordinate.multiplier_smooth
#print axioms Kernel.PacketCoordinate.exists_control
#print axioms Kernel.continuous_pullTime
#print axioms Kernel.continuous_pull
#print axioms Kernel.pull_of_nonneg
#print axioms Kernel.pull_add
#print axioms Kernel.pull_smul
#print axioms Kernel.pullTime_transfer
#print axioms Kernel.pull_transfer
#print axioms Kernel.PacketCoordinate.Control.pullCost_ge
#print axioms Kernel.PacketCoordinate.Control.pullCost_pos
#print axioms Kernel.PacketCoordinate.Control.time_dist
#print axioms Kernel.PacketCoordinate.Control.read_change
#print axioms Kernel.PacketCoordinate.Control.pull_size
#print axioms Kernel.PacketCoordinate.Control.pull_change
#print axioms Kernel.packet_apply
#print axioms Kernel.packet_diagonal
#print axioms Kernel.packet_measurable
#print axioms Kernel.packet_add_left
#print axioms Kernel.packet_add_right
#print axioms Kernel.packet_smul_left
#print axioms Kernel.packet_smul_right
#print axioms Kernel.packet_transfer
#print axioms Kernel.exists_packetBound

-- KernelResult
#print Kernel.Estimate
#check @Kernel.estimate_exists
#check @Kernel.ratio_four
#check @Kernel.response_four
#check @Kernel.Estimate.pos
#check @Kernel.Estimate.base_pos
#check @Kernel.Estimate.base_le
#check @Kernel.Estimate.total_pos
#check @Kernel.Estimate.site_q
#check @Kernel.Estimate.result
#check @Kernel.Estimate.decay
#check @Kernel.Estimate.base
#check @Kernel.Estimate.compare_four
#check @Kernel.Estimate.near
#check @Kernel.Estimate.far
#check @Kernel.Estimate.bounds
#print axioms Kernel.estimate_exists
#print axioms Kernel.ratio_four
#print axioms Kernel.response_four
#print axioms Kernel.Estimate.pos
#print axioms Kernel.Estimate.base_pos
#print axioms Kernel.Estimate.base_le
#print axioms Kernel.Estimate.total_pos
#print axioms Kernel.Estimate.site_q
#print axioms Kernel.Estimate.result
#print axioms Kernel.Estimate.decay
#print axioms Kernel.Estimate.base
#print axioms Kernel.Estimate.compare_four
#print axioms Kernel.Estimate.near
#print axioms Kernel.Estimate.far
#print axioms Kernel.Estimate.bounds

-- KernelLinear
#check @Kernel.fold_add
#check @Kernel.fold_smul
#check @Kernel.Estimate.integrable
#check @Kernel.Estimate.app_read
#check @Kernel.Estimate.app_norm
#check @Kernel.Estimate.app_add_left
#check @Kernel.Estimate.app_add_right
#check @Kernel.Estimate.app_smul_left
#check @Kernel.Estimate.app_smul_right
#check @Kernel.Estimate.operator_read
#check @Kernel.Estimate.operator_norm
#print axioms Kernel.fold_add
#print axioms Kernel.fold_smul
#print axioms Kernel.Estimate.integrable
#print axioms Kernel.Estimate.app_read
#print axioms Kernel.Estimate.app_norm
#print axioms Kernel.Estimate.app_add_left
#print axioms Kernel.Estimate.app_add_right
#print axioms Kernel.Estimate.app_smul_left
#print axioms Kernel.Estimate.app_smul_right
#print axioms Kernel.Estimate.operator_read
#print axioms Kernel.Estimate.operator_norm

-- KernelRealization
#check @Kernel.phase_scale
#check @Kernel.weight_cost
#check @Kernel.coefficient
#check @Kernel.integral_density
#check @Kernel.physical_integrable
#check @Kernel.weighted_response
#check @Kernel.Estimate.realizes
#check @Kernel.exists_realization
#check @Kernel.diagonal_unique
#print axioms Kernel.phase_scale
#print axioms Kernel.weight_cost
#print axioms Kernel.coefficient
#print axioms Kernel.integral_density
#print axioms Kernel.physical_integrable
#print axioms Kernel.weighted_response
#print axioms Kernel.Estimate.realizes
#print axioms Kernel.exists_realization
#print axioms Kernel.diagonal_unique
