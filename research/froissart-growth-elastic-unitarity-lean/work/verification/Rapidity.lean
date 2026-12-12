import Froissart.KernelBound
import Froissart.KernelShape
import Froissart.KernelVariation
import Froissart.KernelIntegral
import Froissart.KernelCoordinate
import Froissart.RateAnalytic
import Froissart.RateInterpolation
import Froissart.RateWeight
import Froissart.RateCauchy
import Froissart.RateReconstruction

open Froissart
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

-- KernelBound
#check @Kernel.ray_pair
#check @Kernel.w_pos
#check @Kernel.w_nonneg
#check @Kernel.w_measurable
#check @Kernel.w_integral
#check @Kernel.w_integrable
#check @Kernel.slice_nonneg
#check @Kernel.slice_integrable
#check @Kernel.slice_integral
#check @Kernel.cost_one
#check @Kernel.cost_pos
#check @Kernel.cost_split
#check @Kernel.major_integrable
#check @Kernel.major_integral
#check @Kernel.majorizes
#check @Kernel.bound
#check @Kernel.k_measurable
#check @Kernel.envelope_measurable
#print axioms Kernel.ray_pair
#print axioms Kernel.w_pos
#print axioms Kernel.w_nonneg
#print axioms Kernel.w_measurable
#print axioms Kernel.w_integral
#print axioms Kernel.w_integrable
#print axioms Kernel.slice_nonneg
#print axioms Kernel.slice_integrable
#print axioms Kernel.slice_integral
#print axioms Kernel.cost_one
#print axioms Kernel.cost_pos
#print axioms Kernel.cost_split
#print axioms Kernel.major_integrable
#print axioms Kernel.major_integral
#print axioms Kernel.majorizes
#print axioms Kernel.bound
#print axioms Kernel.k_measurable
#print axioms Kernel.envelope_measurable

-- KernelShape
#check @Kernel.clip_mem
#check @Kernel.clip_eq
#check @Kernel.clip_diff
#check @Kernel.denominator_pos
#check @Kernel.regular_smooth
#check @Kernel.coord_mem
#check @Kernel.coord_diff
#check @Kernel.args_mem
#check @Kernel.args_diff
#print Kernel.ShapeBound
#check @Kernel.exists_shapeBound
#print axioms Kernel.clip_mem
#print axioms Kernel.clip_eq
#print axioms Kernel.clip_diff
#print axioms Kernel.denominator_pos
#print axioms Kernel.regular_smooth
#print axioms Kernel.coord_mem
#print axioms Kernel.coord_diff
#print axioms Kernel.args_mem
#print axioms Kernel.args_diff
#print axioms Kernel.exists_shapeBound

-- KernelVariation
#check @Kernel.decay_nonneg
#check @Kernel.cost_exp_mul
#check @Kernel.cost_decay_mul
#check @Kernel.cost_change
#check @Kernel.ShapeBound.factor_norm
#check @Kernel.change_nonneg
#check @Kernel.envelope_nonneg
#check @Kernel.modulus_nonneg
#check @Kernel.modulus_measurable
#check @Kernel.modulus_integrable
#check @Kernel.modulus_bound
#check @Kernel.ShapeBound.factor_diff
#print axioms Kernel.decay_nonneg
#print axioms Kernel.cost_exp_mul
#print axioms Kernel.cost_decay_mul
#print axioms Kernel.cost_change
#print axioms Kernel.ShapeBound.factor_norm
#print axioms Kernel.change_nonneg
#print axioms Kernel.envelope_nonneg
#print axioms Kernel.modulus_nonneg
#print axioms Kernel.modulus_measurable
#print axioms Kernel.modulus_integrable
#print axioms Kernel.modulus_bound
#print axioms Kernel.ShapeBound.factor_diff

-- KernelIntegral
#print Kernel.Bounded
#check @Kernel.Bounded.integrand_measurable
#check @Kernel.ShapeBound.single
#check @Kernel.fold_zero
#check @Kernel.ShapeBound.diff_bound
#print axioms Kernel.Bounded.integrand_measurable
#print axioms Kernel.ShapeBound.single
#print axioms Kernel.fold_zero
#print axioms Kernel.ShapeBound.diff_bound

-- KernelCoordinate
#check @Kernel.ratio_lt
#check @Kernel.ratio_pos
#check @Kernel.ratio_mem
#check @Kernel.ratio_mul
#check @Kernel.ratio_one
#check @Kernel.delay_pos
#check @Kernel.exp_neg_delay
#check @Kernel.transfer_exp
#check @Kernel.transfer_zero
#check @Kernel.exp_shift
#check @Kernel.shift_nonneg
#check @Kernel.exp_offset
#check @Kernel.offset_aux
#check @Kernel.offset_nonneg
#check @Kernel.transfer_offset
#print axioms Kernel.ratio_lt
#print axioms Kernel.ratio_pos
#print axioms Kernel.ratio_mem
#print axioms Kernel.ratio_mul
#print axioms Kernel.ratio_one
#print axioms Kernel.delay_pos
#print axioms Kernel.exp_neg_delay
#print axioms Kernel.transfer_exp
#print axioms Kernel.transfer_zero
#print axioms Kernel.exp_shift
#print axioms Kernel.shift_nonneg
#print axioms Kernel.exp_offset
#print axioms Kernel.offset_aux
#print axioms Kernel.offset_nonneg
#print axioms Kernel.transfer_offset

-- RateAnalytic
#print Rate.SmallRoot
#check @Rate.conformal_block
#check @Rate.conformal_root
#check @Rate.SmallRoot.unique
#check @Rate.conformal_real
#check @Rate.SmallRoot.norm_basic
#check @Rate.SmallRoot.spatial_bound
#check @Rate.SmallRoot.cap_bound
#check @Rate.complexTail_real
#check @Rate.geometricGap_pos
#check @Rate.geometricCost_pos
#check @Rate.r_light_bounds
#check @Rate.complexTail_norm
#check @Rate.matched_power
#check @Rate.matched_complexTail
#check @Rate.complexRow_real
#check @Rate.complexRow_physical
#check @Rate.continuousOn_complexTail
#check @Rate.complexRow_integrable
#check @Rate.complexRow_bound
#print axioms Rate.conformal_block
#print axioms Rate.conformal_root
#print axioms Rate.SmallRoot.unique
#print axioms Rate.conformal_real
#print axioms Rate.SmallRoot.norm_basic
#print axioms Rate.SmallRoot.spatial_bound
#print axioms Rate.SmallRoot.cap_bound
#print axioms Rate.complexTail_real
#print axioms Rate.geometricGap_pos
#print axioms Rate.geometricCost_pos
#print axioms Rate.r_light_bounds
#print axioms Rate.complexTail_norm
#print axioms Rate.matched_power
#print axioms Rate.matched_complexTail
#print axioms Rate.complexRow_real
#print axioms Rate.complexRow_physical
#print axioms Rate.continuousOn_complexTail
#print axioms Rate.complexRow_integrable
#print axioms Rate.complexRow_bound

-- RateInterpolation
#print Rate.LightFamily
#check @Rate.rowCost_pos
#check @Rate.transferCost_nonneg
#check @Rate.fraction_mem
#check @Rate.degree_fraction
#check @Rate.degree_cap
#check @Rate.degree_mono
#check @Rate.degree_compact
#check @Rate.log_ratio_mem
#check @Rate.degree_step
#check @Rate.profile_physical
#check @Rate.profile_low
#check @Rate.complexRow_sub
#check @Rate.complexRow_next
#check @Rate.complexRow_difference
#check @Rate.neighboring_difference
#check @Rate.SmallRoot.norm_cap
#check @Rate.row_above_degree
#check @Rate.profile_size
#check @Rate.profile_relative
#print axioms Rate.rowCost_pos
#print axioms Rate.transferCost_nonneg
#print axioms Rate.fraction_mem
#print axioms Rate.degree_fraction
#print axioms Rate.degree_cap
#print axioms Rate.degree_mono
#print axioms Rate.degree_compact
#print axioms Rate.log_ratio_mem
#print axioms Rate.degree_step
#print axioms Rate.profile_physical
#print axioms Rate.profile_low
#print axioms Rate.complexRow_sub
#print axioms Rate.complexRow_next
#print axioms Rate.complexRow_difference
#print axioms Rate.neighboring_difference
#print axioms Rate.SmallRoot.norm_cap
#print axioms Rate.row_above_degree
#print axioms Rate.profile_size
#print axioms Rate.profile_relative

-- RateWeight
#print Rate.Deweighted
#check @Rate.weighted_eq
#check @Rate.damping_mem
#check @Rate.damping_difference
#check @Rate.clamped_ratio
#check @Rate.Deweighted.damped_size
#check @Rate.Deweighted.damped_relative
#check @Rate.p_light
#check @Rate.ratio_power
#check @Rate.Deweighted.weighted_relative
#check @Rate.p_continuousOn_light
#check @Rate.Deweighted.lightFamily
#print axioms Rate.weighted_eq
#print axioms Rate.damping_mem
#print axioms Rate.damping_difference
#print axioms Rate.clamped_ratio
#print axioms Rate.Deweighted.damped_size
#print axioms Rate.Deweighted.damped_relative
#print axioms Rate.p_light
#print axioms Rate.ratio_power
#print axioms Rate.Deweighted.weighted_relative
#print axioms Rate.p_continuousOn_light
#print axioms Rate.Deweighted.lightFamily

-- RateCauchy
#check @Rate.SmallRoot.ne_zero
#check @Rate.conformal_off
#check @Rate.conformal_far
#check @Rate.SmallRoot.factor
#check @Rate.light_ne
#check @Rate.outsideLight_of_far
#check @Rate.SmallRoot.denominators
#check @Rate.reciprocal_gap
#check @Rate.complexTail_zero
#check @Rate.complexTail_step
#check @Rate.complexTail_eq
#check @Rate.continuousOn_coefficient
#check @Rate.continuousOn_counter
#check @Rate.continuousOn_kernel
#check @Rate.continuousOn_complexTail_off
#check @Rate.transform_light
#check @Rate.integral_counter
#check @Rate.integral_complexTail
#check @Rate.complexRow_formula
#check @Rate.regularRow_eq
#check @Rate.light_support_le
#check @Rate.light_compact
#check @Rate.light_off
#check @Rate.integrable_light
#check @Rate.chartRow_eq
#check @Rate.chartRow_far
#check @Rate.chartRow_agree
#check @Rate.chartRow_gap
#check @Rate.chartRow_jump
#check @Rate.regularRow_physical
#check @Rate.regularRow_hermitian
#check @Rate.regularRow_holomorphic
#check @Rate.filtered_eq_profile
#check @Rate.filteredChart_far
#check @Rate.filteredChart_zero
#print axioms Rate.SmallRoot.ne_zero
#print axioms Rate.conformal_off
#print axioms Rate.conformal_far
#print axioms Rate.SmallRoot.factor
#print axioms Rate.light_ne
#print axioms Rate.outsideLight_of_far
#print axioms Rate.SmallRoot.denominators
#print axioms Rate.reciprocal_gap
#print axioms Rate.complexTail_zero
#print axioms Rate.complexTail_step
#print axioms Rate.complexTail_eq
#print axioms Rate.continuousOn_coefficient
#print axioms Rate.continuousOn_counter
#print axioms Rate.continuousOn_kernel
#print axioms Rate.continuousOn_complexTail_off
#print axioms Rate.transform_light
#print axioms Rate.integral_counter
#print axioms Rate.integral_complexTail
#print axioms Rate.complexRow_formula
#print axioms Rate.regularRow_eq
#print axioms Rate.light_support_le
#print axioms Rate.light_compact
#print axioms Rate.light_off
#print axioms Rate.integrable_light
#print axioms Rate.chartRow_eq
#print axioms Rate.chartRow_far
#print axioms Rate.chartRow_agree
#print axioms Rate.chartRow_gap
#print axioms Rate.chartRow_jump
#print axioms Rate.regularRow_physical
#print axioms Rate.regularRow_hermitian
#print axioms Rate.regularRow_holomorphic
#print axioms Rate.filtered_eq_profile
#print axioms Rate.filteredChart_far
#print axioms Rate.filteredChart_zero

-- RateReconstruction
#check @Rate.RegularRows.continuousOn
#check @Rate.RegularRows.delayed
#check @Rate.RegularRows.compressedProfiles
#check @Rate.RegularRows.compressedRegion
#check @Rate.RegularRows.compressedOff
#check @Rate.RegularRows.family
#check @Rate.RegularRows.light_jump
#check @Rate.RegularRows.light_double_jump
#check @Rate.RegularRows.compact_absorption
#check @Rate.RegularRows.high_row
#check @Rate.RegularRows.high_projection
#print axioms Rate.RegularRows.continuousOn
#print axioms Rate.RegularRows.delayed
#print axioms Rate.RegularRows.compressedProfiles
#print axioms Rate.RegularRows.compressedRegion
#print axioms Rate.RegularRows.compressedOff
#print axioms Rate.RegularRows.family
#print axioms Rate.RegularRows.light_jump
#print axioms Rate.RegularRows.light_double_jump
#print axioms Rate.RegularRows.compact_absorption
#print axioms Rate.RegularRows.high_row
#print axioms Rate.RegularRows.high_projection
