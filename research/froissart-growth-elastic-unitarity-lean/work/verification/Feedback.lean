import Froissart.Reserve
import Froissart.RatePhaseCore
import Froissart.RatePhaseWeight
import Froissart.RateReserve
import Froissart.RatePhase
import Froissart.RateFeedbackWeight
import Froissart.RateFeedbackKernel
import Froissart.RateFeedbackMode
import Froissart.RateFeedback
import Froissart.RateDifference
import Froissart.RateLowKernel
import Froissart.RateLowIdentity
import Froissart.RateLow
import Froissart.RateSum
import Froissart.TrialJump
import Froissart.ScalarInputCore
import Froissart.ScalarInput
import Froissart.TrialImag
import Froissart.TrialImagState
import Froissart.TrialReal

open Froissart
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

-- Reserve
#check @Reconstruction.realKernel_pair
#check @Reconstruction.realKernel_physical_le
#check @sWave_im_upper
#check @Model.Input.integrable_term
#check @Model.Input.integrable_pair
#check @Model.Input.compare
#check @Model.scalar_jump
#check @Model.Input.compare_lift
#check @Model.Input.threshold
#print axioms Reconstruction.realKernel_pair
#print axioms Reconstruction.realKernel_physical_le
#print axioms sWave_im_upper
#print axioms Model.Input.integrable_term
#print axioms Model.Input.integrable_pair
#print axioms Model.Input.compare
#print axioms Model.scalar_jump
#print axioms Model.Input.compare_lift
#print axioms Model.Input.threshold

-- RatePhaseCore
#check @Rate.bank_cancel
#check @Rate.coefficient_identity
#check @Rate.tailCoeff_step
#check @Rate.phase_denominator
#check @Rate.phase_denominator_pos
#check @Rate.phase_step
#check @Rate.phase_cancellation
#check @Rate.seriesValue_continuous
#check @Rate.phaseExtra_continuous
#check @Rate.seriesValue_integral
#check @Rate.integral_light
#check @Rate.chartRow_phase
#print axioms Rate.bank_cancel
#print axioms Rate.coefficient_identity
#print axioms Rate.tailCoeff_step
#print axioms Rate.phase_denominator
#print axioms Rate.phase_denominator_pos
#print axioms Rate.phase_step
#print axioms Rate.phase_cancellation
#print axioms Rate.seriesValue_continuous
#print axioms Rate.phaseExtra_continuous
#print axioms Rate.seriesValue_integral
#print axioms Rate.integral_light
#print axioms Rate.chartRow_phase

-- RatePhaseWeight
#check @Rate.offset_mem
#check @Rate.principal_nonneg
#check @Rate.phaseCap_pos
#check @Rate.extraCost_pos
#check @Rate.phaseWeight_mem
#check @Rate.phaseWeight_eq
#check @Rate.phaseWeight_lipschitz
#check @Rate.phaseWeight_holder
#check @Rate.Slice.strip
#check @Rate.MaskBound.filler_slice
#check @Rate.Auxiliary.unbuffered_slice
#check @Rate.Auxiliary.phaseData_slice
#check @Rate.Auxiliary.phaseData_core
#check @Rate.matched_weight
#check @Rate.phase_match
#check @Rate.phaseExtra_mem
#check @Rate.extraIntegral_nonneg
#check @Rate.extraIntegral_le
#print axioms Rate.offset_mem
#print axioms Rate.principal_nonneg
#print axioms Rate.phaseCap_pos
#print axioms Rate.extraCost_pos
#print axioms Rate.phaseWeight_mem
#print axioms Rate.phaseWeight_eq
#print axioms Rate.phaseWeight_lipschitz
#print axioms Rate.phaseWeight_holder
#print axioms Rate.Slice.strip
#print axioms Rate.MaskBound.filler_slice
#print axioms Rate.Auxiliary.unbuffered_slice
#print axioms Rate.Auxiliary.phaseData_slice
#print axioms Rate.Auxiliary.phaseData_core
#print axioms Rate.matched_weight
#print axioms Rate.phase_match
#print axioms Rate.phaseExtra_mem
#print axioms Rate.extraIntegral_nonneg
#print axioms Rate.extraIntegral_le

-- RateReserve
#check @Rate.responseCost_pos
#check @Rate.bufferSize_nonneg
#check @Rate.Slice.bank_size
#check @Rate.Slice.response_bound
#check @Rate.light_real
#check @Rate.Slice.response_im
#check @Rate.response_linear
#check @Rate.filler_zero
#check @Rate.filler_nonneg
#check @Rate.filler_bank
#check @Rate.filler_response
#check @Rate.Auxiliary.response_sector
#print axioms Rate.responseCost_pos
#print axioms Rate.bufferSize_nonneg
#print axioms Rate.Slice.bank_size
#print axioms Rate.Slice.response_bound
#print axioms Rate.light_real
#print axioms Rate.Slice.response_im
#print axioms Rate.response_linear
#print axioms Rate.filler_zero
#print axioms Rate.filler_nonneg
#print axioms Rate.filler_bank
#print axioms Rate.filler_response
#print axioms Rate.Auxiliary.response_sector

-- RatePhase
#check @Rate.Sector.re_nonneg
#check @Rate.Sector.real
#check @Rate.Sector.add
#check @Rate.Sector.scale
#check @Rate.chartRow_affine
#check @Rate.chartRow_im
#check @Rate.Auxiliary.sector_degree
#check @Rate.Auxiliary.sector
#check @Rate.tail_point_nonneg
#check @Rate.row_point_nonneg
#check @Rate.Spatial.feedback
#check @Rate.Auxiliary.feedback_sector
#check @Rate.Auxiliary.feedback_im
#check @Rate.Auxiliary.feedback_quadrant
#print axioms Rate.Sector.re_nonneg
#print axioms Rate.Sector.real
#print axioms Rate.Sector.add
#print axioms Rate.Sector.scale
#print axioms Rate.chartRow_affine
#print axioms Rate.chartRow_im
#print axioms Rate.Auxiliary.sector_degree
#print axioms Rate.Auxiliary.sector
#print axioms Rate.tail_point_nonneg
#print axioms Rate.row_point_nonneg
#print axioms Rate.Spatial.feedback
#print axioms Rate.Auxiliary.feedback_sector
#print axioms Rate.Auxiliary.feedback_im
#print axioms Rate.Auxiliary.feedback_quadrant

-- RateFeedbackWeight
#check @Rate.offset_pair
#check @Rate.phaseWeight_offset
#check @Rate.phaseWeight_change
#check @Rate.Spatial.strip_slice
#check @Rate.Spatial.strip_change
#check @Rate.strip_interpolate
#check @Rate.Spatial.strip_regular_difference
#check @Rate.Slice.regular_sixteenth
#check @Rate.extraIntegral_difference
#check @Rate.Spatial.response_energy
#print axioms Rate.offset_pair
#print axioms Rate.phaseWeight_offset
#print axioms Rate.phaseWeight_change
#print axioms Rate.Spatial.strip_slice
#print axioms Rate.Spatial.strip_change
#print axioms Rate.strip_interpolate
#print axioms Rate.Spatial.strip_regular_difference
#print axioms Rate.Slice.regular_sixteenth
#print axioms Rate.extraIntegral_difference
#print axioms Rate.Spatial.response_energy

-- RateFeedbackKernel
#check @Rate.rootGap_pos
#check @Rate.rootCost_pos
#check @Rate.extraOsc_pos
#check @Rate.responseSpace_nonneg
#check @Rate.r_le_eighteen
#check @Rate.r_relative
#check @Rate.r_absolute
#check @Rate.tailCoeff_cap
#check @Rate.phaseExtra_holder
#check @Rate.Slice.response_space
#check @Rate.ratioCap_lt
#check @Rate.ratioGain_pos
#check @Rate.ratioSpace_pos
#check @Rate.ratioEnergy_pos
#check @Rate.reflected_nonpos
#check @Rate.reflectionRatio_mem
#check @Rate.reflectionRatio_pow
#check @Rate.reflected_root
#check @Rate.attenuated_displacement
#check @Rate.ratio_power_lipschitz
#check @Rate.ratio_space
#check @Rate.ratio_energy
#print axioms Rate.rootGap_pos
#print axioms Rate.rootCost_pos
#print axioms Rate.extraOsc_pos
#print axioms Rate.responseSpace_nonneg
#print axioms Rate.r_le_eighteen
#print axioms Rate.r_relative
#print axioms Rate.r_absolute
#print axioms Rate.tailCoeff_cap
#print axioms Rate.phaseExtra_holder
#print axioms Rate.Slice.response_space
#print axioms Rate.ratioCap_lt
#print axioms Rate.ratioGain_pos
#print axioms Rate.ratioSpace_pos
#print axioms Rate.ratioEnergy_pos
#print axioms Rate.reflected_nonpos
#print axioms Rate.reflectionRatio_mem
#print axioms Rate.reflectionRatio_pow
#print axioms Rate.reflected_root
#print axioms Rate.attenuated_displacement
#print axioms Rate.ratio_power_lipschitz
#print axioms Rate.ratio_space
#print axioms Rate.ratio_energy

-- RateFeedbackMode
#check @Rate.responseSize_pos
#check @Rate.responseMod_nonneg
#check @Rate.changeCost_nonneg
#check @Rate.pairSpace_nonneg
#check @Rate.pairEnergy_nonneg
#check @Rate.singleSpace_nonneg
#check @Rate.singleEnergy_nonneg
#check @Rate.physicalWeight_pos
#check @Rate.inverse_prefactor
#check @Rate.inverse_variation
#check @Rate.transfer_scale_dist
#check @Rate.matched_strip
#check @Rate.Spatial.single_identity
#check @Rate.Spatial.response_size
#check @Rate.Spatial.response_motion
#check @Rate.Spatial.pair_size
#check @Rate.Spatial.single_size
#check @Rate.Spatial.pair_space
#check @Rate.Spatial.pair_energy
#check @Rate.Spatial.single_space
#check @Rate.Spatial.single_energy
#print axioms Rate.responseSize_pos
#print axioms Rate.responseMod_nonneg
#print axioms Rate.changeCost_nonneg
#print axioms Rate.pairSpace_nonneg
#print axioms Rate.pairEnergy_nonneg
#print axioms Rate.singleSpace_nonneg
#print axioms Rate.singleEnergy_nonneg
#print axioms Rate.physicalWeight_pos
#print axioms Rate.inverse_prefactor
#print axioms Rate.inverse_variation
#print axioms Rate.transfer_scale_dist
#print axioms Rate.matched_strip
#print axioms Rate.Spatial.single_identity
#print axioms Rate.Spatial.response_size
#print axioms Rate.Spatial.response_motion
#print axioms Rate.Spatial.pair_size
#print axioms Rate.Spatial.single_size
#print axioms Rate.Spatial.pair_space
#print axioms Rate.Spatial.pair_energy
#print axioms Rate.Spatial.single_space
#print axioms Rate.Spatial.single_energy

-- RateFeedback
#check @Rate.feedbackCost_nonneg
#check @Rate.blend_bound
#check @Rate.blend_dist
#check @Rate.blend_cell
#check @Rate.blend_drift
#check @Rate.Spatial.scaled_pair
#check @Rate.Spatial.high_eq
#check @Rate.Spatial.high_zero
#check @Rate.Spatial.high_size
#check @Rate.Spatial.feedback_size
#check @Rate.Spatial.feedback_space
#check @Rate.Spatial.feedback_energy
#print axioms Rate.feedbackCost_nonneg
#print axioms Rate.blend_bound
#print axioms Rate.blend_dist
#print axioms Rate.blend_cell
#print axioms Rate.blend_drift
#print axioms Rate.Spatial.scaled_pair
#print axioms Rate.Spatial.high_eq
#print axioms Rate.Spatial.high_zero
#print axioms Rate.Spatial.high_size
#print axioms Rate.Spatial.feedback_size
#print axioms Rate.Spatial.feedback_space
#print axioms Rate.Spatial.feedback_energy

-- RateDifference
#check @Rate.Auxiliary.diff_slice
#check @Rate.Auxiliary.diff_energy
#check @Rate.Auxiliary.diff_spatial
#check @Rate.Spatial.single_sub
#check @Rate.Spatial.feedback_sub
#print axioms Rate.Auxiliary.diff_slice
#print axioms Rate.Auxiliary.diff_energy
#print axioms Rate.Auxiliary.diff_spatial
#print axioms Rate.Spatial.single_sub
#print axioms Rate.Spatial.feedback_sub

-- RateLowKernel
#check @Rate.lowKernel_smooth
#check @Rate.exists_low_bound
#check @Rate.lowBound_nonneg
#check @Rate.lowBound_size
#check @Rate.lowBound_dist
#check @Rate.realChartCost_mul
#check @Rate.realChartCost_nonneg
#check @Rate.Spatial.real_chart_space
#check @Rate.Spatial.jump_size
#check @Rate.Spatial.jump_space
#check @Rate.Spatial.jump_gap
#check @Rate.lowBox_mem
#print axioms Rate.lowKernel_smooth
#print axioms Rate.exists_low_bound
#print axioms Rate.lowBound_nonneg
#print axioms Rate.lowBound_size
#print axioms Rate.lowBound_dist
#print axioms Rate.realChartCost_mul
#print axioms Rate.realChartCost_nonneg
#print axioms Rate.Spatial.real_chart_space
#print axioms Rate.Spatial.jump_size
#print axioms Rate.Spatial.jump_space
#print axioms Rate.Spatial.jump_gap
#print axioms Rate.lowBox_mem

-- RateLowIdentity
#check @Rate.lowIntegrand_eq
#check @Rate.Spatial.low_integral
#check @Rate.Spatial.low_zero
#check @Rate.Spatial.sum_eq
#check @Rate.weighted_sub
#check @Rate.delayed_sub
#check @Rate.Spatial.chart_sub
#check @Rate.Spatial.jump_sub
#check @Rate.Spatial.low_sub
#check @Rate.Spatial.sum_sub
#print axioms Rate.lowIntegrand_eq
#print axioms Rate.Spatial.low_integral
#print axioms Rate.Spatial.low_zero
#print axioms Rate.Spatial.sum_eq
#print axioms Rate.weighted_sub
#print axioms Rate.delayed_sub
#print axioms Rate.Spatial.chart_sub
#print axioms Rate.Spatial.jump_sub
#print axioms Rate.Spatial.low_sub
#print axioms Rate.Spatial.sum_sub

-- RateLow
#check @Rate.lowTail_nonneg
#check @Rate.lowMajorant_nonneg
#check @Rate.lowCost_nonneg
#check @Rate.lowPower
#check @Rate.lowIntegral_bound
#check @Rate.Spatial.low_integrand_size
#check @Rate.Spatial.low_integrand_dist
#check @Rate.Spatial.low_size
#check @Rate.Spatial.low_dist
#check @Rate.Spatial.low_space
#check @Rate.Spatial.low_energy
#print axioms Rate.lowTail_nonneg
#print axioms Rate.lowMajorant_nonneg
#print axioms Rate.lowCost_nonneg
#print axioms Rate.lowPower
#print axioms Rate.lowIntegral_bound
#print axioms Rate.Spatial.low_integrand_size
#print axioms Rate.Spatial.low_integrand_dist
#print axioms Rate.Spatial.low_size
#print axioms Rate.Spatial.low_dist
#print axioms Rate.Spatial.low_space
#print axioms Rate.Spatial.low_energy

-- RateSum
#check @Rate.sumCost_nonneg
#check @Rate.Spatial.sum_size
#check @Rate.Spatial.sum_space
#check @Rate.Spatial.sum_energy
#print axioms Rate.sumCost_nonneg
#print axioms Rate.Spatial.sum_size
#print axioms Rate.Spatial.sum_space
#print axioms Rate.Spatial.sum_energy

-- TrialJump
#check @Profile.ofTransfer_sub
#check @Profile.coreQuarter_sub
#check @Profile.auxiliary_sub
#check @Profile.spatial_sub
#check @Profile.stronger_sub
#check @Profile.transfer_mem
#check @Profile.sum_bounds
#check @Profile.trialJumpBounds
#check @Profile.trialJumpLip_nonneg
#check @Profile.trialJumpLip_le
#check @Profile.trialJumpCost_nonneg
#check @Profile.trialJump_eq
#check @Profile.trialJump_read
#check @Profile.trialJump_lift
#check @Profile.trialJump_identifies
#check @Profile.trialJump_bound
#check @Profile.trialJump_lip
#check @Profile.trialJump_lip_common
#print axioms Profile.ofTransfer_sub
#print axioms Profile.coreQuarter_sub
#print axioms Profile.auxiliary_sub
#print axioms Profile.spatial_sub
#print axioms Profile.stronger_sub
#print axioms Profile.transfer_mem
#print axioms Profile.sum_bounds
#print axioms Profile.trialJumpBounds
#print axioms Profile.trialJumpLip_nonneg
#print axioms Profile.trialJumpLip_le
#print axioms Profile.trialJumpCost_nonneg
#print axioms Profile.trialJump_eq
#print axioms Profile.trialJump_read
#print axioms Profile.trialJump_lift
#print axioms Profile.trialJump_identifies
#print axioms Profile.trialJump_bound
#print axioms Profile.trialJump_lip
#print axioms Profile.trialJump_lip_common

-- ScalarInputCore
#check @Profile.clipTime_mem
#check @Profile.clipTime_dist
#check @Profile.clipTime_eq
#check @Profile.smooth_inverseFactor
#check @Profile.clipped_bounds
#check @Profile.read_localInverse
#check @Profile.localInverse_cancel
#check @ScalarInput.jump
#check @ScalarInput.jump_zero
#check @ScalarInput.densityCost_ge
#check @ScalarInput.density_bounds
#check @ScalarInput.read_signal
#check @ScalarInput.signal_add
#check @ScalarInput.signal_smul
#check @ScalarInput.signal_norm
#check @ScalarInput.cost_nonneg
#check @ScalarInput.product_norm
#check @ScalarInput.U_apply
#check @ScalarInput.U_norm
#check @ScalarInput.read_U
#check @ScalarInput.weighted_U
#print axioms Profile.clipTime_mem
#print axioms Profile.clipTime_dist
#print axioms Profile.clipTime_eq
#print axioms Profile.smooth_inverseFactor
#print axioms Profile.clipped_bounds
#print axioms Profile.read_localInverse
#print axioms Profile.localInverse_cancel
#print axioms ScalarInput.jump
#print axioms ScalarInput.jump_zero
#print axioms ScalarInput.densityCost_ge
#print axioms ScalarInput.density_bounds
#print axioms ScalarInput.read_signal
#print axioms ScalarInput.signal_add
#print axioms ScalarInput.signal_smul
#print axioms ScalarInput.signal_norm
#print axioms ScalarInput.cost_nonneg
#print axioms ScalarInput.product_norm
#print axioms ScalarInput.U_apply
#print axioms ScalarInput.U_norm
#print axioms ScalarInput.read_U
#print axioms ScalarInput.weighted_U

-- ScalarInput
#check @Profile.lift_add
#check @Profile.lift_smul
#check @Profile.lift_ext
#check @Profile.lift_localInverse_mul
#check @Profile.transferJump_add
#check @Profile.transferJump_smul
#check @Profile.Identifies.add
#check @Profile.Identifies.smul
#check @ScalarInput.lift_U
#check @ScalarInput.read_quotient
#check @ScalarInput.U_unique
#check @ScalarInput.identifies
#check @ScalarInput.identifies_trial
#check @ScalarInput.identifies_sum
#print axioms Profile.lift_add
#print axioms Profile.lift_smul
#print axioms Profile.lift_ext
#print axioms Profile.lift_localInverse_mul
#print axioms Profile.transferJump_add
#print axioms Profile.transferJump_smul
#print axioms Profile.Identifies.add
#print axioms Profile.Identifies.smul
#print axioms ScalarInput.lift_U
#print axioms ScalarInput.read_quotient
#print axioms ScalarInput.U_unique
#print axioms ScalarInput.identifies
#print axioms ScalarInput.identifies_trial
#print axioms ScalarInput.identifies_sum

-- TrialImag
#check @Model.TrialImag.band_mem
#check @Model.TrialImag.band_le
#check @Model.TrialImag.weighted_continuous
#check @Model.TrialImag.slice_bounds
#check @Model.TrialImag.slice_value
#check @Model.TrialImag.slice_norm
#check @Model.TrialImag.rowBound
#check @Model.TrialImag.cost_pos
#check @Model.TrialImag.data_eq
#check @Model.TrialImag.data_value
#check @Model.TrialImag.bound
#check @Model.TrialImag.at_threshold
#check @Model.TrialImag.value_nonneg
#check @Model.TrialImag.wave
#check @Model.TrialImag.exists_data
#check @Model.TrialImag.data_sub
#check @Model.TrialImag.sub_bound
#check @Model.TrialImag.wave_sub
#check @Model.TrialImag.background
#print axioms Model.TrialImag.band_mem
#print axioms Model.TrialImag.band_le
#print axioms Model.TrialImag.weighted_continuous
#print axioms Model.TrialImag.slice_bounds
#print axioms Model.TrialImag.slice_value
#print axioms Model.TrialImag.slice_norm
#print axioms Model.TrialImag.rowBound
#print axioms Model.TrialImag.cost_pos
#print axioms Model.TrialImag.data_eq
#print axioms Model.TrialImag.data_value
#print axioms Model.TrialImag.bound
#print axioms Model.TrialImag.at_threshold
#print axioms Model.TrialImag.value_nonneg
#print axioms Model.TrialImag.wave
#print axioms Model.TrialImag.exists_data
#print axioms Model.TrialImag.data_sub
#print axioms Model.TrialImag.sub_bound
#print axioms Model.TrialImag.wave_sub
#print axioms Model.TrialImag.background

-- TrialImagState
#check @Model.TrialImag.trialLip_nonneg
#check @Model.TrialImag.trialLip_le
#check @Model.TrialImag.trialCost_nonneg
#check @Model.TrialImag.trial_bound
#check @Model.TrialImag.trial_bound_scaled
#check @Model.TrialImag.trial_zero
#check @Model.TrialImag.trial_nonneg
#check @Model.TrialImag.trial_lip
#check @Model.TrialImag.trial_lip_common
#check @Model.TrialImag.trial_wave
#check @Model.TrialImag.trial_wave_sub
#check @Model.TrialImag.trial_background
#check @Model.TrialImag.center_bound
#check @Model.TrialImag.center_lip
#print axioms Model.TrialImag.trialLip_nonneg
#print axioms Model.TrialImag.trialLip_le
#print axioms Model.TrialImag.trialCost_nonneg
#print axioms Model.TrialImag.trial_bound
#print axioms Model.TrialImag.trial_bound_scaled
#print axioms Model.TrialImag.trial_zero
#print axioms Model.TrialImag.trial_nonneg
#print axioms Model.TrialImag.trial_lip
#print axioms Model.TrialImag.trial_lip_common
#print axioms Model.TrialImag.trial_wave
#print axioms Model.TrialImag.trial_wave_sub
#print axioms Model.TrialImag.trial_background
#print axioms Model.TrialImag.center_bound
#print axioms Model.TrialImag.center_lip

-- TrialReal
#check @TrialReal.denominator_ge
#check @TrialReal.inverse_mem
#check @TrialReal.abs_mem
#check @TrialReal.scaled_size
#check @TrialReal.scaled_lipschitz
#check @TrialReal.scaled_holder
#check @TrialReal.piece_integral
#check @TrialReal.integrand_eq
#check @TrialReal.major_nonneg
#check @TrialReal.pieceCost_nonneg
#check @TrialReal.source_size
#check @TrialReal.source_dist
#check @TrialReal.integrand_size
#check @TrialReal.integrand_dist
#check @TrialReal.piece_size
#check @TrialReal.piece_dist
#check @TrialReal.piece_sub
#check @TrialReal.sample_eq
#check @TrialReal.cost_nonneg
#check @TrialReal.sample_size
#check @TrialReal.sample_dist
#check @TrialReal.sample_sub
#print TrialReal.AngularBound
#check @TrialReal.angular
#check @TrialReal.sample_integrable
#check @TrialReal.coefficient_wave
#check @TrialReal.coefficient_threshold
#check @TrialReal.AngularBound.coefficient_size
#check @TrialReal.AngularBound.coefficient_dist
#check @TrialReal.AngularBound.pack
#check @TrialReal.AngularBound.wave
#check @TrialReal.b_value
#check @TrialReal.b_threshold
#check @TrialReal.norm_le
#check @TrialReal.wave_re
#check @TrialReal.exists_profile
#check @TrialReal.b_sub
#check @TrialReal.sub_norm_le
#check @TrialReal.wave_sub
#print axioms TrialReal.denominator_ge
#print axioms TrialReal.inverse_mem
#print axioms TrialReal.abs_mem
#print axioms TrialReal.scaled_size
#print axioms TrialReal.scaled_lipschitz
#print axioms TrialReal.scaled_holder
#print axioms TrialReal.piece_integral
#print axioms TrialReal.integrand_eq
#print axioms TrialReal.major_nonneg
#print axioms TrialReal.pieceCost_nonneg
#print axioms TrialReal.source_size
#print axioms TrialReal.source_dist
#print axioms TrialReal.integrand_size
#print axioms TrialReal.integrand_dist
#print axioms TrialReal.piece_size
#print axioms TrialReal.piece_dist
#print axioms TrialReal.piece_sub
#print axioms TrialReal.sample_eq
#print axioms TrialReal.cost_nonneg
#print axioms TrialReal.sample_size
#print axioms TrialReal.sample_dist
#print axioms TrialReal.sample_sub
#print axioms TrialReal.angular
#print axioms TrialReal.sample_integrable
#print axioms TrialReal.coefficient_wave
#print axioms TrialReal.coefficient_threshold
#print axioms TrialReal.AngularBound.coefficient_size
#print axioms TrialReal.AngularBound.coefficient_dist
#print axioms TrialReal.AngularBound.pack
#print axioms TrialReal.AngularBound.wave
#print axioms TrialReal.b_value
#print axioms TrialReal.b_threshold
#print axioms TrialReal.norm_le
#print axioms TrialReal.wave_re
#print axioms TrialReal.exists_profile
#print axioms TrialReal.b_sub
#print axioms TrialReal.sub_norm_le
#print axioms TrialReal.wave_sub
