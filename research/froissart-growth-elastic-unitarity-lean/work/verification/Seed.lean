import Froissart.BackgroundWave
import Froissart.SeedBackground
import Froissart.SeedBackgroundExtension
import Froissart.SeedJump
import Froissart.SeedReserve
import Froissart.SeedWeight
import Froissart.SeedWindow
import Froissart.SeedLog
import Froissart.SeedLogAsymptotic
import Froissart.SeedForward
import Froissart.SeedEllipseCore
import Froissart.SeedEllipse
import Froissart.SeedEllipseComparison
import Froissart.SeedEllipseLog
import Froissart.SeedEllipseSlope
import Froissart.SeedEllipseOptical
import Froissart.SeedMoment

open Froissart
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

-- BackgroundWave
#check @Amplitude.lower_of_transfer_strip
#check @Background.product_amplitude
#check @Background.product_transfer
#check @Background.product_transfer_im
#check @Background.product_sWave_pos
#check @Background.higherReserve_pos
#check @Background.higherWave_lower
#check @Background.reserve_pos
#check @Background.reserve_lower
#check @Background.wave_pos
#check @Background.continuousOn_higherReserve
#check @Background.continuousOn_reserve
#check @Background.compact_seed
#check @Background.early_seed
#check @Amplitude.norm_le_transfer_sector
#check @norm_sWave_le_physical_sector
#check @partialWave_im_zero_of_physical
#check @Background.chart_norm_above
#check @Background.realProfile_half
#check @Background.realProfile_small
#check @Background.inv_sqrt_le
#check @Background.trace_norm_le
#check @Background.physical_sector
#check @Background.transfer_sector
#check @Background.upperTrace_norm
#check @Background.wave_norm_le_one
#check @Background.wave_sector
#check @Background.seedInput
#check @Background.forward_zero
#check @Background.forward_add
#check @Background.amplitude_add
#check @Background.added_wave
#check @Background.added_im_lower
#check @Background.added_wave_pos
#check @Background.added_early_seed
#check @Background.sector_square
#check @Background.split_sector
#print Background.Comparison
#check @Background.Comparison.of_split
#check @Background.sector_add
#check @Background.Comparison.seedInput_add
#check @Background.Comparison.assemble
#print axioms Amplitude.lower_of_transfer_strip
#print axioms Background.product_amplitude
#print axioms Background.product_transfer
#print axioms Background.product_transfer_im
#print axioms Background.product_sWave_pos
#print axioms Background.higherReserve_pos
#print axioms Background.higherWave_lower
#print axioms Background.reserve_pos
#print axioms Background.reserve_lower
#print axioms Background.wave_pos
#print axioms Background.continuousOn_higherReserve
#print axioms Background.continuousOn_reserve
#print axioms Background.compact_seed
#print axioms Background.early_seed
#print axioms Amplitude.norm_le_transfer_sector
#print axioms norm_sWave_le_physical_sector
#print axioms partialWave_im_zero_of_physical
#print axioms Background.chart_norm_above
#print axioms Background.realProfile_half
#print axioms Background.realProfile_small
#print axioms Background.inv_sqrt_le
#print axioms Background.trace_norm_le
#print axioms Background.physical_sector
#print axioms Background.transfer_sector
#print axioms Background.upperTrace_norm
#print axioms Background.wave_norm_le_one
#print axioms Background.wave_sector
#print axioms Background.seedInput
#print axioms Background.forward_zero
#print axioms Background.forward_add
#print axioms Background.amplitude_add
#print axioms Background.added_wave
#print axioms Background.added_im_lower
#print axioms Background.added_wave_pos
#print axioms Background.added_early_seed
#print axioms Background.sector_square
#print axioms Background.split_sector
#print axioms Background.Comparison.of_split
#print axioms Background.sector_add
#print axioms Background.Comparison.seedInput_add
#print axioms Background.Comparison.assemble

-- SeedBackground
#check @TrialReal.AngularBound.add
#check @TrialReal.AngularBound.mul
#check @TrialReal.imagTrace_bank
#check @TrialReal.AngularBound.rotate
#check @TrialReal.imagTrace_wave
#check @TrialReal.AngularBound.wave_im
#check @TrialReal.safeSpeed_ge
#check @TrialReal.safeSpeed_pos
#check @TrialReal.safeSpeed_eq
#check @TrialReal.inv_safeSpeed_le
#check @TrialReal.inv_safeSpeed_dist
#check @TrialReal.AngularBound.reserve_wave
#check @Background.product_angular
#check @Background.product_b_wave
#check @Background.product_e_wave
#print axioms TrialReal.AngularBound.add
#print axioms TrialReal.AngularBound.mul
#print axioms TrialReal.imagTrace_bank
#print axioms TrialReal.AngularBound.rotate
#print axioms TrialReal.imagTrace_wave
#print axioms TrialReal.AngularBound.wave_im
#print axioms TrialReal.safeSpeed_ge
#print axioms TrialReal.safeSpeed_pos
#print axioms TrialReal.safeSpeed_eq
#print axioms TrialReal.inv_safeSpeed_le
#print axioms TrialReal.inv_safeSpeed_dist
#print axioms TrialReal.AngularBound.reserve_wave
#print axioms Background.product_angular
#print axioms Background.product_b_wave
#print axioms Background.product_e_wave

-- SeedBackgroundExtension
#check @Background.profile_delayed
#check @Background.product_delayed
#check @Background.product_extension
#check @Background.product_extension_add
#print axioms Background.profile_delayed
#print axioms Background.product_delayed
#print axioms Background.product_extension
#print axioms Background.product_extension_add

-- SeedJump
#check @SeedJump.Fits.add
#check @SeedJump.Fits.mul
#check @SeedJump.Fits.congr
#check @SeedJump.fits_of_half
#check @SeedJump.inv_positive
#check @SeedJump.arg_mem
#check @SeedJump.arg_dist
#check @SeedJump.compact_box
#check @SeedJump.convex_box
#check @SeedJump.fits_smooth
#check @SeedJump.sqrt_dist
#check @SeedJump.fits_sqrt
#check @SeedJump.chart_fits
#check @SeedJump.reflected_smooth
#check @SeedJump.energy_inv
#check @SeedJump.reflected_eq
#check @SeedJump.velocity_fits
#check @SeedJump.decay_fits
#check @SeedJump.product_identifies
#print axioms SeedJump.Fits.add
#print axioms SeedJump.Fits.mul
#print axioms SeedJump.Fits.congr
#print axioms SeedJump.fits_of_half
#print axioms SeedJump.inv_positive
#print axioms SeedJump.arg_mem
#print axioms SeedJump.arg_dist
#print axioms SeedJump.compact_box
#print axioms SeedJump.convex_box
#print axioms SeedJump.fits_smooth
#print axioms SeedJump.sqrt_dist
#print axioms SeedJump.fits_sqrt
#print axioms SeedJump.chart_fits
#print axioms SeedJump.reflected_smooth
#print axioms SeedJump.energy_inv
#print axioms SeedJump.reflected_eq
#print axioms SeedJump.velocity_fits
#print axioms SeedJump.decay_fits
#print axioms SeedJump.product_identifies

-- SeedReserve
#check @Background.realProfile_tenth
#check @Background.sWave_uniform
#check @Background.stripConstant_pos
#check @Background.higherReserve_uniform
#check @Background.uniform_reserve
#check @Background.Comparison.of_exponential
#print axioms Background.realProfile_tenth
#print axioms Background.sWave_uniform
#print axioms Background.stripConstant_pos
#print axioms Background.higherReserve_uniform
#print axioms Background.uniform_reserve
#print axioms Background.Comparison.of_exponential

-- SeedWeight
#check @SeedWeight.cap_pos
#check @SeedWeight.log_bounds
#check @SeedWeight.good_p
#check @SeedWeight.scale_pos
#check @SeedWeight.multiplier_nonneg
#check @SeedWeight.absorb
#check @SeedWeight.size
#check @SeedWeight.scale_change
#check @SeedWeight.power_le
#check @SeedWeight.power
#check @SeedWeight.energy_le
#check @SeedWeight.energy
#check @SeedWeight.norm_value
#check @SeedWeight.variation
#check @SeedWeight.exists_bounds
#check @SeedWeight.read_factor
#check @SeedWeight.restore
#check @SeedWeight.lift_factor
#check @SeedWeight.identifies
#print axioms SeedWeight.cap_pos
#print axioms SeedWeight.log_bounds
#print axioms SeedWeight.good_p
#print axioms SeedWeight.scale_pos
#print axioms SeedWeight.multiplier_nonneg
#print axioms SeedWeight.absorb
#print axioms SeedWeight.size
#print axioms SeedWeight.scale_change
#print axioms SeedWeight.power_le
#print axioms SeedWeight.power
#print axioms SeedWeight.energy_le
#print axioms SeedWeight.energy
#print axioms SeedWeight.norm_value
#print axioms SeedWeight.variation
#print axioms SeedWeight.exists_bounds
#print axioms SeedWeight.read_factor
#print axioms SeedWeight.restore
#print axioms SeedWeight.lift_factor
#print axioms SeedWeight.identifies

-- SeedWindow
#check @SeedWindow.box_open
#check @SeedWindow.box_subset
#check @SeedWindow.window_compact
#check @SeedWindow.point_mem
#check @SeedWindow.window_subset
#check @SeedWindow.point_dist
#check @SeedWindow.sample_eq
#check @SeedWindow.bounded
#check @SeedWindow.angular
#check @SeedWindow.regular
#check @SeedWindow.choose_scale
#check @SeedWindow.exists_of_component
#print axioms SeedWindow.box_open
#print axioms SeedWindow.box_subset
#print axioms SeedWindow.window_compact
#print axioms SeedWindow.point_mem
#print axioms SeedWindow.window_subset
#print axioms SeedWindow.point_dist
#print axioms SeedWindow.sample_eq
#print axioms SeedWindow.bounded
#print axioms SeedWindow.angular
#print axioms SeedWindow.regular
#print axioms SeedWindow.choose_scale
#print axioms SeedWindow.exists_of_component

-- SeedLog
#check @SeedLog.L_eq
#check @SeedLog.logArg_off
#check @SeedLog.L_off
#check @SeedLog.logArg_ge
#check @SeedLog.logArg_pos
#check @SeedLog.logArg_re
#check @SeedLog.logArg_side
#check @SeedLog.logArg_slit
#check @SeedLog.L_diff
#check @SeedLog.L_analytic
#check @SeedLog.logArg_star
#check @SeedLog.L_star
#check @SeedLog.L_star_off
#check @SeedLog.L_re
#check @SeedLog.L_im
#check @SeedLog.L_im_le
#check @SeedLog.L_im_lower_nonneg
#check @SeedLog.L_im_upper_nonpos
#check @SeedLog.L_below
#check @SeedLog.L_im_below
#check @SeedLog.L_im_above
#check @SeedLog.L_im_above_lower
#check @SeedLog.logArg_holder
#check @SeedLog.L_holder
#check @SeedLog.L_compactHolder
#check @SeedLog.root_diff_le_one
#check @SeedLog.logArg_sq
#check @SeedLog.logArg_sq_bound
#check @SeedLog.logArg_norm_sq
#check @SeedLog.L_re_bound
#check @SeedLog.L_norm_le
#check @SeedLog.L_growth
#check @SeedLog.L_block
#print axioms SeedLog.L_eq
#print axioms SeedLog.logArg_off
#print axioms SeedLog.L_off
#print axioms SeedLog.logArg_ge
#print axioms SeedLog.logArg_pos
#print axioms SeedLog.logArg_re
#print axioms SeedLog.logArg_side
#print axioms SeedLog.logArg_slit
#print axioms SeedLog.L_diff
#print axioms SeedLog.L_analytic
#print axioms SeedLog.logArg_star
#print axioms SeedLog.L_star
#print axioms SeedLog.L_star_off
#print axioms SeedLog.L_re
#print axioms SeedLog.L_im
#print axioms SeedLog.L_im_le
#print axioms SeedLog.L_im_lower_nonneg
#print axioms SeedLog.L_im_upper_nonpos
#print axioms SeedLog.L_below
#print axioms SeedLog.L_im_below
#print axioms SeedLog.L_im_above
#print axioms SeedLog.L_im_above_lower
#print axioms SeedLog.logArg_holder
#print axioms SeedLog.L_holder
#print axioms SeedLog.L_compactHolder
#print axioms SeedLog.root_diff_le_one
#print axioms SeedLog.logArg_sq
#print axioms SeedLog.logArg_sq_bound
#print axioms SeedLog.logArg_norm_sq
#print axioms SeedLog.L_re_bound
#print axioms SeedLog.L_norm_le
#print axioms SeedLog.L_growth
#print axioms SeedLog.L_block

-- SeedLogAsymptotic
#check @SeedLog.L_re_error
#check @SeedLog.L_re_norm_error
#check @SeedLog.L_re_limit
#check @SeedLog.L_re_atTop
#check @SeedLog.L_re_atBot
#check @SeedLog.L_zero
#check @SeedLog.L_re_zero_mem
#check @SeedLog.exp_neg_L_zero
#check @SeedLog.H₀_im
#check @SeedLog.H₀_phase
#check @SeedLog.H₀_error
#check @SeedLog.H₀_limit
#print axioms SeedLog.L_re_error
#print axioms SeedLog.L_re_norm_error
#print axioms SeedLog.L_re_limit
#print axioms SeedLog.L_re_atTop
#print axioms SeedLog.L_re_atBot
#print axioms SeedLog.L_zero
#print axioms SeedLog.L_re_zero_mem
#print axioms SeedLog.exp_neg_L_zero
#print axioms SeedLog.H₀_im
#print axioms SeedLog.H₀_phase
#print axioms SeedLog.H₀_error
#print axioms SeedLog.H₀_limit

-- SeedForward
#check @SeedForward.coefficient_pos
#check @SeedForward.beta_zero
#check @SeedForward.exp_phase
#check @SeedForward.principal_im
#check @SeedForward.continuous_principal
#check @SeedForward.kinematic_limit
#check @SeedForward.principal_limit
#check @SeedForward.optical_limit
#check @SeedForward.trajectory_deriv
#check @SeedForward.mean_integrable
#check @SeedForward.mean_mem
#check @SeedForward.gammaTerm_eq
#check @SeedForward.numerator_deriv
#check @SeedForward.denominator_deriv
#check @SeedForward.sine_deriv
#check @SeedForward.gammaTerm_deriv
#check @SeedForward.gammaSlope_deriv_zero
#check @SeedForward.divided_limit
#check @SeedForward.removed_eq
#check @SeedForward.average_eq
#check @SeedForward.average_deriv
#check @SeedForward.trajectory_zero
#check @SeedForward.intercept_formula
#print axioms SeedForward.coefficient_pos
#print axioms SeedForward.beta_zero
#print axioms SeedForward.exp_phase
#print axioms SeedForward.principal_im
#print axioms SeedForward.continuous_principal
#print axioms SeedForward.kinematic_limit
#print axioms SeedForward.principal_limit
#print axioms SeedForward.optical_limit
#print axioms SeedForward.trajectory_deriv
#print axioms SeedForward.mean_integrable
#print axioms SeedForward.mean_mem
#print axioms SeedForward.gammaTerm_eq
#print axioms SeedForward.numerator_deriv
#print axioms SeedForward.denominator_deriv
#print axioms SeedForward.sine_deriv
#print axioms SeedForward.gammaTerm_deriv
#print axioms SeedForward.gammaSlope_deriv_zero
#print axioms SeedForward.divided_limit
#print axioms SeedForward.removed_eq
#print axioms SeedForward.average_eq
#print axioms SeedForward.average_deriv
#print axioms SeedForward.trajectory_zero
#print axioms SeedForward.intercept_formula

-- SeedEllipseCore
#check @SeedEllipse.vertex_pos
#check @SeedEllipse.vertex_mem
#check @SeedEllipse.wave_bankSlice
#check @SeedEllipse.wave_eq_projection
#check @SeedEllipse.speed_le
#check @SeedEllipse.wave_le_closed
#check @SeedEllipse.wave_le_high_closed
#check @SeedEllipse.compact_maximum_of_block
#print axioms SeedEllipse.vertex_pos
#print axioms SeedEllipse.vertex_mem
#print axioms SeedEllipse.wave_bankSlice
#print axioms SeedEllipse.wave_eq_projection
#print axioms SeedEllipse.speed_le
#print axioms SeedEllipse.wave_le_closed
#print axioms SeedEllipse.wave_le_high_closed
#print axioms SeedEllipse.compact_maximum_of_block

-- SeedEllipse
#check @SeedEllipse.mapsTo_strip
#check @SeedEllipse.analytic_closed
#check @SeedEllipse.wave_le_maximum
#check @SeedEllipse.wave_le_high
#check @SeedEllipse.partialWave_le_maximum
#check @SeedEllipse.partialWave_le_high
#check @SeedEllipse.compact_maximum
#check @SeedEllipse.partialWave_le_compact_block
#check @SeedEllipse.partialWave_le_compact
#print axioms SeedEllipse.mapsTo_strip
#print axioms SeedEllipse.analytic_closed
#print axioms SeedEllipse.wave_le_maximum
#print axioms SeedEllipse.wave_le_high
#print axioms SeedEllipse.partialWave_le_maximum
#print axioms SeedEllipse.partialWave_le_high
#print axioms SeedEllipse.compact_maximum
#print axioms SeedEllipse.partialWave_le_compact_block
#print axioms SeedEllipse.partialWave_le_compact

-- SeedEllipseComparison
#check @SeedEllipse.tJump_zero_of_strip
#check @SeedEllipse.physical_real
#check @SeedEllipse.partialWave_real
#check @SeedEllipse.partialWave_split
#check @SeedEllipse.comparison
#check @SeedEllipse.comparison_of_terms
#print axioms SeedEllipse.tJump_zero_of_strip
#print axioms SeedEllipse.physical_real
#print axioms SeedEllipse.partialWave_real
#print axioms SeedEllipse.partialWave_split
#print axioms SeedEllipse.comparison
#print axioms SeedEllipse.comparison_of_terms

-- SeedEllipseLog
#check @SeedEllipse.crossedH_eq
#check @SeedEllipse.crossedH_reflect
#check @SeedEllipse.crossedH_analytic
#check @SeedEllipse.crossedH_im
#check @SeedEllipse.transfer_pair
#check @SeedEllipse.crossedH_re
#check @SeedEllipse.crossedH_norm
#check @SeedEllipse.crossedH_exp
#check @SeedEllipse.beta_eq
#check @SeedEllipse.chart_norm
#check @SeedEllipse.beta_norm
#check @SeedEllipse.log_decay_le
#print axioms SeedEllipse.crossedH_eq
#print axioms SeedEllipse.crossedH_reflect
#print axioms SeedEllipse.crossedH_analytic
#print axioms SeedEllipse.crossedH_im
#print axioms SeedEllipse.transfer_pair
#print axioms SeedEllipse.crossedH_re
#print axioms SeedEllipse.crossedH_norm
#print axioms SeedEllipse.crossedH_exp
#print axioms SeedEllipse.beta_eq
#print axioms SeedEllipse.chart_norm
#print axioms SeedEllipse.beta_norm
#print axioms SeedEllipse.log_decay_le

-- SeedEllipseSlope
#check @SeedEllipse.denominator_ne
#check @SeedEllipse.exists_slope_bound
#print SeedEllipse.Slope
#print SeedEllipse.Parameter
#check @SeedEllipse.Parameter.scale
#check @SeedEllipse.slope_integrable
#check @SeedEllipse.averageSlope_entire
#check @SeedEllipse.crossed_reflect
#check @SeedEllipse.crossed_analytic
#check @SeedEllipse.exists_crossed_bound
#print axioms SeedEllipse.denominator_ne
#print axioms SeedEllipse.exists_slope_bound
#print axioms SeedEllipse.Parameter.scale
#print axioms SeedEllipse.slope_integrable
#print axioms SeedEllipse.averageSlope_entire
#print axioms SeedEllipse.crossed_reflect
#print axioms SeedEllipse.crossed_analytic
#print axioms SeedEllipse.exists_crossed_bound

-- SeedEllipseOptical
#check @SeedEllipse.exists_crossed_wave_bound
#check @SeedEllipse.comparison_of_crossed
#print axioms SeedEllipse.exists_crossed_wave_bound
#print axioms SeedEllipse.comparison_of_crossed

-- SeedMoment
#check @SeedMoment.moment_zero
#check @SeedMoment.moment_spin_zero
#check @SeedMoment.moment_recurrences
#check @SeedMoment.moment_add
#print axioms SeedMoment.moment_zero
#print axioms SeedMoment.moment_spin_zero
#print axioms SeedMoment.moment_recurrences
#print axioms SeedMoment.moment_add
