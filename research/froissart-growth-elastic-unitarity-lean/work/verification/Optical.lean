import Froissart.SeedSquare
import Froissart.SeedSinc
import Froissart.SeedSincClosure
import Froissart.SeedMixture
import Froissart.SeedGaussianReal
import Froissart.SeedGaussian
import Froissart.SeedLevyBase
import Froissart.SeedLevyMeasure
import Froissart.SeedLevyTransform
import Froissart.SeedLevyDerivative
import Froissart.SeedLevy
import Froissart.SeedLogAngularRoot
import Froissart.SeedLogAngularClosure
import Froissart.SeedLogAngular
import Froissart.SeedLogAngularSeries
import Froissart.SeedSheet
import Froissart.SeedEntire
import Froissart.SeedEntireBound
import Froissart.SeedTrajectory
import Froissart.SeedPrimitive
import Froissart.SeedAnalytic
import Froissart.SeedOptical
import Froissart.SeedGrowth
import Froissart.SeedAverage
import Froissart.SeedPhysicalLog
import Froissart.SeedDirectBoundCore
import Froissart.SeedOpticalLimit
import Froissart.SeedWitness

open Froissart
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

-- SeedSquare
#check @SeedSquare.b_nonneg
#check @SeedSquare.b_le_one
#check @SeedSquare.b_step
#check @SeedSquare.b_desc
#check @SeedSquare.b_choose
#check @SeedSquare.convolution
#check @SeedSquare.norm_term_le
#check @SeedSquare.summable_norm_term
#check @SeedSquare.summable_term
#check @SeedSquare.hasSum_square
#print axioms SeedSquare.b_nonneg
#print axioms SeedSquare.b_le_one
#print axioms SeedSquare.b_step
#print axioms SeedSquare.b_desc
#print axioms SeedSquare.b_choose
#print axioms SeedSquare.convolution
#print axioms SeedSquare.norm_term_le
#print axioms SeedSquare.summable_norm_term
#print axioms SeedSquare.summable_term
#print axioms SeedSquare.hasSum_square

-- SeedSinc
#check @SeedSinc.hasSum_sinc
#check @SeedSinc.coeff_abs_summable
#check @SeedSinc.angular_series
#check @SeedSinc.jet_continuous
#check @SeedSinc.jet_bound
#check @SeedSinc.pair_jet
#check @SeedSinc.hasSum_moment
#check @SeedSinc.pair_eq_square
#check @SeedSinc.pair_nonneg
#print axioms SeedSinc.hasSum_sinc
#print axioms SeedSinc.coeff_abs_summable
#print axioms SeedSinc.angular_series
#print axioms SeedSinc.jet_continuous
#print axioms SeedSinc.jet_bound
#print axioms SeedSinc.pair_jet
#print axioms SeedSinc.hasSum_moment
#print axioms SeedSinc.pair_eq_square
#print axioms SeedSinc.pair_nonneg

-- SeedSincClosure
#check @SeedSinc.pair_offdiag
#check @SeedSinc.pair_diag
#check @SeedSinc.monomial_expansion
#check @SeedSinc.weight_nonneg
#check @SeedSinc.hasSum_weight
#check @SeedSinc.summable_majorant
#check @SeedSinc.addition
#check @SeedSinc.mass_one
#check @SeedSinc.partial_positive
#check @SeedSinc.partial_bound
#check @SeedSinc.partial_error
#check @SeedSinc.uniform
#check @SeedSinc.posLimit
#print axioms SeedSinc.pair_offdiag
#print axioms SeedSinc.pair_diag
#print axioms SeedSinc.monomial_expansion
#print axioms SeedSinc.weight_nonneg
#print axioms SeedSinc.hasSum_weight
#print axioms SeedSinc.summable_majorant
#print axioms SeedSinc.addition
#print axioms SeedSinc.mass_one
#print axioms SeedSinc.partial_positive
#print axioms SeedSinc.partial_bound
#print axioms SeedSinc.partial_error
#print axioms SeedSinc.uniform
#print axioms SeedSinc.posLimit

-- SeedMixture
#check @SeedMixture.FirstMoment.mono
#check @SeedMixture.FirstMoment.smul
#check @SeedMixture.FirstMoment.bound
#check @SeedMixture.forward
#check @SeedMixture.mass_nonneg
#check @SeedMixture.mass_eq
#check @SeedMixture.D_integrable
#check @SeedMixture.continuous_D
#check @SeedMixture.D_bound
#check @SeedMixture.measurable_weight
#check @SeedMixture.weight_bound
#check @SeedMixture.mode_integrable
#check @SeedMixture.mode_nonneg
#check @SeedMixture.mode_mono
#check @SeedMixture.poly_integral
#check @SeedMixture.poly_tendsto
#check @SeedMixture.sum_mode
#check @SeedMixture.poly_positive
#check @SeedMixture.posLimit
#check @SeedMixture.pair_mode
#check @SeedMixture.square_integrable
#check @SeedMixture.pair_eq
#check @SeedMixture.pair_nonneg
#check @SeedMixture.pair_mono
#check @SeedMixture.posLimit_sub_of_le
#check @SeedMixture.pair_mono_scaled
#check @SeedMixture.physical_eq
#check @SeedMixture.physical_posLimit
#print axioms SeedMixture.FirstMoment.mono
#print axioms SeedMixture.FirstMoment.smul
#print axioms SeedMixture.FirstMoment.bound
#print axioms SeedMixture.forward
#print axioms SeedMixture.mass_nonneg
#print axioms SeedMixture.mass_eq
#print axioms SeedMixture.D_integrable
#print axioms SeedMixture.continuous_D
#print axioms SeedMixture.D_bound
#print axioms SeedMixture.measurable_weight
#print axioms SeedMixture.weight_bound
#print axioms SeedMixture.mode_integrable
#print axioms SeedMixture.mode_nonneg
#print axioms SeedMixture.mode_mono
#print axioms SeedMixture.poly_integral
#print axioms SeedMixture.poly_tendsto
#print axioms SeedMixture.sum_mode
#print axioms SeedMixture.poly_positive
#print axioms SeedMixture.posLimit
#print axioms SeedMixture.pair_mode
#print axioms SeedMixture.square_integrable
#print axioms SeedMixture.pair_eq
#print axioms SeedMixture.pair_nonneg
#print axioms SeedMixture.pair_mono
#print axioms SeedMixture.posLimit_sub_of_le
#print axioms SeedMixture.pair_mono_scaled
#print axioms SeedMixture.physical_eq
#print axioms SeedMixture.physical_posLimit

-- SeedGaussianReal
#check @SeedGaussian.gaussian_reciprocal
#print axioms SeedGaussian.gaussian_reciprocal

-- SeedGaussian
#check @SeedGaussian.integral_real
#check @SeedGaussian.integral_ofReal
#check @SeedGaussian.norm_integrand
#check @SeedGaussian.norm_le
#check @SeedGaussian.measurable
#check @SeedGaussian.integrable_of_nonneg
#check @SeedGaussian.integrable
#check @SeedGaussian.analytic_integral
#check @SeedGaussian.integral
#print axioms SeedGaussian.integral_real
#print axioms SeedGaussian.integral_ofReal
#print axioms SeedGaussian.norm_integrand
#print axioms SeedGaussian.norm_le
#print axioms SeedGaussian.measurable
#print axioms SeedGaussian.integrable_of_nonneg
#print axioms SeedGaussian.integrable
#print axioms SeedGaussian.analytic_integral
#print axioms SeedGaussian.integral

-- SeedLevyBase
#check @SeedLevy.W_pow_zero
#check @SeedLevy.W_pow_deriv
#check @SeedLevy.trajectory_deriv
#print axioms SeedLevy.W_pow_zero
#print axioms SeedLevy.W_pow_deriv
#print axioms SeedLevy.trajectory_deriv

-- SeedLevyMeasure
#check @SeedLevy.radius_nonneg
#check @SeedLevy.radius_pos
#check @SeedLevy.radius_measurable
#check @SeedLevy.normalizer_nonneg
#check @SeedLevy.density_nonneg
#check @SeedLevy.density_measurable
#check @SeedLevy.positiveDensity_measurable
#check @SeedLevy.positiveDensity_lt_top
#check @SeedLevy.positiveDensity_toReal
#check @SeedLevy.ae_pos
#check @SeedLevy.restrict_Ioi
#check @SeedLevy.restrict_Ici
#check @SeedLevy.integrable_iff
#check @SeedLevy.integral_eq
#check @SeedLevy.density_integrable
#check @SeedLevy.finite
#check @SeedLevy.density_moment_le
#check @SeedLevy.integrable_radius
#check @SeedLevy.density_le
#check @SeedLevy.measure_le
#check @SeedLevy.measure_add_le
#check @SeedLevy.measure_le_one
#print axioms SeedLevy.radius_nonneg
#print axioms SeedLevy.radius_pos
#print axioms SeedLevy.radius_measurable
#print axioms SeedLevy.normalizer_nonneg
#print axioms SeedLevy.density_nonneg
#print axioms SeedLevy.density_measurable
#print axioms SeedLevy.positiveDensity_measurable
#print axioms SeedLevy.positiveDensity_lt_top
#print axioms SeedLevy.positiveDensity_toReal
#print axioms SeedLevy.ae_pos
#print axioms SeedLevy.restrict_Ioi
#print axioms SeedLevy.restrict_Ici
#print axioms SeedLevy.integrable_iff
#print axioms SeedLevy.integral_eq
#print axioms SeedLevy.density_integrable
#print axioms SeedLevy.finite
#print axioms SeedLevy.density_moment_le
#print axioms SeedLevy.integrable_radius
#print axioms SeedLevy.density_le
#print axioms SeedLevy.measure_le
#print axioms SeedLevy.measure_add_le
#print axioms SeedLevy.measure_le_one

-- SeedLevyTransform
#check @SeedLevy.laplace_integrable
#check @SeedLevy.laplace
#check @SeedLevy.total_real
#check @SeedLevy.total
#check @SeedLevy.total_le_one
#check @SeedLevy.representation
#check @SeedLevy.scaled_power
#print axioms SeedLevy.laplace_integrable
#print axioms SeedLevy.laplace
#print axioms SeedLevy.total_real
#print axioms SeedLevy.total
#print axioms SeedLevy.total_le_one
#print axioms SeedLevy.representation
#print axioms SeedLevy.scaled_power

-- SeedLevyDerivative
#check @SeedLevy.tilted_radius
#check @SeedLevy.laplace_deriv_zero
#check @SeedLevy.first_moment_eq
#print axioms SeedLevy.tilted_radius
#print axioms SeedLevy.laplace_deriv_zero
#print axioms SeedLevy.first_moment_eq

-- SeedLevy
#check @SeedLevy.firstMoment
#check @SeedLevy.mass_eq
#check @SeedLevy.posLimit
#check @SeedLevy.pair_eq
#check @SeedLevy.pair_nonneg
#check @SeedLevy.posLimit_sub
#check @SeedLevy.pair_le
#check @SeedLevy.mass_le
#check @SeedLevy.mass_le_one
#check @SeedLevy.posLimit_linear
#check @SeedLevy.D_bound
#check @SeedLevy.frequency_pos
#check @SeedLevy.jump
#check @SeedLevy.D_eq_of_ne
#check @SeedLevy.D_eq
#check @SeedLevy.D_forward
#check @SeedLevy.D_zero_frequency
#check @SeedLevy.extended_eq
#check @SeedLevy.continuous_extended
#check @SeedLevy.quotient_limit
#check @SeedLevy.posLimit_extended
#check @SeedLevy.trajectory_jump
#check @SeedLevy.trajectory_posLimit
#print axioms SeedLevy.firstMoment
#print axioms SeedLevy.mass_eq
#print axioms SeedLevy.posLimit
#print axioms SeedLevy.pair_eq
#print axioms SeedLevy.pair_nonneg
#print axioms SeedLevy.posLimit_sub
#print axioms SeedLevy.pair_le
#print axioms SeedLevy.mass_le
#print axioms SeedLevy.mass_le_one
#print axioms SeedLevy.posLimit_linear
#print axioms SeedLevy.D_bound
#print axioms SeedLevy.frequency_pos
#print axioms SeedLevy.jump
#print axioms SeedLevy.D_eq_of_ne
#print axioms SeedLevy.D_eq
#print axioms SeedLevy.D_forward
#print axioms SeedLevy.D_zero_frequency
#print axioms SeedLevy.extended_eq
#print axioms SeedLevy.continuous_extended
#print axioms SeedLevy.quotient_limit
#print axioms SeedLevy.posLimit_extended
#print axioms SeedLevy.trajectory_jump
#print axioms SeedLevy.trajectory_posLimit

-- SeedLogAngularRoot
#check @SeedLog.sqrtGap_posLimit
#check @SeedLog.beta_posLimit_of_pos
#check @SeedLog.beta_posLimit
#print axioms SeedLog.sqrtGap_posLimit
#print axioms SeedLog.beta_posLimit_of_pos
#print axioms SeedLog.beta_posLimit

-- SeedLogAngularClosure
#check @Rate.PosExpansion.subReflected
#check @Rate.PosLimit.subReflected
#check @Rate.PosLimit.negLog
#print axioms Rate.PosExpansion.subReflected
#print axioms Rate.PosLimit.subReflected
#print axioms Rate.PosLimit.negLog

-- SeedLogAngular
#check @SeedLog.rootScale_pos
#check @SeedLog.rootLoss_posLimit
#check @SeedLog.rootLoss_abs_lt
#check @SeedLog.L_re_rootLoss
#check @SeedLog.angular_difference
#check @SeedLog.angular_constant
#check @SeedLog.angular_posLimit_of_le
#check @SeedLog.angular_posLimit
#print axioms SeedLog.rootScale_pos
#print axioms SeedLog.rootLoss_posLimit
#print axioms SeedLog.rootLoss_abs_lt
#print axioms SeedLog.L_re_rootLoss
#print axioms SeedLog.angular_difference
#print axioms SeedLog.angular_constant
#print axioms SeedLog.angular_posLimit_of_le
#print axioms SeedLog.angular_posLimit

-- SeedLogAngularSeries
#check @Rate.PosLimit.mono
#check @Rate.PosLimit.div_const
#check @Rate.PosLimit.summable
#check @Rate.PosLimit.tsum
#check @Rate.PosLimit.of_hasSum
#check @Rate.PosLimit.exp
#check @Rate.PosLimit.expSeries
#check @Rate.shifted_factorial_hasSum
#check @Rate.PosLimit.expSeries_succ
#check @Rate.PosLimit.expWeighted
#print axioms Rate.PosLimit.mono
#print axioms Rate.PosLimit.div_const
#print axioms Rate.PosLimit.summable
#print axioms Rate.PosLimit.tsum
#print axioms Rate.PosLimit.of_hasSum
#print axioms Rate.PosLimit.exp
#print axioms Rate.PosLimit.expSeries
#print axioms Rate.shifted_factorial_hasSum
#print axioms Rate.PosLimit.expSeries_succ
#print axioms Rate.PosLimit.expWeighted

-- SeedSheet
#check @SeedSheet.a_ge
#check @SeedSheet.a_pos
#check @SeedSheet.a_sq
#check @SeedSheet.arg_re
#check @SeedSheet.arg_slit
#check @SeedSheet.S_sq
#check @SeedSheet.S_ge
#check @SeedSheet.S_ne
#check @SeedSheet.S_zero
#check @SeedSheet.root19_off
#check @SeedSheet.S_off
#check @SeedSheet.S_star
#check @SeedSheet.root19_diff
#check @SeedSheet.S_diff
#check @SeedSheet.S_holder
#check @SeedSheet.S_block
#check @SeedSheet.shift_sq
#check @SeedSheet.R_sq
#check @SeedSheet.R_prod
#check @SeedSheet.R_re
#check @SeedSheet.R_eq_sqrt
#print axioms SeedSheet.a_ge
#print axioms SeedSheet.a_pos
#print axioms SeedSheet.a_sq
#print axioms SeedSheet.arg_re
#print axioms SeedSheet.arg_slit
#print axioms SeedSheet.S_sq
#print axioms SeedSheet.S_ge
#print axioms SeedSheet.S_ne
#print axioms SeedSheet.S_zero
#print axioms SeedSheet.root19_off
#print axioms SeedSheet.S_off
#print axioms SeedSheet.S_star
#print axioms SeedSheet.root19_diff
#print axioms SeedSheet.S_diff
#print axioms SeedSheet.S_holder
#print axioms SeedSheet.S_block
#print axioms SeedSheet.shift_sq
#print axioms SeedSheet.R_sq
#print axioms SeedSheet.R_prod
#print axioms SeedSheet.R_re
#print axioms SeedSheet.R_eq_sqrt

-- SeedEntire
#check @SeedEntire.differentiable_factorial_series
#check @SeedEntire.coshRoot_differentiable
#check @SeedEntire.sinhcRoot_differentiable
#check @SeedEntire.coshRoot_analyticAt
#check @SeedEntire.sinhcRoot_analyticAt
#check @SeedEntire.coshRoot_sq
#check @SeedEntire.sinhcRoot_sq
#check @SeedEntire.coshRoot_zero
#check @SeedEntire.sinhcRoot_zero
#check @SeedEntire.coshRoot_star
#check @SeedEntire.sinhcRoot_star
#check @SeedEntire.center_zero
#check @SeedEntire.slope_zero
#check @SeedEntire.expDiv_zero
#check @SeedEntire.center_star
#check @SeedEntire.slope_star
#check @SeedEntire.expDiv_star
#check @SeedEntire.exp_neg_sub
#check @SeedEntire.exp_neg_add
#check @SeedEntire.mul_expDiv
#check @SeedEntire.expDiv_eq_div
#check @SeedEntire.center_analyticAt
#check @SeedEntire.slope_analyticAt
#check @SeedEntire.expDiv_analyticAt
#check @SeedEntire.center_differentiableAt
#check @SeedEntire.slope_differentiableAt
#check @SeedEntire.expDiv_differentiableAt
#print axioms SeedEntire.differentiable_factorial_series
#print axioms SeedEntire.coshRoot_differentiable
#print axioms SeedEntire.sinhcRoot_differentiable
#print axioms SeedEntire.coshRoot_analyticAt
#print axioms SeedEntire.sinhcRoot_analyticAt
#print axioms SeedEntire.coshRoot_sq
#print axioms SeedEntire.sinhcRoot_sq
#print axioms SeedEntire.coshRoot_zero
#print axioms SeedEntire.sinhcRoot_zero
#print axioms SeedEntire.coshRoot_star
#print axioms SeedEntire.sinhcRoot_star
#print axioms SeedEntire.center_zero
#print axioms SeedEntire.slope_zero
#print axioms SeedEntire.expDiv_zero
#print axioms SeedEntire.center_star
#print axioms SeedEntire.slope_star
#print axioms SeedEntire.expDiv_star
#print axioms SeedEntire.exp_neg_sub
#print axioms SeedEntire.exp_neg_add
#print axioms SeedEntire.mul_expDiv
#print axioms SeedEntire.expDiv_eq_div
#print axioms SeedEntire.center_analyticAt
#print axioms SeedEntire.slope_analyticAt
#print axioms SeedEntire.expDiv_analyticAt
#print axioms SeedEntire.center_differentiableAt
#print axioms SeedEntire.slope_differentiableAt
#print axioms SeedEntire.expDiv_differentiableAt

-- SeedEntireBound
#check @SeedEntire.sinhcRoot_integral
#check @SeedEntire.norm_cosh_le
#check @SeedEntire.norm_coshRoot_sq_le
#check @SeedEntire.norm_sinhcRoot_sq_le
#check @SeedEntire.norm_center_le
#check @SeedEntire.norm_slope_le
#check @SeedEntire.norm_center_slope_of_roots
#check @SeedEntire.norm_expDiv_le
#check @SeedEntire.norm_expDiv_of_re
#check @SeedEntire.norm_expDiv_of_norm
#print axioms SeedEntire.sinhcRoot_integral
#print axioms SeedEntire.norm_cosh_le
#print axioms SeedEntire.norm_coshRoot_sq_le
#print axioms SeedEntire.norm_sinhcRoot_sq_le
#print axioms SeedEntire.norm_center_le
#print axioms SeedEntire.norm_slope_le
#print axioms SeedEntire.norm_center_slope_of_roots
#print axioms SeedEntire.norm_expDiv_le
#print axioms SeedEntire.norm_expDiv_of_re
#print axioms SeedEntire.norm_expDiv_of_norm

-- SeedTrajectory
#check @SeedTrajectory.g_pos
#check @SeedTrajectory.base_pos
#check @SeedTrajectory.base_le
#check @SeedTrajectory.deriv_pos
#check @SeedTrajectory.U_zero
#check @SeedTrajectory.V_zero
#check @SeedTrajectory.U_star
#check @SeedTrajectory.V_star
#check @SeedTrajectory.value_neg
#check @SeedTrajectory.value_eq
#check @SeedTrajectory.value_eq_sqrt
#check @SeedTrajectory.value_norm
#check @SeedTrajectory.V_norm
#check @SeedTrajectory.parameter
#check @SeedTrajectory.primitive_zero
#check @SeedTrajectory.primitive_star
#check @SeedTrajectory.primitive_eq
#check @SeedTrajectory.param_scale
#check @SeedTrajectory.primitive_norm
#print axioms SeedTrajectory.g_pos
#print axioms SeedTrajectory.base_pos
#print axioms SeedTrajectory.base_le
#print axioms SeedTrajectory.deriv_pos
#print axioms SeedTrajectory.U_zero
#print axioms SeedTrajectory.V_zero
#print axioms SeedTrajectory.U_star
#print axioms SeedTrajectory.V_star
#print axioms SeedTrajectory.value_neg
#print axioms SeedTrajectory.value_eq
#print axioms SeedTrajectory.value_eq_sqrt
#print axioms SeedTrajectory.value_norm
#print axioms SeedTrajectory.V_norm
#print axioms SeedTrajectory.parameter
#print axioms SeedTrajectory.primitive_zero
#print axioms SeedTrajectory.primitive_star
#print axioms SeedTrajectory.primitive_eq
#print axioms SeedTrajectory.param_scale
#print axioms SeedTrajectory.primitive_norm

-- SeedPrimitive
#check @SeedTrajectory.regular_open
#check @SeedTrajectory.regular_mk
#check @SeedTrajectory.integrand_diff
#check @SeedTrajectory.integrand_continuous
#check @SeedTrajectory.joint_continuous
#check @SeedTrajectory.integrable
#check @SeedTrajectory.integral_diff
#check @SeedTrajectory.integral_reflect
#check @SeedTrajectory.integral_zero
#check @SeedTrajectory.integral_norm
#check @SeedTrajectory.integral_eq
#print axioms SeedTrajectory.regular_open
#print axioms SeedTrajectory.regular_mk
#print axioms SeedTrajectory.integrand_diff
#print axioms SeedTrajectory.integrand_continuous
#print axioms SeedTrajectory.joint_continuous
#print axioms SeedTrajectory.integrable
#print axioms SeedTrajectory.integral_diff
#print axioms SeedTrajectory.integral_reflect
#print axioms SeedTrajectory.integral_zero
#print axioms SeedTrajectory.integral_norm
#print axioms SeedTrajectory.integral_eq

-- SeedAnalytic
#check @CompactHolder.prodMk
#check @CompactHolder.sub
#check @CompactHolder.lipschitz_on_compact
#check @CompactHolder.holomorphic
#print axioms CompactHolder.prodMk
#print axioms CompactHolder.sub
#print axioms CompactHolder.lipschitz_on_compact
#print axioms CompactHolder.holomorphic

-- SeedOptical
#check @SeedOptical.beta_eq
#check @SeedOptical.beta_upper
#check @SeedOptical.beta_real
#check @SeedOptical.beta_zero
#check @SeedOptical.beta_bound
#check @SeedOptical.kernel_diff
#check @SeedOptical.piece_eq
#check @SeedOptical.piece_off
#check @SeedOptical.piece_star
#check @SeedOptical.off
#check @SeedOptical.log_off
#check @SeedOptical.term_diff
#check @SeedOptical.extension
#check @SeedOptical.term_hermitian
#check @SeedOptical.hermitian
#check @SeedOptical.crossing
#check @SeedOptical.term_limit
#check @SeedOptical.term_holder
#check @SeedOptical.boundary
#print axioms SeedOptical.beta_eq
#print axioms SeedOptical.beta_upper
#print axioms SeedOptical.beta_real
#print axioms SeedOptical.beta_zero
#print axioms SeedOptical.beta_bound
#print axioms SeedOptical.kernel_diff
#print axioms SeedOptical.piece_eq
#print axioms SeedOptical.piece_off
#print axioms SeedOptical.piece_star
#print axioms SeedOptical.off
#print axioms SeedOptical.log_off
#print axioms SeedOptical.term_diff
#print axioms SeedOptical.extension
#print axioms SeedOptical.term_hermitian
#print axioms SeedOptical.hermitian
#print axioms SeedOptical.crossing
#print axioms SeedOptical.term_limit
#print axioms SeedOptical.term_holder
#print axioms SeedOptical.boundary

-- SeedGrowth
#check @SeedOptical.headroom_pos
#check @SeedOptical.powerCost_pos
#check @SeedOptical.absorb_log
#check @SeedOptical.envelope_pos
#check @SeedOptical.coordinate_log
#check @SeedOptical.H_bound
#check @SeedOptical.piece_bound
#check @SeedOptical.term_growth
#check @SeedOptical.growth
#check @SeedOptical.amplitude
#print axioms SeedOptical.headroom_pos
#print axioms SeedOptical.powerCost_pos
#print axioms SeedOptical.absorb_log
#print axioms SeedOptical.envelope_pos
#print axioms SeedOptical.coordinate_log
#print axioms SeedOptical.H_bound
#print axioms SeedOptical.piece_bound
#print axioms SeedOptical.term_growth
#print axioms SeedOptical.growth
#print axioms SeedOptical.amplitude

-- SeedAverage
#check @SeedAverage.parameter_measurable
#check @SeedAverage.ae_mem
#check @SeedAverage.integrable_of_continuousOn
#check @SeedAverage.mean_integrable
#check @SeedAverage.mean
#check @SeedAverage.integrable
#check @SeedAverage.factor
#check @SeedAverage.integral
#check @SeedAverage.integral_zero
#check @SeedAverage.norm_integral_le
#check @SeedAverage.norm_integral_le_div_sq
#print axioms SeedAverage.parameter_measurable
#print axioms SeedAverage.ae_mem
#print axioms SeedAverage.integrable_of_continuousOn
#print axioms SeedAverage.mean_integrable
#print axioms SeedAverage.mean
#print axioms SeedAverage.integrable
#print axioms SeedAverage.factor
#print axioms SeedAverage.integral
#print axioms SeedAverage.integral_zero
#print axioms SeedAverage.norm_integral_le
#print axioms SeedAverage.norm_integral_le_div_sq

-- SeedPhysicalLog
#check @SeedLog.physicalH_eq
#check @SeedLog.physicalh_eq
#check @SeedLog.physicalH_zero
#check @SeedLog.physicalH_continuous
#check @SeedLog.physicalH_continuousOn
#check @SeedLog.L_re_transfer
#check @SeedLog.physical_log_ge
#check @SeedLog.L_re_energy
#check @SeedLog.L_re_eight
#check @SeedLog.physicalH_im
#check @SeedLog.physicalH_phase
#check @SeedLog.two_le_physicalh
#check @SeedLog.physicalh_nonneg
#check @SeedLog.physicalh_le
#check @SeedLog.log_le_physicalh
#check @SeedLog.log_le_physicalH_norm
#check @SeedLog.physicalH_norm_le
#check @SeedLog.exp_physicalh_half_le
#print axioms SeedLog.physicalH_eq
#print axioms SeedLog.physicalh_eq
#print axioms SeedLog.physicalH_zero
#print axioms SeedLog.physicalH_continuous
#print axioms SeedLog.physicalH_continuousOn
#print axioms SeedLog.L_re_transfer
#print axioms SeedLog.physical_log_ge
#print axioms SeedLog.L_re_energy
#print axioms SeedLog.L_re_eight
#print axioms SeedLog.physicalH_im
#print axioms SeedLog.physicalH_phase
#print axioms SeedLog.two_le_physicalh
#print axioms SeedLog.physicalh_nonneg
#print axioms SeedLog.physicalh_le
#print axioms SeedLog.log_le_physicalh
#print axioms SeedLog.log_le_physicalH_norm
#print axioms SeedLog.physicalH_norm_le
#print axioms SeedLog.exp_physicalh_half_le

-- SeedDirectBoundCore
#check @SeedDirect.direct_real
#check @SeedDirect.continuousOn_direct
#check @SeedDirect.beta_le_one
#check @SeedDirect.beta_le_power
#check @SeedDirect.integral_difference
#check @SeedDirect.forwardCost_nonneg
#check @SeedDirect.inverseCost_nonneg
#check @SeedDirect.integral_forward_le
#check @SeedDirect.integral_inverse_le
#print axioms SeedDirect.direct_real
#print axioms SeedDirect.continuousOn_direct
#print axioms SeedDirect.beta_le_one
#print axioms SeedDirect.beta_le_power
#print axioms SeedDirect.integral_difference
#print axioms SeedDirect.forwardCost_nonneg
#print axioms SeedDirect.inverseCost_nonneg
#print axioms SeedDirect.integral_forward_le
#print axioms SeedDirect.integral_inverse_le

-- SeedOpticalLimit
#check @SeedOptical.coefficient_pos
#check @SeedOptical.coefficient_eq
#check @SeedOptical.forward_log_gap
#check @SeedOptical.forward_main
#check @SeedOptical.forward_error
#check @SeedOptical.optical_limit
#print axioms SeedOptical.coefficient_pos
#print axioms SeedOptical.coefficient_eq
#print axioms SeedOptical.forward_log_gap
#print axioms SeedOptical.forward_main
#print axioms SeedOptical.forward_error
#print axioms SeedOptical.optical_limit

-- SeedWitness
#check @SeedWitness.supported
#check @SeedWitness.onset_ge
#check @SeedWitness.analytic
#check @SeedWitness.delayed
#check @SeedWitness.coefficient_value
#check @SeedWitness.positive_limit
#check @SeedWitness.square
#check @SeedWitness.plus_param
#check @SeedWitness.minus_param
#check @SeedWitness.physical_split
#check @SeedWitness.comparison
#check @SeedWitness.exists_of_direct
#print axioms SeedWitness.supported
#print axioms SeedWitness.onset_ge
#print axioms SeedWitness.analytic
#print axioms SeedWitness.delayed
#print axioms SeedWitness.coefficient_value
#print axioms SeedWitness.positive_limit
#print axioms SeedWitness.square
#print axioms SeedWitness.plus_param
#print axioms SeedWitness.minus_param
#print axioms SeedWitness.physical_split
#print axioms SeedWitness.comparison
#print axioms SeedWitness.exists_of_direct

#print SeedWitness.High
#print SeedWitness.onset
#print SeedWitness.pair
#print SeedWitness.trace
#print SeedOptical.banks
#print SeedOptical.term
#print SeedOptical.kernel
#print SeedTrajectory.primitive
#print SeedAverage.ν
#print axioms SeedAverage.probability
#print axioms SeedAverage.unit_probability
