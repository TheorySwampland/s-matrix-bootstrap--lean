import Froissart.BoundaryDensity
import Froissart.BoundaryFloor
import Froissart.BoundaryLift
import Froissart.BoundaryPair
import Froissart.BoundaryParametric
import Froissart.CauchyBank
import Froissart.CauchyJump
import Froissart.EllipseBound
import Froissart.EllipseKernel
import Froissart.EllipseWave
import Froissart.Landau
import Froissart.Odd
import Froissart.Orthogonal
import Froissart.Projection
import Froissart.RateClosure
import Froissart.RateFactor
import Froissart.RateFilter
import Froissart.RateFixed
import Froissart.RateMargin
import Froissart.RatePair
import Froissart.RatePositive
import Froissart.Resolvent
import Froissart.ScalarHolder
import Froissart.Wave

section

-- Wave and kernel
open Froissart
#check @common_approach_path
#print axioms common_approach_path
#print axioms approach_neBot
#print axioms bank_unique
#print axioms upperTrace_crossing
#check @partialWave_odd
#print axioms partialWave_odd
#check @partialWave_threshold
#print axioms partialWave_threshold
#print axioms continuousOn_partialWave
#print axioms SlitBlock.channelSumBlock
#print axioms SlitBlock.channelProductBlock
#print axioms channelSum_crossing
#print axioms channelProduct_crossing
#check @analyticOnNhd_bankSlice
#print axioms analyticOnNhd_bankSlice
#print axioms tendsto_bankSlice_transfer
#check @partialWave_eq_ellipseIntegral
#print axioms partialWave_eq_ellipseIntegral
#print axioms neumannQ_mul_poly_of_orthogonal
#print axioms abs_legendre_le_one
#print axioms integral_mul_legendre_zero_complex
#print axioms integral_mul_legendre_zero
#print axioms TauCeti.legP_mul_legP
#print axioms TauCeti.shiftedLegendre_eval₂_succ_succ
#print axioms Complex.norm_legP_le_one
#print axioms Rate.approx_positive
#print axioms Rate.pair_tendsto
#check @Rate.uniform_fixed
#print axioms Rate.uniform_fixed
#print axioms Rate.gap

end

section

-- Heine normalization
#print axioms Complex.integrableOn_legendreQ_integrand
#print axioms Complex.add_one_mul_legendreQ_add_one
#print axioms Complex.legendreQ_zero
#print axioms Complex.legendreQ_one
#print axioms Froissart.qLeg_mul_rapidity
#print axioms Froissart.integrableOn_qLeg_rapidity
#print axioms Froissart.qLeg_recurrence
#print axioms Froissart.neumannQ_neg
#check @Froissart.qLeg_mul_rapidity

end

section

-- Product
#print axioms Froissart.qLeg_mul
#print axioms Froissart.integrableOn_qLeg_landau
#check @Froissart.qLeg_mul
#check @Froissart.integrableOn_qLeg_landau

end

section

-- EllipseAudit
open Froissart
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

-- Ellipse
#check @cauchy_integral_ellipse
#print axioms ellipsePath_cosh
#print axioms ellipsePath_re
#print axioms ellipsePath_im
#print axioms ellipseRadius_joukowski
#print axioms ellipseRadius_ellipsePath
#print axioms ellipseRadius_ofReal
#print axioms ellipse_sum_lt
#print axioms ellipse_sum_le
#print axioms ellipse_sum_gt_two
#print axioms ellipsePath_ne
#print axioms ellipsePath_ne_ofReal
#print axioms deriv_ellipsePath
#print axioms continuous_ellipsePath
#print axioms continuous_deriv_ellipsePath
#print axioms integral_ellipse_eq_zero
#print axioms exists_ellipse_roots
#print axioms integral_ellipse_inv
#print axioms cauchy_integral_ellipse

-- EllipseBank
#check @analyticOnNhd_bankSlice
#check @tendsto_bankSlice_transfer
#check @bank_poly_bound
#print axioms isOpen_transferDomain
#print axioms continuous_bankEnergy
#print axioms bankEnergy_zero
#print axioms bankEnergy_mem
#print axioms eventually_bankPoint_mem
#print axioms tendsto_bankSlice_joint
#print axioms tendsto_bankSlice
#print axioms tendstoLocallyUniformlyOn_bankSlice
#print axioms analyticOnNhd_bankSlice
#print axioms tendsto_bankSlice_transfer
#print axioms bank_le_of_continuous_bound
#print axioms bank_poly_bound

-- EllipseProjection
#check @ellipseProjection
#print axioms ellipseProjection

-- EllipseWave
#check @partialWave_eq_ellipseIntegral
#print axioms transferOfCos_real
#print axioms transferOfCos_re
#print axioms transferOfCos_neg
#print axioms one_lt_ellipseScale
#print axioms ellipseVertex_ellipseScale
#print axioms deriv_ellipseTransfer
#print axioms ellipseVertex_bound
#print axioms mapsTo_transferOfCos
#print axioms analyticOnNhd_bankSlice_ellipse
#print axioms partialWave_eq_ellipseProjection
#print axioms partialWave_eq_ellipseIntegral

-- EllipseKernel
#print axioms ellipse_clearance
#print axioms integral_inv_clearance
#print axioms norm_half_cauchy_le
#print axioms neumannQ_mul_poly_of_orthogonal
#print axioms norm_chebyshev_real_le_one
#print axioms exp_le_norm_chebyshev_ellipse

-- EllipseBound
#check @neumannQ_mul_poly
#check @norm_neumannQ_ellipse
#check @partialWave_le_integrated
#print axioms neumannQ_mul_poly
#print axioms norm_neumannQ_ellipse
#print axioms norm_neumannQ_transfer
#print axioms contourMass_nonneg
#print axioms continuous_bank_ellipse
#print axioms continuous_deriv_ellipseTransfer
#print axioms partialWave_le_contourMass
#print axioms partialWave_le_integrated

end

section

-- CauchyCheck
open Froissart.Cauchy
#print Regular
#check @integral_kernel_sub
#check @hasDerivAt_transform
#check @transform_holder
#check @Regular.limit
#check @Regular.bank_holder
#check @Regular.map_bank
#check @Regular.poisson_error
#check @Regular.bank_jump
#check @Regular.bank_im
#print axioms integral_kernel_sub
#print axioms hasDerivAt_transform
#print axioms differentiableAt_transform
#print axioms integrable_envelope
#print axioms transform_holder
#print axioms transform_bound
#print axioms holder_extendFrom_closure
#print axioms bank_off
#print axioms Regular.limit
#print axioms Regular.bank_holder
#print axioms Regular.bank_bound
#print axioms Regular.bank_add
#print axioms Regular.bank_smul
#print axioms Regular.map_bank
#print axioms Regular.poisson_error
#print axioms Regular.bank_jump
#print axioms transform_star
#print axioms Regular.bank_star
#print axioms Regular.bank_im

end

section

-- RateProjectionCheck
#print axioms TauCeti.legP_mul_legP
#print axioms Froissart.Rate.legendre_product
#print axioms Froissart.Rate.hasDerivAt_legendre_one
#print axioms Froissart.Rate.markov_lower
#print axioms Froissart.Rate.approx_uniform
#print axioms Froissart.Rate.approx_pow_deriv
#print axioms Froissart.Rate.approx_positive
#print axioms Froissart.Rate.pair_tendsto
#print axioms Froissart.Rate.PosLimit.geom
#print axioms Froissart.Rate.tail_factor
#print axioms Froissart.Rate.moment_lower
#print axioms Froissart.Rate.resolvent_lower
#print axioms Froissart.Rate.tail_projection_nonneg
#print axioms Froissart.Rate.tail_projection_lower
#print axioms Froissart.Rate.rowProjection_eq
#print axioms Froissart.Rate.rowProjection_nonneg
#print axioms Froissart.Rate.rowProjection_lower
#print axioms Froissart.Rate.partialWave_im_row
#print axioms Froissart.Rate.partialWave_im_lower
#print axioms Froissart.Rate.uniform_row

#check @Froissart.Rate.moment_lower
#check @Froissart.Rate.resolvent_lower
#check @Froissart.Rate.tail_factor
#check @Froissart.Rate.tail_projection_nonneg
#check @Froissart.Rate.rowProjection_lower
#check @Froissart.Rate.partialWave_im_row
#check @Froissart.Rate.partialWave_im_lower
#check @Froissart.Rate.uniform_row

end

section

-- ScalarCheck
open Froissart Froissart.Scalar
#check @Scalar.exists_unique
#check @Scalar.solve_sub_le
#check @Scalar.exists_lift
#check @Scalar.lift_sub_le_of_le
#check @Scalar.lift_defect
#print axioms PaperLib.LipschitzSum.instCompleteSpace
#print axioms PaperLib.LipschitzSum.instNormedCommRing
#print axioms PaperLib.LipschitzSum.instNormedAlgebra
#print axioms BoundedHolder.mixed_increment
#print axioms Scalar.weight_norm_le
#print axioms Scalar.threshold_pos
#print axioms Scalar.exists_unique
#print axioms Scalar.solve_sub_le
#print axioms Scalar.tendsto_solve
#print axioms Scalar.exists_lift
#print axioms Scalar.lift_norm_le
#print axioms Scalar.lift_sub_le_of_le
#print axioms Scalar.solve_nonneg
#print axioms Scalar.defect
#print axioms Scalar.lift_defect

end

section

-- Reciprocal energy
open Froissart.Reconstruction

#check @Density.bank_zero
#check @Density.norm_twiceBank_le
#check @TailEstimate.density
#check @Rows.reconstruct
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

end

section

-- Product, projection and conditional existence
open Froissart

#print AnalyticBlock
#print Amplitude
#print SeedInput
#print LowInput
#print Inversion
#print difference
#print CompactInput
#print TailInput
#print ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.Admissible
#check @legendre_recurrence
#print axioms legendre_recurrence
#check @qLeg_eq_integral
#print axioms qLeg_eq_integral
#check @legendre_step
#print axioms legendre_step
#check @qLeg_lower
#print axioms qLeg_lower
#check @scaled_qLeg_lower
#print axioms scaled_qLeg_lower
#check @qLeg_light_lower
#print axioms qLeg_light_lower
#check @resolvent_pair
#print axioms resolvent_pair
#check @light_resolvent_lower
#print axioms light_resolvent_lower
#check @Amplitude.admissible
#print axioms Amplitude.admissible
#check @partialWave_scale_add
#print axioms partialWave_scale_add
#check @forward_limit_of_mass
#print axioms forward_limit_of_mass
#check @weightQ_mul
#print axioms weightQ_mul
#check @weightQ_exchange
#print axioms weightQ_exchange
#check @quadratic_projection
#print axioms quadratic_projection
#check @quadratic_vanish
#print axioms quadratic_vanish
#check @integrable_transferJump
#print axioms integrable_transferJump
#check @higher_defect
#print axioms higher_defect
#check @higher_elastic
#print axioms higher_elastic
#check @higher_disk
#print axioms higher_disk
#check @LowInput.low_waves
#print axioms LowInput.low_waves
#check @large_energy
#print axioms large_energy
#check @eventually_admissible
#print axioms eventually_admissible
#check @exists_of_estimates
#print axioms exists_of_estimates

end
