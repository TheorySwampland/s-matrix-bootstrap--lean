import Froissart.EllipseFilter
import Froissart.EllipseDelayed
import Froissart.EllipseExample

open Froissart
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

-- EllipseIntegrated
#check @norm_ellipseTransfer_sin
#check @deriv_ellipseTransfer_sq
#check @integral_ellipseWeight_two
#check @integral_ellipseWeight_one
#check @contourMass_le_localized
#check @partialWave_le_of_mass
#check @partialWave_le_localized
#check @Cauchy.Regular.bank_decay
#check @partialWave_le_ellipseMaximum
#check @partialWave_le_ellipseCompact
#print axioms norm_ellipsePath_sub
#print axioms norm_ellipsePath_add
#print axioms norm_transferOfCos
#print axioms norm_ellipseTransfer
#print axioms norm_ellipseTransfer_sin
#print axioms norm_crossed_ellipseTransfer
#print axioms deriv_ellipseTransfer_sq
#print axioms norm_deriv_ellipseTransfer_sq
#print axioms ellipseTransfer_bounds
#print axioms continuous_ellipseWeight
#print axioms ellipseWeight_reflect
#print axioms ellipseWeight_periodic
#print axioms ellipseWeight_shift
#print axioms integral_ellipseWeight_twice
#print axioms integral_ellipseWeight_shift
#print axioms ellipseWeight_half_bound
#print axioms integral_ellipseWeight_two
#print axioms integral_ellipseWeight_one
#print axioms pairedWeight_eq
#print axioms continuous_pairedWeight
#print axioms integral_pairedWeight
#print axioms integral_localization
#print axioms contourMass_le_localized
#print axioms partialWave_le_of_mass
#print axioms partialWave_le_localized
#print axioms Cauchy.Regular.bank_decay
#print axioms norm_channelBanks_le
#print axioms contourMass_channelBanks_le
#print axioms contourMass_le_maximum
#print axioms partialWave_le_ellipseMaximum
#print axioms partialWave_le_ellipseCompact

-- EllipseDensity
#check @Reconstruction.twiceBank_mul_id
#check @Reconstruction.directPair_bound
#check @Reconstruction.crossedTerm_bound
#check @Reconstruction.localizedRow_compress
#check @Reconstruction.density_compress_crossed
#check @Reconstruction.TransferEstimate.localized
#check @Reconstruction.TransferEstimate.crossed
#check @Reconstruction.Rows.norm_ellipse_le
#check @Reconstruction.Rows.contourMass_le
#print axioms Reconstruction.bank_mul_id
#print axioms Reconstruction.twiceBank_mul_id
#print axioms Reconstruction.Density.norm_transform_zero_le
#print axioms Reconstruction.twiceBank_add_linear_le
#print axioms Reconstruction.directPair_bound
#print axioms Reconstruction.crossedTerm_bound
#print axioms Reconstruction.localizedRow_compress
#print axioms Reconstruction.density_compress_crossed
#print axioms Reconstruction.TransferEstimate.localized
#print axioms Reconstruction.TransferEstimate.crossed
#print axioms Reconstruction.reconstructionCost_nonneg
#print axioms Reconstruction.Rows.bankSlice_eq
#print axioms Reconstruction.Rows.norm_bankSlice_le
#print axioms Reconstruction.Rows.norm_ellipse_le
#print axioms Reconstruction.Rows.contourMass_le

-- EllipseCorrection
#check @Reconstruction.Rows.correction_contourMass
#check @Reconstruction.Rows.correction_mass_of_profile
#check @Reconstruction.Rows.correction_compact
#print axioms Scalar.Window.traceDecay_nonneg
#print axioms Scalar.Window.lips_decay
#print axioms Scalar.Window.norm_trace_slice_le
#print axioms Scalar.Window.contourMass_trace_le
#print axioms Reconstruction.correctionCost_nonneg
#print axioms Reconstruction.Rows.correction_mass
#print axioms Reconstruction.Rows.correction_contourMass
#print axioms Reconstruction.Rows.correction_mass_of_profile
#print axioms Reconstruction.Rows.norm_reconstructedBanks_le
#print axioms Reconstruction.compactMaximum_nonneg
#print axioms Reconstruction.Rows.correction_maximum
#print axioms Reconstruction.Rows.correction_compact

-- EllipseContinuation
#check @norm_legendreC_le
#check @norm_neumannQ_exterior
#check @neumannQ_christoffel
#check @heine_tail_bound
#check @heine_uniform
#check @tendstoUniformlyOn_analyticLegendre_expansion
#check @analyticLegendre_continuation
#check @analyticLegendreCoefficient_trace
#check @absorptive_transfer
#check @upperTrace_im_continuation
#check @admissible_continuation_floor
#print axioms legendreC_ofReal
#print axioms legendreC_zero
#print axioms legendreC_one
#print axioms legendreC_recurrence
#print axioms one_le_legendre
#print axioms exists_joukowski_root
#print axioms norm_legendreC_le_root
#print axioms norm_legendreC_le
#print axioms ellipseCost_pos
#print axioms exists_ellipsePath_of_exterior
#print axioms norm_neumannQ_exterior
#print axioms neumannQ_christoffel
#print axioms ellipseRadius_sub_le
#print axioms heine_tail_bound
#print axioms heine_uniform
#print axioms continuousOn_neumannQ
#print axioms analyticLegendreCoefficient_eq_contour
#print axioms tendstoUniformlyOn_analyticLegendre_expansion
#print axioms ellipseRadius_ofReal_ge
#print axioms analyticLegendre_continuation
#print axioms analyticLegendreCoefficient_trace
#print axioms absorptive_continuation
#print axioms ellipse_sum_ellipseScale
#print axioms absorptive_transfer
#print axioms upperTrace_im_continuation
#print axioms admissible_continuation_floor

-- EllipseExtension
#check @mem_closure_approachSet_above
#check @UpperExtension.closure_limit
#check @UpperExtension.bank_eq
#check @UpperExtension.limit
#check @UpperExtension.local_bound
#check @UpperExtension.analytic
#check @UpperExtension.compact_bound
#print axioms isOpen_transferStrip
#print axioms isOpen_upperStrip
#print axioms domain_subset_delayed
#print axioms upperStrip_subset_delayed
#print axioms UpperExtension.of_delayed
#print axioms UpperExtension.of_same
#print axioms mem_closure_approachSet_above
#print axioms UpperExtension.closure_limit
#print axioms UpperExtension.raisedEnergy_re
#print axioms UpperExtension.raisedEnergy_im
#print axioms UpperExtension.raised_mem
#print axioms UpperExtension.bank_eq
#print axioms UpperExtension.limit
#print axioms UpperExtension.local_bound
#print axioms UpperExtension.joint
#print axioms UpperExtension.pointwise
#print axioms UpperExtension.locally_uniform
#print axioms UpperExtension.analytic
#print axioms UpperExtension.compact_bound

-- EllipseDelayed
#check @UpperExtension.crossed_tJump
#check @UpperExtension.stJump_zero
#check @UpperExtension.forward_le
#check @UpperExtension.light_strip
#print axioms bank_star_real
#print axioms bank_swap_st
#print axioms UpperExtension.lower_eq
#print axioms UpperExtension.crossed_tJump
#print axioms UpperExtension.stJump_zero
#print axioms UpperExtension.forward_le
#print axioms UpperExtension.light_strip

-- EllipseExample
#check @original_domain_no_delayed_extension
#print axioms original_domain_no_delayed_extension

-- EllipseFilter
#check @Reconstruction.Rows.matched_mass
#check @Reconstruction.Rows.deweighted_mass
#check @Reconstruction.Rows.deweighted_wave
#check @Reconstruction.Family.filtered_mass
#check @Reconstruction.Family.filtered_wave
#check @Reconstruction.Family.filtered_compact
#print axioms Rate.LightFamily.transferEstimate
#print axioms Reconstruction.Rows.matched_mass
#print axioms Reconstruction.filterMassCost_nonneg
#print axioms Reconstruction.Rows.deweighted_mass
#print axioms Reconstruction.Rows.deweighted_wave
#print axioms Reconstruction.Family.filtered_mass
#print axioms Reconstruction.Family.filtered_wave
#print axioms Reconstruction.Family.filtered_compact
