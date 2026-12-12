import Froissart.EllipseDensity
import Froissart.EllipseCorrection
import Froissart.EllipseFilter
import Froissart.EllipseContinuation
import Froissart.EllipseExtension
import Froissart.EllipseDelayed
import Froissart.CompactModel
import Froissart.PhaseBand
import Froissart.ModelExistence
import Froissart.ModelFixed
import Froissart.TrialRealModel
import Froissart.TrialBridge

open Froissart
open ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity

-- EllipseDensity
#check @Reconstruction.bank_mul_id
#check @Reconstruction.twiceBank_mul_id
#check @Reconstruction.Density.norm_transform_zero_le
#check @Reconstruction.twiceBank_add_linear_le
#check @Reconstruction.directPair_bound
#check @Reconstruction.crossedTerm_bound
#check @Reconstruction.localizedRow_compress
#check @Reconstruction.density_compress_crossed
#print Reconstruction.TransferEstimate
#check @Reconstruction.TransferEstimate.localized
#check @Reconstruction.TransferEstimate.crossed
#check @Reconstruction.reconstructionCost_nonneg
#check @Reconstruction.Rows.bankSlice_eq
#check @Reconstruction.Rows.norm_bankSlice_le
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
#check @Scalar.Window.traceDecay_nonneg
#check @Scalar.Window.lips_decay
#check @Scalar.Window.norm_trace_slice_le
#check @Scalar.Window.contourMass_trace_le
#check @Reconstruction.correctionCost_nonneg
#check @Reconstruction.Rows.correction_mass
#check @Reconstruction.Rows.correction_contourMass
#check @Reconstruction.Rows.correction_mass_of_profile
#check @Reconstruction.Rows.norm_reconstructedBanks_le
#check @Reconstruction.compactMaximum_nonneg
#check @Reconstruction.Rows.correction_maximum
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

-- EllipseFilter
#check @Rate.LightFamily.transferEstimate
#check @Reconstruction.Rows.matched_mass
#check @Reconstruction.filterMassCost_nonneg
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

-- EllipseContinuation
#check @legendreC_ofReal
#check @legendreC_zero
#check @legendreC_one
#check @legendreC_recurrence
#check @one_le_legendre
#check @exists_joukowski_root
#check @norm_legendreC_le_root
#check @norm_legendreC_le
#check @ellipseCost_pos
#check @exists_ellipsePath_of_exterior
#check @norm_neumannQ_exterior
#check @neumannQ_christoffel
#check @ellipseRadius_sub_le
#check @heine_tail_bound
#check @heine_uniform
#check @continuousOn_neumannQ
#check @analyticLegendreCoefficient_eq_contour
#check @tendstoUniformlyOn_analyticLegendre_expansion
#check @ellipseRadius_ofReal_ge
#check @analyticLegendre_continuation
#check @analyticLegendreCoefficient_trace
#check @absorptive_continuation
#check @ellipse_sum_ellipseScale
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
#check @isOpen_transferStrip
#check @isOpen_upperStrip
#check @domain_subset_delayed
#check @upperStrip_subset_delayed
#print UpperExtension
#check @UpperExtension.of_delayed
#check @UpperExtension.of_same
#check @mem_closure_approachSet_above
#check @UpperExtension.closure_limit
#check @UpperExtension.raisedEnergy_re
#check @UpperExtension.raisedEnergy_im
#check @UpperExtension.raised_mem
#check @UpperExtension.bank_eq
#check @UpperExtension.limit
#check @UpperExtension.local_bound
#check @UpperExtension.joint
#check @UpperExtension.pointwise
#check @UpperExtension.locally_uniform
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
#check @bank_star_real
#check @bank_swap_st
#check @UpperExtension.lower_eq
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

-- CompactModel
#check @Model.Input.im_transfer
#check @Model.Input.im_transfer_bound
#check @Model.Input.im_transfer_light
#check @Model.Input.high_nonneg
#check @Model.Input.signed
#check @Model.Input.contour
#print Model.Controlled
#check @Model.budget_nonneg
#check @Model.Controlled.input
#check @Model.Controlled.contour
#check @Model.Controlled.mass
#check @Model.Controlled.bound
#check @Model.Controlled.physical
#check @Model.Controlled.double
#check @Model.signedCost_nonneg
#check @Model.Controlled.signed
#print axioms Model.Input.im_transfer
#print axioms Model.Input.im_transfer_bound
#print axioms Model.Input.im_transfer_light
#print axioms Model.Input.high_nonneg
#print axioms Model.Input.signed
#print axioms Model.Input.contour
#print axioms Model.budget_nonneg
#print axioms Model.Controlled.input
#print axioms Model.Controlled.contour
#print axioms Model.Controlled.mass
#print axioms Model.Controlled.bound
#print axioms Model.Controlled.physical
#print axioms Model.Controlled.double
#print axioms Model.signedCost_nonneg
#print axioms Model.Controlled.signed

-- PhaseBand
#check @SeedInput.wave_nonneg
#check @continuousOn_jump_left
#check @SeedInput.feedback
#check @SeedInput.feedback_nonneg
#check @SeedInput.compact_forward
#check @Model.Input.low_sign
#check @Model.Input.no_double
#check @Model.scalar_im_of_defect
#check @Model.high_jump
#check @Model.high_forward
#check @Model.Controlled.phase
#check @Model.phase_interval
#check @Profile.upperSigns
#print axioms SeedInput.wave_nonneg
#print axioms continuousOn_jump_left
#print axioms SeedInput.feedback
#print axioms SeedInput.feedback_nonneg
#print axioms SeedInput.compact_forward
#print axioms Model.Input.low_sign
#print axioms Model.Input.no_double
#print axioms Model.scalar_im_of_defect
#print axioms Model.high_jump
#print axioms Model.high_forward
#print axioms Model.Controlled.phase
#print axioms Model.phase_interval
#print axioms Profile.upperSigns

-- ModelExistence
#print Model.Seed
#print Model.Equations
#check @Model.Equations.coupled
#check @Model.Equations.scalar_elastic
#check @Model.small_interval
#check @Model.Seed.early_band
#check @Model.Seed.late_band
#check @Model.exists_of_spectra
#print axioms Model.Equations.coupled
#print axioms Model.Equations.scalar_elastic
#print axioms Model.small_interval
#print axioms Model.Seed.early_band
#print axioms Model.Seed.late_band
#print axioms Model.exists_of_spectra

-- ModelFixed
#print Model.Trial
#check @Model.liftSize_nonneg
#check @Model.coreSize_nonneg
#check @Model.Trial.control
#check @Model.Trial.defect
#check @Model.exists_of_trials
#print axioms Model.liftSize_nonneg
#print axioms Model.coreSize_nonneg
#print axioms Model.Trial.control
#print axioms Model.Trial.defect
#print axioms Model.exists_of_trials

-- TrialRealModel
#check @TrialReal.trialLip_nonneg
#check @TrialReal.trialLip_le
#check @TrialReal.trialCost_nonneg
#check @TrialReal.trial_bound
#check @TrialReal.trial_lip
#check @TrialReal.trial_lip_common
#check @TrialReal.trial_wave
#check @Model.trialRealSize_nonneg
#check @Model.trialRealCost_nonneg
#check @Model.trialReal_correction
#check @Model.trialReal_norm
#check @Model.trialReal_bound
#check @Model.trialReal_lip
#check @Model.trialReal_wave_re
#check @Model.trialReal_background
#print axioms TrialReal.trialLip_nonneg
#print axioms TrialReal.trialLip_le
#print axioms TrialReal.trialCost_nonneg
#print axioms TrialReal.trial_bound
#print axioms TrialReal.trial_lip
#print axioms TrialReal.trial_lip_common
#print axioms TrialReal.trial_wave
#print axioms Model.trialRealSize_nonneg
#print axioms Model.trialRealCost_nonneg
#print axioms Model.trialReal_correction
#print axioms Model.trialReal_norm
#print axioms Model.trialReal_bound
#print axioms Model.trialReal_lip
#print axioms Model.trialReal_wave_re
#print axioms Model.trialReal_background

-- TrialBridge
#print Model.SeedRegular
#check @Model.SeedRegular.radius_pos
#check @Model.SeedRegular.le_radius
#check @Model.SeedRegular.cost_pos
#check @Model.SeedRegular.reserve_smul
#check @Model.SeedRegular.scaled_norm
#check @Model.exists_of_seed_with_kernel
#check @Model.exists_of_seed
#print axioms Model.SeedRegular.radius_pos
#print axioms Model.SeedRegular.le_radius
#print axioms Model.SeedRegular.cost_pos
#print axioms Model.SeedRegular.reserve_smul
#print axioms Model.SeedRegular.scaled_norm
#print axioms Model.exists_of_seed_with_kernel
#print axioms Model.exists_of_seed

#print Froissart.Amplitude
#print Froissart.AnalyticBlock
#print Froissart.SeedInput
#print Froissart.Model.order
#print Froissart.Profile.Identifies
#print Froissart.Profile.Input
#print Froissart.Profile.lift
#print Froissart.Profile.weight
#print Froissart.Scalar.Window.standard
#print Froissart.Scalar.phaseSq
#print ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.Admissible
#print ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.HasBankValues
#check @Froissart.Model.exists_of_seed
#print axioms Froissart.Model.exists_of_seed
