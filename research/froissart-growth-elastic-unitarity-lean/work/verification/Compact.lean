import Froissart.Compact
import Froissart.Signed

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

#print axioms Froissart.scaled_qLeg_lower
#print axioms Froissart.resolvent_pair
#print axioms Froissart.light_resolvent_lower
#print axioms Froissart.Rate.compact_pair
#print axioms Froissart.Rate.tail_projection_self
#print axioms Froissart.Rate.compact_kernel
#print axioms Froissart.Rate.compact_tail
#print axioms Froissart.Rate.compact_row
#print axioms Froissart.Rate.compact_α_gap
#print axioms Froissart.Rate.compact_comparison
#print axioms Froissart.Rate.partialWave_im_compact
#print axioms Froissart.Rate.compact_quarter

#check @Froissart.Rate.compact_kernel
#check @Froissart.Rate.compact_tail
#check @Froissart.Rate.compact_row
#check @Froissart.Rate.compact_comparison
#check @Froissart.Rate.partialWave_im_compact
#check @Froissart.Rate.compact_quarter

#print Early
#print Late
#print SpinCost
#check @compact_double
#print axioms compact_double
#check @compact_heavy
#print axioms compact_heavy
#check @signed_cost
#print axioms signed_cost
#check @Early.bound
#print axioms Early.bound
#check @seed_min
#print axioms seed_min
#check @Late.bound
#print axioms Late.bound
#check @compact_of_bands
#print axioms compact_of_bands
#check @exists_of_bands
#print axioms exists_of_bands
#check @weightQ_strip
#print axioms weightQ_strip
#check @weightQ_exponential
#print axioms weightQ_exponential
#check @signed_transfer_bound
#print axioms signed_transfer_bound
