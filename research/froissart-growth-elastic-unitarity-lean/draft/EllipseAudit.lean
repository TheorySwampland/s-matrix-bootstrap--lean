import Froissart.EllipseBound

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
