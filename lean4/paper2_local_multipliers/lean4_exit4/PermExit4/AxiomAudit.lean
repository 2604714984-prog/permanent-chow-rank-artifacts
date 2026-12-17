module
import PermExit4

-- Public statement checks.
#check PermExit4.affine_iff
#check PermExit4.balanced_mem
#check PermExit4.constant_multiplier
#check PermExit4.repeated_pool
#check PermExit4.sampling_mass
#check PermExit4.middle_exact
#check PermExit4.short_normal_form
#check PermExit4.central_dimension
#check PermExit4.short_defect
#check PermExit4.one_block
#check PermExit4.empty_blocks
#check PermExit4.rank_and_moments
#check PermExit4.ordered_measure
#check PermExit4.open_witness
#check PermExit4.same_measure
#check PermExit4.local_barrier
#check PermExit4.pure_twice
#check PermExit4.pure_chow
#check PermExit4.ordinary_permanent
#check PermExit4.weighted_permanent
#check PermExit4.general_ordinary
#check PermExit4.general_weighted
#check PermExit4.seed_lower
#check PermExit4.strict_separation
#check PermExit4.exact_minor
#check PermExit4.exact_sharp
#check PermExit4.pure_homogeneous
#check PermExit4.variety_barrier
#check PermExit4.repeated_normalized
#check PermExit4.short_direct_sum
#check PermExit4.scalar_kernel_gap
#check PermExit4.physical_separation
#check PermExit4.dense_support
#check PermExit4.dense_separation
#check PermExit4.row_only_refutation

-- Source declarations in file order.
#print axioms PermExit4.liftPoint
#print axioms PermExit4.hull
#print axioms PermExit4.residual
#print axioms PermExit4.affine_iff
#print axioms PermExit4.separator
#print axioms PermExit4.constant_multiplier
#print axioms PermExit4.Away
#print axioms PermExit4.Balanced
#print axioms PermExit4.balanced_integral
#print axioms PermExit4.balanced_mem
#print axioms PermExit4.affine_failure
#print axioms PermExit4.moment
#print axioms PermExit4.moment_step
#print axioms PermExit4.blockMass
#print axioms PermExit4.productFunctional
#print axioms PermExit4.mass_one
#print axioms PermExit4.new_label
#print axioms PermExit4.block_moments
#print axioms PermExit4.equation
#print axioms PermExit4.eq_apply
#print axioms PermExit4.eq_low
#print axioms PermExit4.eq_comm
#print axioms PermExit4.Ops
#print axioms PermExit4.dOne
#print axioms PermExit4.dOne_apply
#print axioms PermExit4.pairRel
#print axioms PermExit4.dOne_single
#print axioms PermExit4.boundaries
#print axioms PermExit4.dOne_dTwo
#print axioms PermExit4.repeatOps
#print axioms PermExit4.block_low
#print axioms PermExit4.block_comm
#print axioms PermExit4.eliminate
#print axioms PermExit4.sum_single
#print axioms PermExit4.exact_long
#print axioms PermExit4.central
#print axioms PermExit4.centers
#print axioms PermExit4.central_iff
#print axioms PermExit4.central_cycle
#print axioms PermExit4.boundary_level
#print axioms PermExit4.short_normal_form
#print axioms PermExit4.Slots
#print axioms PermExit4.form
#print axioms PermExit4.ordinary
#print axioms PermExit4.weighted
#print axioms PermExit4.slotRing
#print axioms PermExit4.weightRing
#print axioms PermExit4.word
#print axioms PermExit4.expand_ordinary
#print axioms PermExit4.reg_prod
#print axioms PermExit4.ordinary_regular
#print axioms PermExit4.weighted_regular
#print axioms PermExit4.slot_domain
#print axioms PermExit4.weight_domain
#print axioms PermExit4.finite_expansion
#print axioms PermExit4.ordinary_finite
#print axioms PermExit4.weighted_finite
#print axioms PermExit4.linearForms
#print axioms PermExit4.image_products
#print axioms PermExit4.word_product
#print axioms PermExit4.permanent
#print axioms PermExit4.permanent_generated
#print axioms PermExit4.seed_lower
#print axioms PermExit4.anchor
#print axioms PermExit4.strict_separation
#print axioms PermExit4.ordinary_affine
#print axioms PermExit4.lifted_generated
#print axioms PermExit4.pure_chow
#print axioms PermExit4.StrongBarrier
#print axioms PermExit4.strong_chow
#print axioms PermExit4.ordinary_permanent
#print axioms PermExit4.weighted_permanent
#print axioms PermExit4.cubeEquiv
#print axioms PermExit4.cube_coordinate
#print axioms PermExit4.filtered_codomain
#print axioms PermExit4.WedgePair
#print axioms PermExit4.pairMap
#print axioms PermExit4.dTwo
#print axioms PermExit4.dTwo_image
#print axioms PermExit4.complex_zero
#print axioms PermExit4.middle_exact
#print axioms PermExit4.axisRing
#print axioms PermExit4.axis_domain
#print axioms PermExit4.line
#print axioms PermExit4.laurent
#print axioms PermExit4.line_coord
#print axioms PermExit4.unit_coord
#print axioms PermExit4.inv_coord
#print axioms PermExit4.line_domain
#print axioms PermExit4.laurent_domain
#print axioms PermExit4.point_nonzero
#print axioms PermExit4.meet_one
#print axioms PermExit4.domain_of_meet
#print axioms PermExit4.power_domain
#print axioms PermExit4.productRing
#print axioms PermExit4.product_domain
#print axioms PermExit4.extend_identity
#print axioms PermExit4.contraction_order
#print axioms PermExit4.repeated_zero
#print axioms PermExit4.pair_zero
#print axioms PermExit4.triple_contraction
#print axioms PermExit4.full_read
#print axioms PermExit4.integer_fiber
#print axioms PermExit4.polynomials
#print axioms PermExit4.poly_mul
#print axioms PermExit4.poly_mono
#print axioms PermExit4.poly_const
#print axioms PermExit4.poly_zero
#print axioms PermExit4.poly_translate
#print axioms PermExit4.poly_delta
#print axioms PermExit4.poly_pull
#print axioms PermExit4.split_zero
#print axioms PermExit4.double_split
#print axioms PermExit4.pure_twice
#print axioms PermExit4.coeff_distinct
#print axioms PermExit4.denseSlots
#print axioms PermExit4.denseConstant
#print axioms PermExit4.dense_constant_pos
#print axioms PermExit4.dense_coefficient
#print axioms PermExit4.dense_support
#print axioms PermExit4.row_only_refutation
#print axioms PermExit4.dense_independent
#print axioms PermExit4.dense_separation
#print axioms PermExit4.other
#print axioms PermExit4.other_map
#print axioms PermExit4.other_level
#print axioms PermExit4.other_down
#print axioms PermExit4.other_up
#print axioms PermExit4.high_zero
#print axioms PermExit4.other_high
#print axioms PermExit4.cancel_nat
#print axioms PermExit4.descend
#print axioms PermExit4.raise_cancel
#print axioms PermExit4.other_mono
#print axioms PermExit4.sum_level
#print axioms PermExit4.divide_below
#print axioms PermExit4.divide_long
#print axioms PermExit4.raise_injective
#print axioms PermExit4.zero_boundary
#print axioms PermExit4.empty_blocks
#print axioms PermExit4.one_block
#print axioms PermExit4.short_defect
#print axioms PermExit4.two_colors
#print axioms PermExit4.line_degree
#print axioms PermExit4.exact_on_line
#print axioms PermExit4.exact_minor
#print axioms PermExit4.exact_sharp
#print axioms PermExit4.short_direct_sum
#print axioms PermExit4.scalar_kernel_gap
#print axioms PermExit4.repeated_normalized
#print axioms PermExit4.factor_monomial
#print axioms PermExit4.homogeneous_generated
#print axioms PermExit4.pure_homogeneous
#print axioms PermExit4.inc_dec_ne
#print axioms PermExit4.ladder_word
#print axioms PermExit4.ladder
#print axioms PermExit4.down_level
#print axioms PermExit4.down_zero
#print axioms PermExit4.block_word
#print axioms PermExit4.block_level
#print axioms PermExit4.level_up
#print axioms PermExit4.level_block
#print axioms PermExit4.comm_block
#print axioms PermExit4.level_comm
#print axioms PermExit4.down_comm
#print axioms PermExit4.up_comm
#print axioms PermExit4.level_idem
#print axioms PermExit4.level_low
#print axioms PermExit4.tier
#print axioms PermExit4.tier_iff
#print axioms PermExit4.tier_support
#print axioms PermExit4.tier_rank
#print axioms PermExit4.raiseTier
#print axioms PermExit4.lowerTier
#print axioms PermExit4.upper_inj
#print axioms PermExit4.onto_middle
#print axioms PermExit4.central_dimension
#print axioms PermExit4.dimension_patch
#print axioms PermExit4.filtered
#print axioms PermExit4.range_patch
#print axioms PermExit4.maximal_rank
#print axioms PermExit4.rank_and_moments
#print axioms PermExit4.replaceRow
#print axioms PermExit4.replaced_ratio
#print axioms PermExit4.replaced_match
#print axioms PermExit4.readMinor
#print axioms PermExit4.minor_target
#print axioms PermExit4.minor_zero
#print axioms PermExit4.degree_product
#print axioms PermExit4.minor_certificate
#print axioms PermExit4.middle
#print axioms PermExit4.aug
#print axioms PermExit4.regular_subtype
#print axioms PermExit4.regular_eq
#print axioms PermExit4.regular_aug
#print axioms PermExit4.boundary_moves
#print axioms PermExit4.Moments
#print axioms PermExit4.move
#print axioms PermExit4.powerRing
#print axioms PermExit4.power_coord
#print axioms PermExit4.power_pull
#print axioms PermExit4.powers_meet
#print axioms PermExit4.Patch
#print axioms PermExit4.patch_all
#print axioms PermExit4.patch_pull
#print axioms PermExit4.patch_inter
#print axioms PermExit4.patch_family
#print axioms PermExit4.Regular
#print axioms PermExit4.regular_const
#print axioms PermExit4.Regular.add
#print axioms PermExit4.Regular.sub
#print axioms PermExit4.Regular.smul
#print axioms PermExit4.Regular.map
#print axioms PermExit4.regular_sum
#print axioms PermExit4.Reads
#print axioms PermExit4.term
#print axioms PermExit4.localSpace
#print axioms PermExit4.NoIdentity
#print axioms PermExit4.annihilate_term
#print axioms PermExit4.same_measure
#print axioms PermExit4.no_identity
#print axioms PermExit4.identity_converse
#print axioms PermExit4.local_barrier
#print axioms PermExit4.Grid
#print axioms PermExit4.cells
#print axioms PermExit4.degreeOf
#print axioms PermExit4.coefficients
#print axioms PermExit4.word_monomial
#print axioms PermExit4.support_degree
#print axioms PermExit4.graph
#print axioms PermExit4.graph_match
#print axioms PermExit4.physical_target
#print axioms PermExit4.dilate
#print axioms PermExit4.scaleSlots
#print axioms PermExit4.physical_scaling
#print axioms PermExit4.representative
#print axioms PermExit4.representative_degree
#print axioms PermExit4.readCoeffs
#print axioms PermExit4.restore
#print axioms PermExit4.restore_word
#print axioms PermExit4.restore_ordinary
#print axioms PermExit4.restore_target
#print axioms PermExit4.normalizedSeed
#print axioms PermExit4.restore_seed
#print axioms PermExit4.map_witness
#print axioms PermExit4.physical_separation
#print axioms PermExit4.products
#print axioms PermExit4.prod_cons
#print axioms PermExit4.prod_one_iff
#print axioms PermExit4.prod_step
#print axioms PermExit4.delta
#print axioms PermExit4.crossDiff
#print axioms PermExit4.cross_symm
#print axioms PermExit4.cross_add
#print axioms PermExit4.cross_quadratic
#print axioms PermExit4.swap_slots
#print axioms PermExit4.mixed_zero
#print axioms PermExit4.Witness
#print axioms PermExit4.pool_basis
#print axioms PermExit4.open_witness
#print axioms PermExit4.independence_patch
#print axioms PermExit4.wrong_routes
#print axioms PermExit4.column_inj
#print axioms PermExit4.basisSlots
#print axioms PermExit4.basis_independent
#print axioms PermExit4.basis_coeff
#print axioms PermExit4.joined_basis
#print axioms PermExit4.regular_row
#print axioms PermExit4.Positioned
#print axioms PermExit4.position_patch
#print axioms PermExit4.general_ordinary
#print axioms PermExit4.general_weighted
#print axioms PermExit4.sum_coordinate
#print axioms PermExit4.Sampling
#print axioms PermExit4.sampling_mass
#print axioms PermExit4.push_sum
#print axioms PermExit4.push_sampling
#print axioms PermExit4.sampling_of_lift
#print axioms PermExit4.falling
#print axioms PermExit4.colorWeight
#print axioms PermExit4.repeated_pool
#print axioms PermExit4.PairVec
#print axioms PermExit4.Square
#print axioms PermExit4.outer
#print axioms PermExit4.pairRing
#print axioms PermExit4.pair_domain
#print axioms PermExit4.coord_outer
#print axioms PermExit4.outer_sum
#print axioms PermExit4.outer_regular
#print axioms PermExit4.outer_full
#print axioms PermExit4.eye
#print axioms PermExit4.rest
#print axioms PermExit4.reg_matrix_det
#print axioms PermExit4.rest_patch
#print axioms PermExit4.degree_det
#print axioms PermExit4.sharp_budget
#print axioms PermExit4.pure_disjoint
#print axioms PermExit4.pure_down
#print axioms PermExit4.pure_other
#print axioms PermExit4.divide_short
#print axioms PermExit4.regular_det
#print axioms PermExit4.right_section
#print axioms PermExit4.stable_kernel
#print axioms PermExit4.Index
#print axioms PermExit4.Torus
#print axioms PermExit4.Coeff
#print axioms PermExit4.matching
#print axioms PermExit4.target
#print axioms PermExit4.character
#print axioms PermExit4.scaleWord
#print axioms PermExit4.normalize
#print axioms PermExit4.supported
#print axioms PermExit4.char_match
#print axioms PermExit4.scale_normalize
#print axioms PermExit4.toric_lower
#print axioms PermExit4.char_mul
#print axioms PermExit4.ratio_missing
#print axioms PermExit4.char_separate
#print axioms PermExit4.twist
#print axioms PermExit4.twist_mem
#print axioms PermExit4.torus_mem
#print axioms PermExit4.torusRing
#print axioms PermExit4.reg_ratio
#print axioms PermExit4.reg_normalize
#print axioms PermExit4.torus_domain
#print axioms PermExit4.Route
#print axioms PermExit4.Scale
#print axioms PermExit4.ratio
#print axioms PermExit4.ratio_perm
#print axioms PermExit4.node
#print axioms PermExit4.upper_route
#print axioms PermExit4.triangular
#print axioms PermExit4.triangular_bound
#print axioms PermExit4.productCoordinates
#print axioms PermExit4.coordinates_le
#print axioms PermExit4.zariski_patch
#print axioms PermExit4.faithful_domain
#print axioms PermExit4.geometric_vanishing
#print axioms PermExit4.variety_barrier
#print axioms PermExit4.vector_moments
#print axioms PermExit4.distinctWeight
#print axioms PermExit4.distinct_sampling
#print axioms PermExit4.ordered_measure
#print axioms PermExit4.Words
#print axioms PermExit4.z
#print axioms PermExit4.extendWords
#print axioms PermExit4.extend_z
#print axioms PermExit4.reconstruct
#print axioms PermExit4.low
#print axioms PermExit4.low_z
#print axioms PermExit4.word_induction
#print axioms PermExit4.pick
#print axioms PermExit4.inc
#print axioms PermExit4.decOp
#print axioms PermExit4.up
#print axioms PermExit4.down
#print axioms PermExit4.level
#print axioms PermExit4.block
#print axioms PermExit4.pick_z
#print axioms PermExit4.level_z
#print axioms PermExit4.level_apply
#print axioms PermExit4.pick_low
#print axioms PermExit4.inc_low
#print axioms PermExit4.down_low
#print axioms PermExit4.pick_comm
#print axioms PermExit4.evaluateCube
#print axioms PermExit4.eval_cube_injective

