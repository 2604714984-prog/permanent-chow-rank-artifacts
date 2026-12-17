module

import PermExit1.F2
import PermExit1.Controls76E
import PermExit1.Bridge
import PermExit1.F3

/-! All project declarations, including auxiliary lemmas and type constructors. -/

-- BoardRank
#print axioms PermExit1.Board.Cells
#print axioms PermExit1.Board.cell
#print axioms PermExit1.Board.deleted
#print axioms PermExit1.Board.refill
#print axioms PermExit1.Board.collision
#print axioms PermExit1.Board.first
#print axioms PermExit1.Board.detect_cell
#print axioms PermExit1.Board.independent_cells
#print axioms PermExit1.Board.rank_of_ann
#print axioms PermExit1.kills_of_quadrics
#print axioms PermExit1.mem_board_iff
#print axioms PermExit1.board_rank

-- Columns
#print axioms PermExit1.width
#print axioms PermExit1.widthSym
#print axioms PermExit1.widthBoundH
#print axioms PermExit1.widthRead
#print axioms PermExit1.widthBoundH_zero
#print axioms PermExit1.widthBoundH_base
#print axioms PermExit1.widthBoundH_central
#print axioms PermExit1.widthBoundH_shifted
#print axioms PermExit1.columnSpace
#print axioms PermExit1.columnFinite
#print axioms PermExit1.invalid_column
#print axioms PermExit1.EvalFamily
#print axioms PermExit1.ordinary
#print axioms PermExit1.T0
#print axioms PermExit1.GridLift

-- CommonRank
#print axioms PermExit1.rk
#print axioms PermExit1.stack
#print axioms PermExit1.contact
#print axioms PermExit1.restrict_rank_add
#print axioms PermExit1.joinRank
#print axioms PermExit1.finrank_range_sub_ker_restrict
#print axioms PermExit1.trueContact
#print axioms PermExit1.contact_eq
#print axioms PermExit1.contact_target
#print axioms PermExit1.contact_zero
#print axioms PermExit1.perfectRestrict
#print axioms PermExit1.descendPair

-- Controls76E
#print axioms PermExit1.sameSlotsGenerator
#print axioms PermExit1.sameSlots_pair
#print axioms PermExit1.sameSlots_ne
#print axioms PermExit1.sameSlots_image
#print axioms PermExit1.sameSlots_ranks
#print axioms PermExit1.N1_sameSlots
#print axioms PermExit1.N1_no_radical_equiv

-- Depth
#print axioms PermExit1.«prefix»
#print axioms PermExit1.mem_prefix
#print axioms PermExit1.prefix_empty
#print axioms PermExit1.prefix_last
#print axioms PermExit1.prefix_succ
#print axioms PermExit1.stepRank
#print axioms PermExit1.prefix_sum
#print axioms PermExit1.DepthData
#print axioms PermExit1.DepthData.U
#print axioms PermExit1.DepthData.W
#print axioms PermExit1.armImage
#print axioms PermExit1.armOutside
#print axioms PermExit1.deep
#print axioms PermExit1.barA
#print axioms PermExit1.balance
#print axioms PermExit1.balance_zero_target
#print axioms PermExit1.barA_dim
#print axioms PermExit1.armOutside_dim
#print axioms PermExit1.armOutside_empty
#print axioms PermExit1.successive
#print axioms PermExit1.Dloss
#print axioms PermExit1.Ucredit
#print axioms PermExit1.armCredit_nonneg
#print axioms PermExit1.armBalance

-- Differential
#print axioms PermExit1.mulOp
#print axioms PermExit1.mulOp_val
#print axioms PermExit1.onTerms
#print axioms PermExit1.onTerms_monomial
#print axioms PermExit1.act
#print axioms PermExit1.act_monomial
#print axioms PermExit1.diff_monomial
#print axioms PermExit1.act_one
#print axioms PermExit1.act_X
#print axioms PermExit1.falling_add
#print axioms PermExit1.act_mul
#print axioms PermExit1.act_X_pow
#print axioms PermExit1.diff_comp
#print axioms PermExit1.euler
#print axioms PermExit1.act_expansion
#print axioms PermExit1.act_over
#print axioms PermExit1.act_homogeneous
#print axioms PermExit1.diff
#print axioms PermExit1.diff_val
#print axioms PermExit1.diff_comp_graded
#print axioms PermExit1.act_diag
#print axioms PermExit1.act_swap_constant
#print axioms PermExit1.act_detect
#print axioms PermExit1.actPair
#print axioms PermExit1.pair_perfect

-- F0
#print axioms PermExit1.Ann
#print axioms PermExit1.IP
#print axioms PermExit1.IF
#print axioms PermExit1.J_phys
#print axioms PermExit1.mem_Ann
#print axioms PermExit1.table_all_iff

-- F1
#print axioms PermExit1.outer_rank

-- F2
#print axioms PermExit1.central_ratio
#print axioms PermExit1.shifted_ratio
#print axioms PermExit1.incSpaces
#print axioms PermExit1.widthBoundH_reading
#print axioms PermExit1.readings_tuple

-- Ideal
#print axioms PermExit1.annihilatorIdeal
#print axioms PermExit1.mem_annihilatorIdeal
#print axioms PermExit1.Board.quadIdeal
#print axioms PermExit1.Board.residue
#print axioms PermExit1.Board.cellClass
#print axioms PermExit1.Board.residue_step
#print axioms PermExit1.Board.axis_zero
#print axioms PermExit1.Board.exchange
#print axioms PermExit1.Board.split_row
#print axioms PermExit1.Board.split_col
#print axioms PermExit1.Board.residue_bad
#print axioms PermExit1.Board.align
#print axioms PermExit1.Board.idx_induction
#print axioms PermExit1.Board.residue_eq
#print axioms PermExit1.Board.reduce_to_boards
#print axioms PermExit1.Board.component_quad
#print axioms PermExit1.Board.quad_part
#print axioms PermExit1.target_ann

-- Lifts
#print axioms PermExit1.fullLift
#print axioms PermExit1.root_le_fullLift
#print axioms PermExit1.fullLift_dim
#print axioms PermExit1.RootSide
#print axioms PermExit1.root
#print axioms PermExit1.liftIn
#print axioms PermExit1.liftOut
#print axioms PermExit1.lift
#print axioms PermExit1.preimageLift
#print axioms PermExit1.root_le_lift
#print axioms PermExit1.phi_mem_lift
#print axioms PermExit1.mem_lift
#print axioms PermExit1.multiplyLift

-- MiddlePair
#print axioms PermExit1.rank_transfer
#print axioms PermExit1.qiPair
#print axioms PermExit1.qiPair_read
#print axioms PermExit1.allReads
#print axioms PermExit1.component
#print axioms PermExit1.middleForm
#print axioms PermExit1.middle_value
#print axioms PermExit1.middlePair

-- OrdinarySquare
#print axioms PermExit1.swapRelations
#print axioms PermExit1.SymSquare
#print axioms PermExit1.symPair
#print axioms PermExit1.symPair_comm
#print axioms PermExit1.symLift
#print axioms PermExit1.symLift_pair
#print axioms PermExit1.cellOp
#print axioms PermExit1.quadraticPartial
#print axioms PermExit1.firstSymbol
#print axioms PermExit1.firstSymbol_surj
#print axioms PermExit1.quadraticPartial_mul
#print axioms PermExit1.cellOp_sum
#print axioms PermExit1.symSquareMap
#print axioms PermExit1.symSquareMap_mul
#print axioms PermExit1.symSquareMap_surj
#print axioms PermExit1.eraseSquares
#print axioms PermExit1.eraseSquares_pair
#print axioms PermExit1.eraseSquares_comp
#print axioms PermExit1.J_0
#print axioms PermExit1.squareReduction

-- Polar
#print axioms PermExit1.polarMap
#print axioms PermExit1.polarMap_val
#print axioms PermExit1.polarPair
#print axioms PermExit1.polarPair_apply
#print axioms PermExit1.polar_single
#print axioms PermExit1.mem_polar_iff
#print axioms PermExit1.polarIdentification

-- Products
#print axioms PermExit1.linearForm
#print axioms PermExit1.coeff_linearForm
#print axioms PermExit1.linear
#print axioms PermExit1.linear_apply
#print axioms PermExit1.coeff_linear
#print axioms PermExit1.term
#print axioms PermExit1.term_apply
#print axioms PermExit1.target
#print axioms PermExit1.target_apply
#print axioms PermExit1.eval
#print axioms PermExit1.TrueTable
#print axioms PermExit1.RankEq
#print axioms PermExit1.counts
#print axioms PermExit1.Match
#print axioms PermExit1.coeff_term
#print axioms PermExit1.counts_graph
#print axioms PermExit1.counts_inj
#print axioms PermExit1.coeff_target
#print axioms PermExit1.table_iff
#print axioms PermExit1.nonzeroProduct
#print axioms PermExit1.delete_zero
#print axioms PermExit1.delete_zero_order
#print axioms PermExit1.rowSign
#print axioms PermExit1.rowSign_sq
#print axioms PermExit1.flipRow
#print axioms PermExit1.flipRow_involutive
#print axioms PermExit1.rowSign_flip
#print axioms PermExit1.rowChar
#print axioms PermExit1.rowChar_perm
#print axioms PermExit1.rowChar_flip
#print axioms PermExit1.rowChar_vanish
#print axioms PermExit1.signParent
#print axioms PermExit1.signTerm
#print axioms PermExit1.signTerm_apply
#print axioms PermExit1.signWeight
#print axioms PermExit1.glynn_word
#print axioms PermExit1.glynn_sum
#print axioms PermExit1.glynn
#print axioms PermExit1.glynn_upper
#print axioms PermExit1.glynn_coeff

-- Readings
#print axioms PermExit1.realize
#print axioms PermExit1.realize_read
#print axioms PermExit1.EvalFamily.columns
#print axioms PermExit1.singleRead
#print axioms PermExit1.tupleSpace
#print axioms PermExit1.readingSpace
#print axioms PermExit1.readings
#print axioms PermExit1.targetRead
#print axioms PermExit1.Vij
#print axioms PermExit1.Nij
#print axioms PermExit1.mem_readings_ker
#print axioms PermExit1.ordinary_ker
#print axioms PermExit1.readings_contact
#print axioms PermExit1.readings_insert
#print axioms PermExit1.increment
#print axioms PermExit1.read_mul_zero
#print axioms PermExit1.multiplyLift_readings
#print axioms PermExit1.empty_readings

-- Roots
#print axioms PermExit1.outer
#print axioms PermExit1.inner
#print axioms PermExit1.inRad
#print axioms PermExit1.outSpace
#print axioms PermExit1.outRad
#print axioms PermExit1.Qi
#print axioms PermExit1.Qo
#print axioms PermExit1.Htrue
#print axioms PermExit1.read
#print axioms PermExit1.read_surj
#print axioms PermExit1.roots_quot
#print axioms PermExit1.roots_quot_mk
#print axioms PermExit1.Htrue_add_inner
#print axioms PermExit1.mem_outer
#print axioms PermExit1.mem_outer_mul
#print axioms PermExit1.read_ker
#print axioms PermExit1.restrictedTop
#print axioms PermExit1.restricted_ker
#print axioms PermExit1.restricted_ker_flip
#print axioms PermExit1.pair_true
#print axioms PermExit1.Htrue_complement
#print axioms PermExit1.phi_mem_mul
#print axioms PermExit1.outer_stable
#print axioms PermExit1.inner_stable
#print axioms PermExit1.root_stable
#print axioms PermExit1.J_i

-- SharedCore
#print axioms PermExit1.Cell
#print axioms PermExit1.Idx
#print axioms PermExit1.Poly
#print axioms PermExit1.Parent
#print axioms PermExit1.Table
#print axioms PermExit1.G
#print axioms PermExit1.Cbin
#print axioms PermExit1.Sub
#print axioms PermExit1.Hom
#print axioms PermExit1.opSpace
#print axioms PermExit1.Op
#print axioms PermExit1.homFinite
#print axioms PermExit1.opFinite
#print axioms PermExit1.projectTable
#print axioms PermExit1.ArmW
#print axioms PermExit1.ArmT
#print axioms PermExit1.IndexOrder
#print axioms PermExit1.IndexOrder.before
#print axioms PermExit1.IndexOrder.induced
#print axioms PermExit1.relabel
#print axioms PermExit1.SigmaN
#print axioms PermExit1.sigmaCard

-- SixSlots
#print axioms PermExit1.sixSlots
#print axioms PermExit1.sixOp
#print axioms PermExit1.sixVal
#print axioms PermExit1.sixLinear
#print axioms PermExit1.sixSlots_inner

-- Slots
#print axioms PermExit1.subprod
#print axioms PermExit1.pderiv_linear
#print axioms PermExit1.subprod_derivative
#print axioms PermExit1.slotMap
#print axioms PermExit1.slotMap_apply
#print axioms PermExit1.slotMap_support
#print axioms PermExit1.slotMap_X
#print axioms PermExit1.slotMap_one
#print axioms PermExit1.slotMap_mul_X
#print axioms PermExit1.slotMap_mul
#print axioms PermExit1.phi
#print axioms PermExit1.Phi
#print axioms PermExit1.phi_eval
#print axioms PermExit1.embed_phi
#print axioms PermExit1.phi_mul
#print axioms PermExit1.phi_matrix

-- Square
#print axioms PermExit1.Sq
#print axioms PermExit1.Layer
#print axioms PermExit1.layer_finrank
#print axioms PermExit1.embedLayer
#print axioms PermExit1.embedLayer_apply
#print axioms PermExit1.embedLayer_sub
#print axioms PermExit1.embedLayer_ne
#print axioms PermExit1.embedLayer_injective
#print axioms PermExit1.unit
#print axioms PermExit1.mulBasis
#print axioms PermExit1.sqMul
#print axioms PermExit1.sqMul_apply
#print axioms PermExit1.sqMul_unit_apply
#print axioms PermExit1.sqMul_basis
#print axioms PermExit1.sqMul_one
#print axioms PermExit1.sqMul_singleton
#print axioms PermExit1.sq_expand
#print axioms PermExit1.sqMul_comm
#print axioms PermExit1.sqMul_assoc
#print axioms PermExit1.sqMul_right_one
#print axioms PermExit1.layerMul
#print axioms PermExit1.embedLayer_layerMul
#print axioms PermExit1.mul_assoc_comm_one
#print axioms PermExit1.complement
#print axioms PermExit1.top
#print axioms PermExit1.top_apply
#print axioms PermExit1.top_eq_mul
#print axioms PermExit1.top_single
#print axioms PermExit1.top_equiv

-- Target
#print axioms PermExit1.cellPair
#print axioms PermExit1.axisSq
#print axioms PermExit1.rectDiff
#print axioms PermExit1.Board.rows
#print axioms PermExit1.Board.cols
#print axioms PermExit1.Board.Good
#print axioms PermExit1.Board.rows_add
#print axioms PermExit1.Board.cols_add
#print axioms PermExit1.Board.rows_single
#print axioms PermExit1.Board.cols_single
#print axioms PermExit1.Board.unique_index
#print axioms PermExit1.Board.match_iff
#print axioms PermExit1.Board.top_test
#print axioms PermExit1.Board.tests_ext
#print axioms PermExit1.Board.action_eq
#print axioms PermExit1.Board.action_zero
#print axioms PermExit1.axis_ann
#print axioms PermExit1.rectangle_ann
#print axioms PermExit1.target_ann_mem
#print axioms PermExit1.Board.Data
#print axioms PermExit1.Board.At
#print axioms PermExit1.Board.forget
#print axioms PermExit1.Board.forget_injective
#print axioms PermExit1.Board.opposite
#print axioms PermExit1.Board.graph
#print axioms PermExit1.Board.rows_graph
#print axioms PermExit1.Board.cols_graph
#print axioms PermExit1.Board.degree_graph
#print axioms PermExit1.Board.graph_pair
#print axioms PermExit1.Board.board_of_good
#print axioms PermExit1.Board.test
#print axioms PermExit1.Board.test_apply
#print axioms PermExit1.Board.test_graph
#print axioms PermExit1.Board.reconstruct
#print axioms PermExit1.Board.polar
#print axioms PermExit1.Board.generator
#print axioms PermExit1.Board.coords
#print axioms PermExit1.Board.card_at
#print axioms PermExit1.board_basis

-- Width
#print axioms PermExit1.widthWord
#print axioms PermExit1.widthWord_mem
#print axioms PermExit1.width_span
#print axioms PermExit1.width_surj
#print axioms PermExit1.widthPhi
#print axioms PermExit1.width_zero_degree
#print axioms PermExit1.width_zero
#print axioms PermExit1.width_central
#print axioms PermExit1.width_shifted

-- 89B2

-- PermExit1/Bridge.lean
#print axioms PermExit1.Bridge.equalReadings
#print axioms PermExit1.Bridge.twoProfiles
#print axioms PermExit1.Bridge.equalLayers
#print axioms PermExit1.Bridge.twoLayers
#print axioms PermExit1.Bridge.rankTransport
#print axioms PermExit1.Bridge.coordinates
#print axioms PermExit1.Bridge.physicalTransport

-- PermExit1/BridgeContact.lean
#print axioms PermExit1.Bridge.profile
#print axioms PermExit1.Bridge.profile_eq
#print axioms PermExit1.Bridge.profileExt
#print axioms PermExit1.Bridge.profilePresentation
#print axioms PermExit1.Bridge.readingsTransport

-- PermExit1/BridgeDiagram.lean
#print axioms PermExit1.Bridge.Role
#print axioms PermExit1.Bridge.Block
#print axioms PermExit1.Bridge.Layout
#print axioms PermExit1.Bridge.value
#print axioms PermExit1.Bridge.certified
#print axioms PermExit1.Bridge.FiniteDiagram
#print axioms PermExit1.Bridge.value_map
#print axioms PermExit1.Bridge.certified_map
#print axioms PermExit1.Bridge.baseChange
#print axioms PermExit1.Bridge.fieldOf
#print axioms PermExit1.Bridge.sameTests
#print axioms PermExit1.Bridge.baseTests
#print axioms PermExit1.Bridge.descentWitness

-- PermExit1/BridgeField.lean
#print axioms PermExit1.Bridge.generated
#print axioms PermExit1.Bridge.finiteBasis
#print axioms PermExit1.Bridge.complexLarge
#print axioms PermExit1.Bridge.avoid
#print axioms PermExit1.Bridge.complexFamily
#print axioms PermExit1.Bridge.generator
#print axioms PermExit1.Bridge.fractionAux
#print axioms PermExit1.Bridge.fractionStep
#print axioms PermExit1.Bridge.algebraicSteps
#print axioms PermExit1.Bridge.algebraicStep
#print axioms PermExit1.Bridge.embedFinite

-- PermExit1/BridgeLinear.lean
#print axioms PermExit1.Bridge.minorMap
#print axioms PermExit1.Bridge.ext
#print axioms PermExit1.Bridge.intoExt
#print axioms PermExit1.Bridge.ext_le
#print axioms PermExit1.Bridge.extMono
#print axioms PermExit1.Bridge.supExt
#print axioms PermExit1.Bridge.imageExt
#print axioms PermExit1.Bridge.dimExt
#print axioms PermExit1.Bridge.rankMap
#print axioms PermExit1.Bridge.kerExt
#print axioms PermExit1.Bridge.meetExt
#print axioms PermExit1.Bridge.preDim
#print axioms PermExit1.Bridge.liftExt
#print axioms PermExit1.Bridge.quotDim
#print axioms PermExit1.Bridge.quotDimExt

-- PermExit1/BridgeScale.lean
#print axioms PermExit1.Bridge.extSpan
#print axioms PermExit1.Bridge.select
#print axioms PermExit1.Bridge.selectExt
#print axioms PermExit1.Bridge.Space
#print axioms PermExit1.Bridge.product
#print axioms PermExit1.Bridge.mulScalar
#print axioms PermExit1.Bridge.mulExt
#print axioms PermExit1.Bridge.tau
#print axioms PermExit1.Bridge.tauExt
#print axioms PermExit1.Bridge.weight_ne
#print axioms PermExit1.Bridge.diagonal
#print axioms PermExit1.Bridge.scale
#print axioms PermExit1.Bridge.scaled
#print axioms PermExit1.Bridge.selectedDim
#print axioms PermExit1.Bridge.scaledTau
#print axioms PermExit1.Bridge.scaleMul
#print axioms PermExit1.Bridge.scaleEmbed
#print axioms PermExit1.Bridge.scaleProduct
#print axioms PermExit1.Bridge.Away
#print axioms PermExit1.Bridge.emptyAt
#print axioms PermExit1.Bridge.stripAt
#print axioms PermExit1.Bridge.weights
#print axioms PermExit1.Bridge.weights_ne
#print axioms PermExit1.Bridge.diagScaleEquiv

-- PermExit1/F3AbsorbIdentities.lean
#print axioms PermExit1.F3.minorMem
#print axioms PermExit1.F3.rowMem
#print axioms PermExit1.F3.detAbsorbs
#print axioms PermExit1.F3.fifthForm
#print axioms PermExit1.F3.fifthDegree
#print axioms PermExit1.F3.fifthAbsorbs
#print axioms PermExit1.F3.detInSpace
#print axioms PermExit1.F3.fifthInSpace

-- PermExit1/F3Absorption.lean
#print axioms PermExit1.F3.convolve
#print axioms PermExit1.F3.convComm
#print axioms PermExit1.F3.convAssoc
#print axioms PermExit1.F3.slotPower
#print axioms PermExit1.F3.slotSucc
#print axioms PermExit1.F3.slotPowerZero
#print axioms PermExit1.F3.slotOne
#print axioms PermExit1.F3.slotAdd
#print axioms PermExit1.F3.slotProduct
#print axioms PermExit1.F3.slotPowerBound
#print axioms PermExit1.F3.absorptionPowers
#print axioms PermExit1.F3.physicalPowers
#print axioms PermExit1.F3.quadForms
#print axioms PermExit1.F3.quadImage
#print axioms PermExit1.F3.absorbers
#print axioms PermExit1.F3.absorberBase
#print axioms PermExit1.F3.absorbsCells

-- PermExit1/F3Action.lean
#print axioms PermExit1.F3.siteSum
#print axioms PermExit1.F3.flatten
#print axioms PermExit1.F3.onAux
#print axioms PermExit1.F3.unpack
#print axioms PermExit1.F3.actionBound
#print axioms PermExit1.F3.den
#print axioms PermExit1.F3.cost
#print axioms PermExit1.F3.normalizeSize
#print axioms PermExit1.F3.lowerNeighbor
#print axioms PermExit1.F3.topComplement
#print axioms PermExit1.F3.neighbor

-- PermExit1/F3Adj.lean
#print axioms PermExit1.F3.Aux
#print axioms PermExit1.F3.Adj
#print axioms PermExit1.F3.adjSize
#print axioms PermExit1.F3.board_basis_canonical
#print axioms PermExit1.F3.avoidSpaces
#print axioms PermExit1.F3.sampleRanks
#print axioms PermExit1.F3.singleton
#print axioms PermExit1.F3.project
#print axioms PermExit1.F3.rows
#print axioms PermExit1.F3.simultaneous

-- PermExit1/F3Axis.lean
#print axioms PermExit1.F3.orient
#print axioms PermExit1.F3.axisQuad
#print axioms PermExit1.F3.rectQuad
#print axioms PermExit1.F3.sameAxisSkew
#print axioms PermExit1.F3.parallelSkew
#print axioms PermExit1.F3.axisOriented
#print axioms PermExit1.F3.W1

-- PermExit1/F3Circuit.lean
#print axioms PermExit1.F3.independentFull
#print axioms PermExit1.F3.hasRel
#print axioms PermExit1.F3.shortestRel
#print axioms PermExit1.F3.outsideWords
#print axioms PermExit1.F3.outsideDisjoint
#print axioms PermExit1.F3.relTest
#print axioms PermExit1.F3.relTest_apply
#print axioms PermExit1.F3.relTest_zero
#print axioms PermExit1.F3.shortLoss

-- PermExit1/F3Contract.lean
#print axioms PermExit1.F3.projected
#print axioms PermExit1.F3.defect
#print axioms PermExit1.F3.project_le
#print axioms PermExit1.F3.contract
#print axioms PermExit1.F3.awayIndex
#print axioms PermExit1.F3.unionKer
#print axioms PermExit1.F3.jointProjection
#print axioms PermExit1.F3.contract_rank
#print axioms PermExit1.F3.project_mono
#print axioms PermExit1.F3.intersectionBound
#print axioms PermExit1.F3.incidentTotal
#print axioms PermExit1.F3.fixedAverage

-- PermExit1/F3Counts.lean
#print axioms PermExit1.F3.footprintCost
#print axioms PermExit1.F3.manyWords
#print axioms PermExit1.F3.smallSample
#print axioms PermExit1.F3.axisSet
#print axioms PermExit1.F3.axisLabels
#print axioms PermExit1.F3.axisSize
#print axioms PermExit1.F3.Picks
#print axioms PermExit1.F3.fiveColumns
#print axioms PermExit1.F3.quintInject
#print axioms PermExit1.F3.heavyBound

-- PermExit1/F3Cross.lean
#print axioms PermExit1.F3.convMono
#print axioms PermExit1.F3.convSup
#print axioms PermExit1.F3.convLeft
#print axioms PermExit1.F3.slotLeft
#print axioms PermExit1.F3.rowsSpace
#print axioms PermExit1.F3.rowsLe
#print axioms PermExit1.F3.exchanges
#print axioms PermExit1.F3.exchangePair
#print axioms PermExit1.F3.fifthCross
#print axioms PermExit1.F3.rowCost
#print axioms PermExit1.F3.crossSpace

-- PermExit1/F3CubicLead.lean
#print axioms PermExit1.F3.detOccurs
#print axioms PermExit1.F3.cubicRep

-- PermExit1/F3Defect.lean
#print axioms PermExit1.F3.factorAt
#print axioms PermExit1.F3.originBound
#print axioms PermExit1.F3.orderProduct
#print axioms PermExit1.F3.adj_defect

-- PermExit1/F3Delete.lean
#print axioms PermExit1.F3.avoids
#print axioms PermExit1.F3.avoidsDec
#print axioms PermExit1.F3.outside
#print axioms PermExit1.F3.upperDelete
#print axioms PermExit1.F3.deleteBoards
#print axioms PermExit1.F3.contactSpace
#print axioms PermExit1.F3.deleteStep
#print axioms PermExit1.F3.ordinaryContactDelete
#print axioms PermExit1.F3.pullPolar
#print axioms PermExit1.F3.liftedContact
#print axioms PermExit1.F3.pullTarget
#print axioms PermExit1.F3.contactImage
#print axioms PermExit1.F3.contactDelete

-- PermExit1/F3Derived.lean
#print axioms PermExit1.F3.pairBound
#print axioms PermExit1.F3.derrBound
#print axioms PermExit1.F3.termFirst
#print axioms PermExit1.F3.inError
#print axioms PermExit1.F3.derivedSpace
#print axioms PermExit1.F3.polyTuple
#print axioms PermExit1.F3.derivedBound
#print axioms PermExit1.F3.WitnessFamily
#print axioms PermExit1.F3.eligible
#print axioms PermExit1.F3.eligibleTuple
#print axioms PermExit1.F3.earlyEligible
#print axioms PermExit1.F3.highEligible

-- PermExit1/F3Direction.lean
#print axioms PermExit1.F3.absent
#print axioms PermExit1.F3.projectionBound
#print axioms PermExit1.F3.present
#print axioms PermExit1.F3.emptyPart
#print axioms PermExit1.F3.emptyEmpty
#print axioms PermExit1.F3.splitDirection
#print axioms PermExit1.F3.repeated
#print axioms PermExit1.F3.multiples
#print axioms PermExit1.F3.accumulated
#print axioms PermExit1.F3.Bpart
#print axioms PermExit1.F3.propagate
#print axioms PermExit1.F3.repeatedLift
#print axioms PermExit1.F3.sameDirPow10

-- PermExit1/F3Div.lean
#print axioms PermExit1.F3.clears
#print axioms PermExit1.F3.detPower
#print axioms PermExit1.F3.reduceClears
#print axioms PermExit1.F3.mapAdj
#print axioms PermExit1.F3.nullityEnum
#print axioms PermExit1.F3.minorPower

-- PermExit1/F3Down.lean
#print axioms PermExit1.F3.containsSum
#print axioms PermExit1.F3.downLower
#print axioms PermExit1.F3.downInvert
#print axioms PermExit1.F3.invFact
#print axioms PermExit1.F3.divided
#print axioms PermExit1.F3.invFact_ne
#print axioms PermExit1.F3.divided_cons
#print axioms PermExit1.F3.Col
#print axioms PermExit1.F3.Row
#print axioms PermExit1.F3.addEntry
#print axioms PermExit1.F3.pointApply
#print axioms PermExit1.F3.divided_entry
#print axioms PermExit1.F3.evalDiv
#print axioms PermExit1.F3.evaluatedRows
#print axioms PermExit1.F3.removeRows
#print axioms PermExit1.F3.vanishedPoint

-- PermExit1/F3Extend.lean
#print axioms PermExit1.F3.extendThrough
#print axioms PermExit1.F3.quadQuot
#print axioms PermExit1.F3.HighData.columnLift
#print axioms PermExit1.F3.HighData.fullProduct
#print axioms PermExit1.F3.liftedHigh
#print axioms PermExit1.F3.liftedEarly
#print axioms PermExit1.F3.tensorError
#print axioms PermExit1.F3.insertAt
#print axioms PermExit1.F3.insertMul
#print axioms PermExit1.F3.HighData.output
#print axioms PermExit1.F3.ExtWitness
#print axioms PermExit1.F3.extend

-- PermExit1/F3Factor.lean
#print axioms PermExit1.F3.differentMinor
#print axioms PermExit1.F3.productPower
#print axioms PermExit1.F3.homDet
#print axioms PermExit1.F3.homMinor
#print axioms PermExit1.F3.homAdj
#print axioms PermExit1.F3.universalAdj
#print axioms PermExit1.F3.adj_factor

-- PermExit1/F3Fifth.lean
#print axioms PermExit1.F3.skips
#print axioms PermExit1.F3.skipsCell
#print axioms PermExit1.F3.skips.mul
#print axioms PermExit1.F3.skips.sub
#print axioms PermExit1.F3.skips.extend
#print axioms PermExit1.F3.skips.neZero
#print axioms PermExit1.F3.cellSupply
#print axioms PermExit1.F3.cornerPair
#print axioms PermExit1.F3.twoDiags
#print axioms PermExit1.F3.fifthSlot
#print axioms PermExit1.F3.rectOrThird

-- PermExit1/F3Footprints.lean
#print axioms PermExit1.F3.footprint
#print axioms PermExit1.F3.sameFootprint
#print axioms PermExit1.F3.occursAt
#print axioms PermExit1.F3.plainWord
#print axioms PermExit1.F3.termOff
#print axioms PermExit1.F3.termAlt
#print axioms PermExit1.F3.represented
#print axioms PermExit1.F3.countFootprints

-- PermExit1/F3Generic.lean
#print axioms PermExit1.F3.moments
#print axioms PermExit1.F3.Nodes
#print axioms PermExit1.F3.interpolation
#print axioms PermExit1.F3.injectAdjLeft
#print axioms PermExit1.F3.adjEnum
#print axioms PermExit1.F3.squareAdj
#print axioms PermExit1.F3.adj_generic

-- PermExit1/F3Greedy.lean
#print axioms PermExit1.F3.colSpan
#print axioms PermExit1.F3.selectLevels
#print axioms PermExit1.F3.independentSize
#print axioms PermExit1.F3.RowBasis
#print axioms PermExit1.F3.wordWeight
#print axioms PermExit1.F3.IndependentCols
#print axioms PermExit1.F3.PositiveGreedy
#print axioms PermExit1.F3.greedyColumns
#print axioms PermExit1.F3.degreeVec
#print axioms PermExit1.F3.dot
#print axioms PermExit1.F3.degreeWeight
#print axioms PermExit1.F3.degreeHull
#print axioms PermExit1.F3.SupportSeparation
#print axioms PermExit1.F3.sumPos
#print axioms PermExit1.F3.positiveSum
#print axioms PermExit1.F3.InteriorTarget
#print axioms PermExit1.F3.matroidInterior17

-- PermExit1/F3High.lean
#print axioms PermExit1.F3.batch
#print axioms PermExit1.F3.ActualPartition
#print axioms PermExit1.F3.tuple
#print axioms PermExit1.F3.Uspace
#print axioms PermExit1.F3.sumQuot
#print axioms PermExit1.F3.Lp
#print axioms PermExit1.F3.highRead
#print axioms PermExit1.F3.OnePack
#print axioms PermExit1.F3.degreeTwoAction
#print axioms PermExit1.F3.ActPack
#print axioms PermExit1.F3.quadPhi
#print axioms PermExit1.F3.highAction
#print axioms PermExit1.F3.HighData
#print axioms PermExit1.F3.HighData.high
#print axioms PermExit1.F3.HighData.low
#print axioms PermExit1.F3.HighData.early
#print axioms PermExit1.F3.HighData.U
#print axioms PermExit1.F3.HighData.E
#print axioms PermExit1.F3.HighData.ν
#print axioms PermExit1.F3.HighData.loss
#print axioms PermExit1.F3.HighData.err

-- PermExit1/F3Joint.lean
#print axioms PermExit1.F3.FullAt
#print axioms PermExit1.F3.FirstEq
#print axioms PermExit1.F3.SymPow
#print axioms PermExit1.F3.onSlots
#print axioms PermExit1.F3.firstRule
#print axioms PermExit1.F3.slotZero
#print axioms PermExit1.F3.symFirstBound
#print axioms PermExit1.F3.Tuple
#print axioms PermExit1.F3.quadBasis
#print axioms PermExit1.F3.jointMap
#print axioms PermExit1.F3.jointInjective

-- PermExit1/F3Labels.lean
#print axioms PermExit1.F3.supportedRank
#print axioms PermExit1.F3.Label
#print axioms PermExit1.F3.refillRows
#print axioms PermExit1.F3.deleteRows
#print axioms PermExit1.F3.rowDetect
#print axioms PermExit1.F3.labelExpand
#print axioms PermExit1.F3.expandInj
#print axioms PermExit1.F3.labelImage
#print axioms PermExit1.F3.labelDoubleCount
#print axioms PermExit1.F3.wordRows
#print axioms PermExit1.F3.allLabels
#print axioms PermExit1.F3.labelsCover
#print axioms PermExit1.F3.Tmap
#print axioms PermExit1.F3.tRank
#print axioms PermExit1.F3.imageLabelCount
#print axioms PermExit1.F3.liftedColumns
#print axioms PermExit1.F3.liftedLabels
#print axioms PermExit1.F3.AllLabelRanks
#print axioms PermExit1.F3.labelsFromImage
#print axioms PermExit1.F3.labelCount

-- PermExit1/F3LargeCross.lean
#print axioms PermExit1.F3.enoughPivots
#print axioms PermExit1.F3.pivotDim
#print axioms PermExit1.F3.axisDim
#print axioms PermExit1.F3.crossDim
#print axioms PermExit1.F3.wideCross

-- PermExit1/F3Leading.lean
#print axioms PermExit1.F3.triangular
#print axioms PermExit1.F3.cellWeight
#print axioms PermExit1.F3.cellWeight_inj
#print axioms PermExit1.F3.Forms
#print axioms PermExit1.F3.Leading
#print axioms PermExit1.F3.leaders
#print axioms PermExit1.F3.lead_mem
#print axioms PermExit1.F3.leadCard
#print axioms PermExit1.F3.Pair
#print axioms PermExit1.F3.retained
#print axioms PermExit1.F3.pairs
#print axioms PermExit1.F3.pairBoundCount
#print axioms PermExit1.F3.ascending
#print axioms PermExit1.F3.uniquePair

-- PermExit1/F3Lift.lean
#print axioms PermExit1.F3.peelMul
#print axioms PermExit1.F3.queryMul
#print axioms PermExit1.F3.pathSlice
#print axioms PermExit1.F3.pathMul
#print axioms PermExit1.F3.triangle
#print axioms PermExit1.F3.liftPiece

-- PermExit1/F3Mark.lean
#print axioms PermExit1.F3.Cubes
#print axioms PermExit1.F3.cubic
#print axioms PermExit1.F3.MarkFree
#print axioms PermExit1.F3.expandRel
#print axioms PermExit1.F3.markRelations
#print axioms PermExit1.F3.markGroup
#print axioms PermExit1.F3.MarkLayer
#print axioms PermExit1.F3.markedWord
#print axioms PermExit1.F3.derived
#print axioms PermExit1.F3.HighData.delta
#print axioms PermExit1.F3.HighData.derr
#print axioms PermExit1.F3.HighData.lastQuot
#print axioms PermExit1.F3.derivedQuot
#print axioms PermExit1.F3.deriveMap
#print axioms PermExit1.F3.beforeQuot
#print axioms PermExit1.F3.beforeQuot_val
#print axioms PermExit1.F3.markDescend

-- PermExit1/F3Matching.lean
#print axioms PermExit1.F3.twinHeavy
#print axioms PermExit1.F3.crossSet
#print axioms PermExit1.F3.thinAxis
#print axioms PermExit1.F3.cellsLeft
#print axioms PermExit1.F3.matchBound

-- PermExit1/F3Missing.lean
#print axioms PermExit1.F3.singleWord
#print axioms PermExit1.F3.expandSlot
#print axioms PermExit1.F3.Missing
#print axioms PermExit1.F3.existsMissing
#print axioms PermExit1.F3.Missing.flip
#print axioms PermExit1.F3.supportForm
#print axioms PermExit1.F3.supportProduct
#print axioms PermExit1.F3.physMem
#print axioms PermExit1.F3.Missing.apart
#print axioms PermExit1.F3.Missing.swap
#print axioms PermExit1.F3.Missing.single
#print axioms PermExit1.F3.singleForm
#print axioms PermExit1.F3.Missing.other

-- PermExit1/F3Nested.lean
#print axioms PermExit1.F3.rankEdges
#print axioms PermExit1.F3.fullCost
#print axioms PermExit1.F3.colorRank
#print axioms PermExit1.F3.localWidth
#print axioms PermExit1.F3.nestedQuad12

-- PermExit1/F3Odd.lean
#print axioms PermExit1.F3.densityFromCount
#print axioms PermExit1.F3.denseAbsorber
#print axioms PermExit1.F3.absorb13_15

-- PermExit1/F3OneBoard.lean
#print axioms PermExit1.F3.boardDir
#print axioms PermExit1.F3.kernelDir
#print axioms PermExit1.F3.generators
#print axioms PermExit1.F3.Sdagger
#print axioms PermExit1.F3.generatorDir
#print axioms PermExit1.F3.cut
#print axioms PermExit1.F3.cutBoard
#print axioms PermExit1.F3.cutSum
#print axioms PermExit1.F3.cutMem
#print axioms PermExit1.F3.coverBoard
#print axioms PermExit1.F3.oneBoard
#print axioms PermExit1.F3.daggerPolar

-- PermExit1/F3Ones.lean
#print axioms PermExit1.F3.avoidSum
#print axioms PermExit1.F3.avoidLower
#print axioms PermExit1.F3.avoidInvert
#print axioms PermExit1.F3.allOnes
#print axioms PermExit1.F3.onesPow
#print axioms PermExit1.F3.onesCoeff
#print axioms PermExit1.F3.timesOnes
#print axioms PermExit1.F3.onesValue
#print axioms PermExit1.F3.addOnes
#print axioms PermExit1.F3.complementInjective

-- PermExit1/F3Pencil.lean
#print axioms PermExit1.F3.pencilRange
#print axioms PermExit1.F3.bestRow

-- PermExit1/F3Pieces.lean
#print axioms PermExit1.F3.Sites
#print axioms PermExit1.F3.Ambient
#print axioms PermExit1.F3.graded
#print axioms PermExit1.F3.peel
#print axioms PermExit1.F3.peel_apply
#print axioms PermExit1.F3.peel_value
#print axioms PermExit1.F3.pure
#print axioms PermExit1.F3.pure_zero
#print axioms PermExit1.F3.query
#print axioms PermExit1.F3.slice
#print axioms PermExit1.F3.peel_degree
#print axioms PermExit1.F3.Pattern
#print axioms PermExit1.F3.FewFirst
#print axioms PermExit1.F3.pieces
#print axioms PermExit1.F3.priorSpace
#print axioms PermExit1.F3.piece
#print axioms PermExit1.F3.prior_zero
#print axioms PermExit1.F3.pieceSum
#print axioms PermExit1.F3.mask
#print axioms PermExit1.F3.maskComm
#print axioms PermExit1.F3.maskSum
#print axioms PermExit1.F3.mix
#print axioms PermExit1.F3.tauPiece

-- PermExit1/F3Pivots.lean
#print axioms PermExit1.F3.evalAt
#print axioms PermExit1.F3.pivots
#print axioms PermExit1.F3.pivotLower
#print axioms PermExit1.F3.boardEval
#print axioms PermExit1.F3.boardPivots
#print axioms PermExit1.F3.below
#print axioms PermExit1.F3.belowDec
#print axioms PermExit1.F3.matchDiff
#print axioms PermExit1.F3.boardDetect
#print axioms PermExit1.F3.countBoards
#print axioms PermExit1.F3.boardAverage

-- PermExit1/F3PowerDim.lean
#print axioms PermExit1.F3.slotProjection
#print axioms PermExit1.F3.projectWord
#print axioms PermExit1.F3.powerDim
#print axioms PermExit1.F3.powerHom
#print axioms PermExit1.F3.powerAbsorbs
#print axioms PermExit1.F3.fiveDensity
#print axioms PermExit1.F3.concentrated

-- PermExit1/F3Prime.lean
#print axioms PermExit1.F3.stretch
#print axioms PermExit1.F3.ignores
#print axioms PermExit1.F3.eraseAxis
#print axioms PermExit1.F3.splitAxis
#print axioms PermExit1.F3.Coeff
#print axioms PermExit1.F3.genericRows
#print axioms PermExit1.F3.minor
#print axioms PermExit1.F3.rowAxis
#print axioms PermExit1.F3.colAxis
#print axioms PermExit1.F3.stretchRow
#print axioms PermExit1.F3.stretchCol
#print axioms PermExit1.F3.permEval
#print axioms PermExit1.F3.constantByCols
#print axioms PermExit1.F3.primeMinor
#print axioms PermExit1.F3.genericMatrix
#print axioms PermExit1.F3.minorIdeal
#print axioms PermExit1.F3.minorIdealPrime
#print axioms PermExit1.F3.reduceMinor
#print axioms PermExit1.F3.primeInZero
#print axioms PermExit1.F3.adj_mod_kernel

-- PermExit1/F3Propagation.lean
#print axioms PermExit1.F3.times
#print axioms PermExit1.F3.timesQuad
#print axioms PermExit1.F3.freeTimes
#print axioms PermExit1.F3.timesExpand
#print axioms PermExit1.F3.timesRel
#print axioms PermExit1.F3.propagateMark
#print axioms PermExit1.F3.propagateTo
#print axioms PermExit1.F3.annihilates
#print axioms PermExit1.F3.killsSpace
#print axioms PermExit1.F3.byAxis
#print axioms PermExit1.F3.byDet

-- PermExit1/F3QuinticLead.lean
#print axioms PermExit1.F3.fifthOccurs
#print axioms PermExit1.F3.quint
#print axioms PermExit1.F3.quinticRep

-- PermExit1/F3Rat.lean
#print axioms PermExit1.F3.ratioWeight
#print axioms PermExit1.F3.ratioStep
#print axioms PermExit1.F3.patternRatio
#print axioms PermExit1.F3.etaZ
#print axioms PermExit1.F3.chooseGap
#print axioms PermExit1.F3.rationalZ

-- PermExit1/F3Rect.lean
#print axioms PermExit1.F3.skewChain
#print axioms PermExit1.F3.minorTwo
#print axioms PermExit1.F3.rectExpand
#print axioms PermExit1.F3.rectParallel
#print axioms PermExit1.F3.rectSkew
#print axioms PermExit1.F3.W3

-- PermExit1/F3RectangleTest.lean
#print axioms PermExit1.F3.quadValue
#print axioms PermExit1.F3.quadTest
#print axioms PermExit1.F3.cellValue
#print axioms PermExit1.F3.companion
#print axioms PermExit1.F3.testQuad
#print axioms PermExit1.F3.rectangleValue
#print axioms PermExit1.F3.precedes
#print axioms PermExit1.F3.pairWeight
#print axioms PermExit1.F3.exchangeWeight
#print axioms PermExit1.F3.pairDetect
#print axioms PermExit1.F3.crossFlip
#print axioms PermExit1.F3.offDiagonal
#print axioms PermExit1.F3.mainDiagonal
#print axioms PermExit1.F3.slotSpan
#print axioms PermExit1.F3.edges
#print axioms PermExit1.F3.edgeRead
#print axioms PermExit1.F3.squareRead
#print axioms PermExit1.F3.fullRead
#print axioms PermExit1.F3.slotPairZero
#print axioms PermExit1.F3.spanPairZero

-- PermExit1/F3Rows.lean
#print axioms PermExit1.F3.Combo
#print axioms PermExit1.F3.compatible
#print axioms PermExit1.F3.compatibleCol
#print axioms PermExit1.F3.rowCombo
#print axioms PermExit1.F3.rowApply
#print axioms PermExit1.F3.rowBasis
#print axioms PermExit1.F3.lineSpace
#print axioms PermExit1.F3.linearSlot
#print axioms PermExit1.F3.allCells
#print axioms PermExit1.F3.rowSquare
#print axioms PermExit1.F3.rowExchange
#print axioms PermExit1.F3.rowPack
#print axioms PermExit1.F3.inRowPack
#print axioms PermExit1.F3.colSide
#print axioms PermExit1.F3.colMember
#print axioms PermExit1.F3.rowsTotal
#print axioms PermExit1.F3.lineDim
#print axioms PermExit1.F3.onCross

-- PermExit1/F3Shadow.lean
#print axioms PermExit1.F3.countAbove
#print axioms PermExit1.F3.countBelow
#print axioms PermExit1.F3.shadow₂
#print axioms PermExit1.F3.connected
#print axioms PermExit1.F3.doubleShadow

-- PermExit1/F3Singular.lean
#print axioms PermExit1.F3.Within
#print axioms PermExit1.F3.expandFree
#print axioms PermExit1.F3.weightedDown
#print axioms PermExit1.F3.auxColumn
#print axioms PermExit1.F3.hasDivided
#print axioms PermExit1.F3.auxInj
#print axioms PermExit1.F3.weightedKernel
#print axioms PermExit1.F3.singularKernel

-- PermExit1/F3SourceRead.lean
#print axioms PermExit1.F3.ordinaryRead
#print axioms PermExit1.F3.squareIndex
#print axioms PermExit1.F3.squareSelect
#print axioms PermExit1.F3.absorbSource
#print axioms PermExit1.F3.sourceRead
#print axioms PermExit1.F3.sourceLoss
#print axioms PermExit1.F3.productRead
#print axioms PermExit1.F3.factorSpace
#print axioms PermExit1.F3.productTest
#print axioms PermExit1.F3.letters
#print axioms PermExit1.F3.score
#print axioms PermExit1.F3.sameScore
#print axioms PermExit1.F3.readCoeff
#print axioms PermExit1.F3.leadEqual
#print axioms PermExit1.F3.rejectWord
#print axioms PermExit1.F3.acceptWord
#print axioms PermExit1.F3.lettersHit

-- PermExit1/F3Supports.lean
#print axioms PermExit1.F3.sameAxis
#print axioms PermExit1.F3.noAxisCube
#print axioms PermExit1.F3.supportPair
#print axioms PermExit1.F3.hit
#print axioms PermExit1.F3.extraCell
#print axioms PermExit1.F3.twoCoeff
#print axioms PermExit1.F3.threeCoeff
#print axioms PermExit1.F3.axisBound
#print axioms PermExit1.F3.MinimalDependent
#print axioms PermExit1.F3.coversAxis
#print axioms PermExit1.F3.crossing
#print axioms PermExit1.F3.disjointAxes
#print axioms PermExit1.F3.zeroCell
#print axioms PermExit1.F3.crossZero

-- PermExit1/F3Touch.lean
#print axioms PermExit1.F3.touch
#print axioms PermExit1.F3.touchRank
#print axioms PermExit1.F3.projectAway
#print axioms PermExit1.F3.edgeTouch
#print axioms PermExit1.F3.rowLoss
#print axioms PermExit1.F3.lossKernel
#print axioms PermExit1.F3.lossDim
#print axioms PermExit1.F3.touchLoss
#print axioms PermExit1.F3.touchUnion
#print axioms PermExit1.F3.nestedSimple
#print axioms PermExit1.F3.preliminary
#print axioms PermExit1.F3.quadException19

-- PermExit1/F3Transverse.lean
#print axioms PermExit1.F3.pencil
#print axioms PermExit1.F3.missingRows
#print axioms PermExit1.F3.missingDet
#print axioms PermExit1.F3.blockRow
#print axioms PermExit1.F3.testBlock
#print axioms PermExit1.F3.rowEnum
#print axioms PermExit1.F3.subsetRows
#print axioms PermExit1.F3.transverse

-- PermExit1/F3Tree.lean
#print axioms PermExit1.F3.distinctRowsCols
#print axioms PermExit1.F3.isForestOfThree
#print axioms PermExit1.F3.distinctCells
#print axioms PermExit1.F3.upperZero
#print axioms PermExit1.F3.childCoeff
#print axioms PermExit1.F3.threeEdges

-- PermExit1/F3Vanish.lean
#print axioms PermExit1.F3.vanishes
#print axioms PermExit1.F3.allGrades
#print axioms PermExit1.F3.minorDegree
#print axioms PermExit1.F3.detDegree
#print axioms PermExit1.F3.W1_all
#print axioms PermExit1.F3.W2_all
#print axioms PermExit1.F3.W3_all

-- PermExit1/F3Wedge.lean
#print axioms PermExit1.F3.wedge
#print axioms PermExit1.F3.wedgeRel
#print axioms PermExit1.F3.wedgeMove
#print axioms PermExit1.F3.wedgeShift
#print axioms PermExit1.F3.det3
#print axioms PermExit1.F3.wedgeDet
#print axioms PermExit1.F3.detTranspose
#print axioms PermExit1.F3.W2

-- PermExit1/F3Witness.lean
#print axioms PermExit1.F3.nonzeroWitness
#print axioms PermExit1.F3.witness

-- PermExit1/F3WitnessDim.lean
#print axioms PermExit1.F3.byWord
#print axioms PermExit1.F3.wordLower
#print axioms PermExit1.F3.restrictWord
#print axioms PermExit1.F3.slotIn
#print axioms PermExit1.F3.witnessSpace
#print axioms PermExit1.F3.memWitness
#print axioms PermExit1.F3.inflate
#print axioms PermExit1.F3.inflateBound
#print axioms PermExit1.F3.witnessDim

-- PermExit1/F3Words.lean
#print axioms PermExit1.F3.noGrade
#print axioms PermExit1.F3.capture
#print axioms PermExit1.F3.capture_op
#print axioms PermExit1.F3.word
#print axioms PermExit1.F3.word_op
#print axioms PermExit1.F3.word_zero
#print axioms PermExit1.F3.expandWord
#print axioms PermExit1.F3.killRel
#print axioms PermExit1.F3.skew
#print axioms PermExit1.F3.skew_apply
#print axioms PermExit1.F3.combineSkew
