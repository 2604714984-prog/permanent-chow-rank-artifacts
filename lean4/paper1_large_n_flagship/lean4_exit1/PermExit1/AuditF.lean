module

import PermExit1.F2
import PermExit1.Controls76E
import PermExit1.F4_0
import PermExit1.F4_W
import PermExit1.F4_T
import PermExit1.F4_Chi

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

-- F4All
#print axioms PermExit1.F4_0.pair_act
#print axioms PermExit1.F4_0.legal_transfer
#print axioms PermExit1.F4_0.recovered
#print axioms PermExit1.F4_0.assemble
#print axioms PermExit1.F4_0.line_propagation
#print axioms PermExit1.F4_T.T.columnDegree
#print axioms PermExit1.F4_T.T.allLines

-- F4Axis
#print axioms PermExit1.F4_0.Active
#print axioms PermExit1.F4_0.dir_single
#print axioms PermExit1.F4_0.inactive
#print axioms PermExit1.F4_0.cross
#print axioms PermExit1.F4_0.cross_mem
#print axioms PermExit1.F4_0.cross_hit
#print axioms PermExit1.F4_0.active_exists

-- F4Budget
#print axioms PermExit1.F4_W.sumArm
#print axioms PermExit1.F4_W.Source
#print axioms PermExit1.F4_W.density
#print axioms PermExit1.F4_W.endCost
#print axioms PermExit1.F4_W.baseCost
#print axioms PermExit1.F4_W.stepCost
#print axioms PermExit1.F4_W.arm_bound

-- F4Char
#print axioms PermExit1.F4_Chi.Char.chi
#print axioms PermExit1.F4_Chi.Char.flip_chi
#print axioms PermExit1.F4_Chi.Char.orthogonal
#print axioms PermExit1.F4_Chi.Char.rowCounts
#print axioms PermExit1.F4_Chi.Char.counts_realize
#print axioms PermExit1.F4_Chi.Char.eraseFirst
#print axioms PermExit1.F4_Chi.Char.erase_bijective
#print axioms PermExit1.F4_Chi.Char.count_word
#print axioms PermExit1.F4_Chi.Char.sign_first
#print axioms PermExit1.F4_Chi.Char.word_indices
#print axioms PermExit1.F4_Chi.Char.words

-- F4Column
#print axioms PermExit1.F4_0.OneColumn
#print axioms PermExit1.F4_0.ColumnSlots
#print axioms PermExit1.F4_0.SameColumn
#print axioms PermExit1.F4_0.pos_surj
#print axioms PermExit1.F4_0.entry_ne
#print axioms PermExit1.F4_0.column_entry
#print axioms PermExit1.F4_0.lower_zero
#print axioms PermExit1.F4_0.power_op
#print axioms PermExit1.F4_0.first_kill
#print axioms PermExit1.F4_0.single_support
#print axioms PermExit1.F4_0.column_slots

-- F4Common
#print axioms PermExit1.F4_Chi.Kernel.test_extend
#print axioms PermExit1.F4_Chi.Kernel.gap
#print axioms PermExit1.F4_Chi.Kernel.gap_const
#print axioms PermExit1.F4_Chi.Kernel.gap_column

-- F4Compare
#print axioms PermExit1.F4_0.pairVal_cell
#print axioms PermExit1.F4_0.pairVal_sub
#print axioms PermExit1.F4_0.rect_mem
#print axioms PermExit1.F4_0.sym_equal
#print axioms PermExit1.F4_0.Alignment.proj
#print axioms PermExit1.F4_0.Alignment.base_proj
#print axioms PermExit1.F4_0.Alignment.proj_eq
#print axioms PermExit1.F4_0.Alignment.compare
#print axioms PermExit1.F4_0.Alignment.symSame
#print axioms PermExit1.F4_0.Alignment.variation
#print axioms PermExit1.F4_0.Alignment.vary

-- F4Complete
#print axioms PermExit1.F4_0.All
#print axioms PermExit1.F4_0.PairwiseNonproportional
#print axioms PermExit1.F4_0.complete_of_lines
#print axioms PermExit1.F4_0.sum_spaces
#print axioms PermExit1.F4_T.T.complete
#print axioms PermExit1.F4_T.T.zeroSource

-- F4Connect
#print axioms PermExit1.F4_0.Connected
#print axioms PermExit1.F4_0.block_decomp
#print axioms PermExit1.F4_0.split_cells
#print axioms PermExit1.F4_0.no_split
#print axioms PermExit1.F4_0.propagate

-- F4Coords
#print axioms PermExit1.F4_Chi.Kernel.plus
#print axioms PermExit1.F4_Chi.Kernel.normal
#print axioms PermExit1.F4_Chi.Kernel.split_expansion
#print axioms PermExit1.F4_Chi.Kernel.hat
#print axioms PermExit1.F4_Chi.Kernel.hat_const
#print axioms PermExit1.F4_Chi.Kernel.rigidity
#print axioms PermExit1.F4_Chi.Kernel.CommonVector
#print axioms PermExit1.F4_Chi.Kernel.tangentRow
#print axioms PermExit1.F4_Chi.Kernel.Coordinates
#print axioms PermExit1.F4_Chi.Kernel.unique_normal
#print axioms PermExit1.F4_Chi.Kernel.coordinates
#print axioms PermExit1.F4_Chi.Kernel.tanCoordinates

-- F4Core
#print axioms PermExit1.F4_0.FullAt
#print axioms PermExit1.F4_0.Full
#print axioms PermExit1.F4_0.Z
#print axioms PermExit1.F4_0.Pspace
#print axioms PermExit1.F4_0.Span
#print axioms PermExit1.F4_0.Same
#print axioms PermExit1.F4_0.prior
#print axioms PermExit1.F4_0.vInc
#print axioms PermExit1.F4_0.bInc
#print axioms PermExit1.F4_0.First
#print axioms PermExit1.F4_0.LineData
#print axioms PermExit1.F4_0.Line
#print axioms PermExit1.F4_0.Complete
#print axioms PermExit1.F4_0.pos
#print axioms PermExit1.F4_0.sign_entry
#print axioms PermExit1.F4_0.sign_ne
#print axioms PermExit1.F4_0.linear_substitute
#print axioms PermExit1.F4_0.match_factor
#print axioms PermExit1.F4_0.slot_match
#print axioms PermExit1.F4_0.uniqueSlots

-- F4Dual
#print axioms PermExit1.F4_0.pairVal
#print axioms PermExit1.F4_0.pairVal_eq
#print axioms PermExit1.F4_0.pairVal_scale
#print axioms PermExit1.F4_0.compare_read
#print axioms PermExit1.F4_0.Alignment
#print axioms PermExit1.F4_0.Alignment.slot
#print axioms PermExit1.F4_0.Alignment.tracked
#print axioms PermExit1.F4_0.Alignment.equal
#print axioms PermExit1.F4_T.T.alignment_exists
#print axioms PermExit1.F4_T.T.rowDual

-- F4Edge
#print axioms PermExit1.F4_0.others
#print axioms PermExit1.F4_0.blockRead
#print axioms PermExit1.F4_0.Edge
#print axioms PermExit1.F4_0.InvertibleEdges
#print axioms PermExit1.F4_0.SameOnEdges
#print axioms PermExit1.F4_0.mem_if_read
#print axioms PermExit1.F4_0.block_iso
#print axioms PermExit1.F4_0.invertible_edges
#print axioms PermExit1.F4_0.detect_cubic
#print axioms PermExit1.F4_0.edge_same

-- F4Exclude
#print axioms PermExit1.F4_W.W.sliceMap
#print axioms PermExit1.F4_W.W.slice_rank
#print axioms PermExit1.F4_W.W.slice_le
#print axioms PermExit1.F4_W.W.equal_slice
#print axioms PermExit1.F4_W.W.proportional
#print axioms PermExit1.F4_W.W.independent
#print axioms PermExit1.F4_W.W.low_zero
#print axioms PermExit1.F4_W.W.noHigh

-- F4Exhaust
#print axioms PermExit1.F4_0.column_independent
#print axioms PermExit1.F4_0.line_columns
#print axioms PermExit1.F4_0.line_full

-- F4Expand
#print axioms PermExit1.F4_Chi.Kernel.factor
#print axioms PermExit1.F4_Chi.Kernel.omitCol
#print axioms PermExit1.F4_Chi.Kernel.factor_mul
#print axioms PermExit1.F4_Chi.Kernel.factor_deriv
#print axioms PermExit1.F4_Chi.Kernel.Repl
#print axioms PermExit1.F4_Chi.Kernel.expand
#print axioms PermExit1.F4_Chi.Kernel.expand_add
#print axioms PermExit1.F4_Chi.Kernel.expand_smul
#print axioms PermExit1.F4_Chi.Kernel.expansion
#print axioms PermExit1.F4_Chi.Kernel.atGrid
#print axioms PermExit1.F4_Chi.Kernel.dot
#print axioms PermExit1.F4_Chi.Kernel.replaceVal
#print axioms PermExit1.F4_Chi.Kernel.holes
#print axioms PermExit1.F4_Chi.Kernel.at_expand
#print axioms PermExit1.F4_Chi.Kernel.pairGrid
#print axioms PermExit1.F4_Chi.Kernel.hole_pair
#print axioms PermExit1.F4_Chi.Kernel.missing
#print axioms PermExit1.F4_Chi.Kernel.off_test

-- F4First
#print axioms PermExit1.F4_0.totals
#print axioms PermExit1.F4_0.first_total
#print axioms PermExit1.F4_0.zero_rank
#print axioms PermExit1.F4_0.zeroSource

-- F4Frame
#print axioms PermExit1.F4_0.dir_read
#print axioms PermExit1.F4_0.dir_coeff
#print axioms PermExit1.F4_0.radical
#print axioms PermExit1.F4_0.row_iso
#print axioms PermExit1.F4_0.row_basis
#print axioms PermExit1.F4_0.row_match

-- F4Full
#print axioms PermExit1.F4_0.slot_dual
#print axioms PermExit1.F4_0.slot_letter
#print axioms PermExit1.F4_0.slot_word
#print axioms PermExit1.F4_0.embed_single
#print axioms PermExit1.F4_0.full_phi
#print axioms PermExit1.F4_0.no_rad
#print axioms PermExit1.F4_0.full_rank
#print axioms PermExit1.F4_0.full_read

-- F4Hit
#print axioms PermExit1.F4_W.IndependentUpTo
#print axioms PermExit1.F4_W.subspace
#print axioms PermExit1.F4_W.SubprodSpan
#print axioms PermExit1.F4_W.outside
#print axioms PermExit1.F4_W.map_form
#print axioms PermExit1.F4_W.hits
#print axioms PermExit1.F4_W.hit_iff
#print axioms PermExit1.F4_W.bottom_hits
#print axioms PermExit1.F4_W.unique_gain
#print axioms PermExit1.F4_W.descent
#print axioms PermExit1.F4_W.W.hit

-- F4Images
#print axioms PermExit1.F4_Chi.Kernel.T
#print axioms PermExit1.F4_Chi.Kernel.total
#print axioms PermExit1.F4_Chi.Kernel.ZeroSum
#print axioms PermExit1.F4_Chi.Kernel.diagonal
#print axioms PermExit1.F4_Chi.Kernel.Y
#print axioms PermExit1.F4_Chi.Kernel.finiteT
#print axioms PermExit1.F4_Chi.Kernel.finiteY
#print axioms PermExit1.F4_Chi.Kernel.inclusion
#print axioms PermExit1.F4_Chi.Kernel.tangent_image
#print axioms PermExit1.F4_Chi.Kernel.addImages
#print axioms PermExit1.F4_Chi.Kernel.Rel
#print axioms PermExit1.F4_Chi.Kernel.family
#print axioms PermExit1.F4_Chi.Kernel.standard
#print axioms PermExit1.F4_Chi.Kernel.Delta
#print axioms PermExit1.F4_Chi.Kernel.delta
#print axioms PermExit1.F4_Chi.Kernel.graded_tangent
#print axioms PermExit1.F4_Chi.Kernel.sumT
#print axioms PermExit1.F4_Chi.Kernel.sumY
#print axioms PermExit1.F4_Chi.Kernel.ker_sumT
#print axioms PermExit1.F4_Chi.Kernel.ker_sumY
#print axioms PermExit1.F4_Chi.Kernel.images
#print axioms PermExit1.F4_Chi.Kernel.twist_deriv
#print axioms PermExit1.F4_Chi.Kernel.twist_gen
#print axioms PermExit1.F4_Chi.Kernel.twist_T
#print axioms PermExit1.F4_Chi.Kernel.swap
#print axioms PermExit1.F4_Chi.Kernel.twist_diag
#print axioms PermExit1.F4_Chi.Kernel.twist_Y

-- F4Integral
#print axioms PermExit1.F4_T.T.prolong
#print axioms PermExit1.F4_T.T.prolong_d
#print axioms PermExit1.F4_T.T.prolong_hom
#print axioms PermExit1.F4_T.T.quad_lift
#print axioms PermExit1.F4_T.T.extend_letters
#print axioms PermExit1.F4_T.T.Closed
#print axioms PermExit1.F4_T.T.integrate

-- F4Isolate
#print axioms PermExit1.F4_W.pred_iff
#print axioms PermExit1.F4_W.split_order
#print axioms PermExit1.F4_W.phi_zero
#print axioms PermExit1.F4_W.max_read
#print axioms PermExit1.F4_W.assign_high
#print axioms PermExit1.F4_W.rest
#print axioms PermExit1.F4_W.Isolator
#print axioms PermExit1.F4_W.W.isolate

-- F4Lines
#print axioms PermExit1.F4_0.Alignment.row_sign
#print axioms PermExit1.F4_0.Alignment.lines
#print axioms PermExit1.F4_T.T.linesD

-- F4Low
#print axioms PermExit1.F4_W.front
#print axioms PermExit1.F4_W.low_induction
#print axioms PermExit1.F4_W.low_p
#print axioms PermExit1.F4_W.Joint
#print axioms PermExit1.F4_W.low_h
#print axioms PermExit1.F4_W.joint_mul
#print axioms PermExit1.F4_W.low_pass

-- F4Matrix
#print axioms PermExit1.F4_T.T.spare
#print axioms PermExit1.F4_T.T.FrameBasis
#print axioms PermExit1.F4_T.T.PairSym
#print axioms PermExit1.F4_T.T.Monomial
#print axioms PermExit1.F4_T.T.distinct_support
#print axioms PermExit1.F4_T.T.congruence
#print axioms PermExit1.F4_T.T.thirdIndex
#print axioms PermExit1.F4_T.T.test_sym
#print axioms PermExit1.F4_T.T.reference

-- F4Normalize
#print axioms PermExit1.F4_Chi.Kernel.transfer
#print axioms PermExit1.F4_Chi.Kernel.Frame
#print axioms PermExit1.F4_Chi.Kernel.normalFrame
#print axioms PermExit1.F4_Chi.Kernel.Frame.eT
#print axioms PermExit1.F4_Chi.Kernel.Frame.eY
#print axioms PermExit1.F4_Chi.Kernel.compatible
#print axioms PermExit1.F4_Chi.Kernel.normalize

-- F4Off
#print axioms PermExit1.F4_Chi.Kernel.Vanish
#print axioms PermExit1.F4_Chi.Kernel.OffColumnZero
#print axioms PermExit1.F4_Chi.Kernel.quadratic_zero
#print axioms PermExit1.F4_Chi.Kernel.grid_zero
#print axioms PermExit1.F4_Chi.Kernel.off_zero
#print axioms PermExit1.F4_Chi.Kernel.ratio
#print axioms PermExit1.F4_Chi.Kernel.at_word
#print axioms PermExit1.F4_Chi.Kernel.twoWord
#print axioms PermExit1.F4_Chi.Kernel.pair_word

-- F4Order
#print axioms PermExit1.F4_W.Ends
#print axioms PermExit1.F4_W.Ends.rn
#print axioms PermExit1.F4_W.Ends.pn
#print axioms PermExit1.F4_W.Ends.endAt
#print axioms PermExit1.F4_W.Ordered
#print axioms PermExit1.F4_W.predSet
#print axioms PermExit1.F4_W.height
#print axioms PermExit1.F4_W.Xi
#print axioms PermExit1.F4_W.slack
#print axioms PermExit1.F4_W.WOrder
#print axioms PermExit1.F4_W.W.cost_mono
#print axioms PermExit1.F4_W.W.everyArrow
#print axioms PermExit1.F4_W.W.evenSource

-- F4Pair
#print axioms PermExit1.F4_Chi.Kernel.rest
#print axioms PermExit1.F4_Chi.Kernel.third
#print axioms PermExit1.F4_Chi.Kernel.three_zero
#print axioms PermExit1.F4_Chi.Kernel.col
#print axioms PermExit1.F4_Chi.Kernel.spot
#print axioms PermExit1.F4_Chi.Kernel.col_spot
#print axioms PermExit1.F4_Chi.Kernel.tailProd
#print axioms PermExit1.F4_Chi.Kernel.flip_weight
#print axioms PermExit1.F4_Chi.Kernel.flip_const
#print axioms PermExit1.F4_Chi.Kernel.pair_constant

-- F4Project
#print axioms PermExit1.F4_T.T.Partition
#print axioms PermExit1.F4_T.T.InternalDirectSum
#print axioms PermExit1.F4_T.T.exists_project
#print axioms PermExit1.F4_T.T.projection
#print axioms PermExit1.F4_T.T.adjoint
#print axioms PermExit1.F4_T.T.adjoint_term
#print axioms PermExit1.F4_T.T.project_scalar
#print axioms PermExit1.F4_T.T.project_sum
#print axioms PermExit1.F4_T.T.nonzero_polar
#print axioms PermExit1.F4_T.T.integrable

-- F4Ranks
#print axioms PermExit1.F4_0.zRank
#print axioms PermExit1.F4_0.kRank
#print axioms PermExit1.F4_0.contactRank
#print axioms PermExit1.F4_0.loss
#print axioms PermExit1.F4_0.balanceRanks
#print axioms PermExit1.F4_0.z_add
#print axioms PermExit1.F4_0.k_add
#print axioms PermExit1.F4_0.mem_IF
#print axioms PermExit1.F4_0.if_anti
#print axioms PermExit1.F4_0.descend_ann
#print axioms PermExit1.F4_0.loss_zero
#print axioms PermExit1.F4_0.polar_inc
#print axioms PermExit1.F4_0.polar_eq
#print axioms PermExit1.F4_0.p_one
#print axioms PermExit1.F4_T.T.contact
#print axioms PermExit1.F4_T.T.start

-- F4Read
#print axioms PermExit1.F4_0.pair_zero
#print axioms PermExit1.F4_0.cell_read
#print axioms PermExit1.F4_0.dir
#print axioms PermExit1.F4_0.row
#print axioms PermExit1.F4_0.row_apply
#print axioms PermExit1.F4_0.row_single
#print axioms PermExit1.F4_0.quad
#print axioms PermExit1.F4_0.quad_read
#print axioms PermExit1.F4_0.quad_mem
#print axioms PermExit1.F4_0.span_detect
#print axioms PermExit1.F4_0.span_entry

-- F4Recover
#print axioms PermExit1.F4_0.Rectangles
#print axioms PermExit1.F4_0.RowPairs
#print axioms PermExit1.F4_0.Legal
#print axioms PermExit1.F4_0.derivative_slots
#print axioms PermExit1.F4_0.second_slots
#print axioms PermExit1.F4_0.sign_legal
#print axioms PermExit1.F4_0.Aligned
#print axioms PermExit1.F4_0.read_pairs
#print axioms PermExit1.F4_0.sign_vector

-- F4Rigidity
#print axioms PermExit1.F4_W.Delta
#print axioms PermExit1.F4_W.exists_delta
#print axioms PermExit1.F4_W.subprod_ne
#print axioms PermExit1.F4_W.commute
#print axioms PermExit1.F4_W.rigid

-- F4Row
#print axioms PermExit1.F4_Chi.Kernel.rowAct
#print axioms PermExit1.F4_Chi.Kernel.rowAct_mul
#print axioms PermExit1.F4_Chi.Kernel.rowAct_X
#print axioms PermExit1.F4_Chi.Kernel.rowAct_target
#print axioms PermExit1.F4_Chi.Kernel.diag_base
#print axioms PermExit1.F4_Chi.Kernel.canonical
#print axioms PermExit1.F4_Chi.Kernel.canon_off
#print axioms PermExit1.F4_Chi.Kernel.canon_ratio
#print axioms PermExit1.F4_Chi.Kernel.canon_expand
#print axioms PermExit1.F4_Chi.Kernel.rowAct_at
#print axioms PermExit1.F4_Chi.Kernel.base_at
#print axioms PermExit1.F4_Chi.Kernel.row_inj
#print axioms PermExit1.F4_Chi.Kernel.action
#print axioms PermExit1.F4_Chi.Kernel.action_eq
#print axioms PermExit1.F4_Chi.Kernel.param
#print axioms PermExit1.F4_Chi.Kernel.row_relation

-- F4Shadow
#print axioms PermExit1.F4_0.pivots
#print axioms PermExit1.F4_0.pivot_iff
#print axioms PermExit1.F4_0.pivot_count
#print axioms PermExit1.F4_0.shadow
#print axioms PermExit1.F4_0.pivot_shadow
#print axioms PermExit1.F4_0.DoubleShadow
#print axioms PermExit1.F4_0.strictArrow

-- F4Slice
#print axioms PermExit1.F4_W.rank_top
#print axioms PermExit1.F4_W.local_indep
#print axioms PermExit1.F4_W.act_slice
#print axioms PermExit1.F4_W.single_slice

-- F4Subset
#print axioms PermExit1.F4_0.prescribed
#print axioms PermExit1.F4_0.subset_step
#print axioms PermExit1.F4_0.normalized
#print axioms PermExit1.F4_0.span_z
#print axioms PermExit1.F4_0.BasisBlocks
#print axioms PermExit1.F4_0.tuple_dim
#print axioms PermExit1.F4_0.extract_blocks

-- F4Test
#print axioms PermExit1.F4_0.rect
#print axioms PermExit1.F4_0.test_cells
#print axioms PermExit1.F4_0.test_rect
#print axioms PermExit1.F4_0.test_out
#print axioms PermExit1.F4_0.coords1
#print axioms PermExit1.F4_0.expand1
#print axioms PermExit1.F4_0.test_one
#print axioms PermExit1.F4_0.cell_center

-- F4Transform
#print axioms PermExit1.F4_Chi.turn
#print axioms PermExit1.F4_Chi.rotate
#print axioms PermExit1.F4_Chi.twist
#print axioms PermExit1.F4_Chi.twist_X
#print axioms PermExit1.F4_Chi.twist_inv
#print axioms PermExit1.F4_Chi.changeVars
#print axioms PermExit1.F4_Chi.base
#print axioms PermExit1.F4_Chi.base_eq
#print axioms PermExit1.F4_Chi.twist_base
#print axioms PermExit1.F4_Chi.twist_target
#print axioms PermExit1.F4_Chi.G_ne
#print axioms PermExit1.F4_Chi.weight_ne
#print axioms PermExit1.F4_Chi.selector
#print axioms PermExit1.F4_Chi.select_base
#print axioms PermExit1.F4_Chi.base_free

-- F4Transport
#print axioms PermExit1.F4_W.low_one
#print axioms PermExit1.F4_W.scale_slice
#print axioms PermExit1.F4_W.compare_slices
#print axioms PermExit1.F4_W.exchange
#print axioms PermExit1.F4_W.W.transport

-- F4Weight
#print axioms PermExit1.F4_Chi.Char.weight
#print axioms PermExit1.F4_Chi.Char.law

-- F4_0
#print axioms PermExit1.F4_0.WeightLaw

-- F4_Chi
#print axioms PermExit1.F4_Chi.Kernel.dim_zeroSum
#print axioms PermExit1.F4_Chi.Kernel.embed
#print axioms PermExit1.F4_Chi.Kernel.embed_inj
#print axioms PermExit1.F4_Chi.Kernel.witness
#print axioms PermExit1.F4_Chi.Kernel.witness_inj
#print axioms PermExit1.F4_Chi.Kernel.probe
#print axioms PermExit1.F4_Chi.Kernel.inj_zero
#print axioms PermExit1.F4_Chi.Kernel.basisEquiv
#print axioms PermExit1.F4_Chi.Kernel.upper
#print axioms PermExit1.F4_Chi.Kernel.dimensions
#print axioms PermExit1.F4_Chi.Kernel.joint
#print axioms PermExit1.F4_Chi.Kernel.torus
#print axioms PermExit1.F4_Chi.Kernel.tangent

-- F4_T
#print axioms PermExit1.F4_T.T.oneSource
#print axioms PermExit1.F4_T.T.commonKernel

-- F4_W
#print axioms PermExit1.F4_W.W.oddBlocks
#print axioms PermExit1.F4_W.W.axis
#print axioms PermExit1.F4_W.W.lines
#print axioms PermExit1.F4_W.W.weights
