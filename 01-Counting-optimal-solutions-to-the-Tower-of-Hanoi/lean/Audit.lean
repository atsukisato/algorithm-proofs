module

import Solution

-- Solution.lean
#print axioms Hanoi.optimal_count_by_cut
#print axioms Hanoi.P_four_two

-- Hanoi/AllPaths.lean
#print axioms Hanoi.P_counts_all_optimal_paths

-- Hanoi/Asymptotics.lean
#print axioms Hanoi.liminfAbove_implies_limsupAbove
#print axioms Hanoi.bracket_cut
#print axioms Hanoi.constant_brackets

-- Hanoi/Bridge.lean
#print axioms Hanoi.step_iff
#print axioms Hanoi.move_unique
#print axioms Hanoi.mem_paths
#print axioms Hanoi.length_paths
#print axioms Hanoi.nodup_paths
#print axioms Hanoi.optimal_enumeration
#print axioms Hanoi.countAt_pos_iff_finishes
#print axioms Hanoi.shortest_iff_minimum

-- Hanoi/Checkpoint.lean
#print axioms Hanoi.viaSum_le
#print axioms Hanoi.viaSum_eq
#print axioms Hanoi.P_ge_viaSum

-- Hanoi/Counting.lean
#print axioms Hanoi.segment_to_target
#print axioms Hanoi.segment_mul_le
#print axioms Hanoi.ways_through
#print axioms Hanoi.P_ge_through
#print axioms Hanoi.P_ge_three_segments
#print axioms Hanoi.shortest_parts

-- Hanoi/Embedding.lean
#print axioms Hanoi.sum_ofFn_embed
#print axioms Hanoi.segment_embed
#print axioms Hanoi.lift_small_many
#print axioms Hanoi.lift_large_many
#print axioms Hanoi.many_ge_split
#print axioms Hanoi.lift_small
#print axioms Hanoi.lift_large
#print axioms Hanoi.four_ge_split

-- Hanoi/Enclosures.lean
#print axioms Hanoi.tailNumerator42_eq
#print axioms Hanoi.stage42_A_endpoints
#print axioms Hanoi.stage42_C_endpoints
#print axioms Hanoi.stage42_A_enclosure
#print axioms Hanoi.stage42_C_enclosure

-- Hanoi/FourLimits.lean
#print axioms Hanoi.start_four
#print axioms Hanoi.width_four
#print axioms Hanoi.copies_four
#print axioms Hanoi.above_four
#print axioms Hanoi.four_liminf_upper
#print axioms Hanoi.four_limsup_upper
#print axioms Hanoi.root_slack
#print axioms Hanoi.scaled_above
#print axioms Hanoi.four_margin
#print axioms Hanoi.common_margin
#print axioms Hanoi.four_limsup_lower
#print axioms Hanoi.four_liminf_lower
#print axioms Hanoi.four_sharp_asymptotics

-- Hanoi/FourPeg.lean
#print axioms Hanoi.split_lower_of_lengths
#print axioms Hanoi.fourLower_of_lengths
#print axioms Hanoi.four_limits_of_lengths
#print axioms Hanoi.fourStep_of_lengths
#print axioms Hanoi.four_limit_brackets

-- Hanoi/Interior.lean
#print axioms Hanoi.FourStep.lower
#print axioms Hanoi.fourCount_propagates
#print axioms Hanoi.fourMax_interior
#print axioms Hanoi.four_interior_enclosure

-- Hanoi/LengthFormula.lean
#print axioms Hanoi.start_zero
#print axioms Hanoi.start_one
#print axioms Hanoi.start_succ
#print axioms Hanoi.start_add
#print axioms Hanoi.length_split

-- Hanoi/LogProduct.lean
#print axioms Hanoi.split_log_lower
#print axioms Hanoi.split_log_upper

-- Hanoi/LowerAverage.lean
#print axioms Hanoi.lower_average

-- Hanoi/Main.lean
#print axioms Hanoi.split_optimal
#print axioms Hanoi.four_lengths
#print axioms Hanoi.lower_of_lengths
#print axioms Hanoi.recurrence_of_interleavings
#print axioms Hanoi.sharp_of_interleavings
#print axioms Hanoi.park_of_lengths
#print axioms Hanoi.universal_brackets

-- Hanoi/Minimum.lean
#print axioms Hanoi.shortest_exists_of_solution
#print axioms Hanoi.P_pos_iff

-- Hanoi/Model.lean
#print axioms Hanoi.shortest_unique
#print axioms Hanoi.P_eq_countAt
#print axioms Hanoi.P_zero

-- Hanoi/Normalize.lean
#print axioms Hanoi.near_left
#print axioms Hanoi.within_stage

-- Hanoi/Overhead.lean
#print axioms Hanoi.triangle_succ
#print axioms Hanoi.parkBound_length
#print axioms Hanoi.interleaving_exponent
#print axioms Hanoi.interleaving_overhead
#print axioms Hanoi.fourSplit_iff
#print axioms Hanoi.fourStep_of_splitBounds
#print axioms Hanoi.four_stage_enclosures_of_splits

-- Hanoi/Peak.lean
#print axioms Hanoi.log_le_peak
#print axioms Hanoi.peak_step
#print axioms Hanoi.four_peak_bound

-- Hanoi/PolynomialError.lean
#print axioms Hanoi.polynomial_error

-- Hanoi/Positive.lean
#print axioms Hanoi.ways_pos_of_move
#print axioms Hanoi.countAt_three_peg_length_pos
#print axioms Hanoi.P_pos

-- Hanoi/Sharp.lean
#print axioms Hanoi.general_liminf_upper
#print axioms Hanoi.general_limsup_upper
#print axioms Hanoi.general_limsup_lower
#print axioms Hanoi.general_liminf_lower
#print axioms Hanoi.sharp_of_recurrence

-- Hanoi/Stage.lean
#print axioms Hanoi.le_maxThrough
#print axioms Hanoi.maxThrough_attained
#print axioms Hanoi.fourCount_le_max
#print axioms Hanoi.fourMax_attained
#print axioms Hanoi.fourLeft_step
#print axioms Hanoi.fourMax_step
#print axioms Hanoi.four_stage_bounds
#print axioms Hanoi.four_stage_enclosures

-- Hanoi/StageSize.lean
#print axioms Hanoi.copies_add
#print axioms Hanoi.width_add
#print axioms Hanoi.copies_pos
#print axioms Hanoi.copies_large
#print axioms Hanoi.width_mul
#print axioms Hanoi.width_large

-- Hanoi/Tail.lean
#print axioms Hanoi.stageTail_step
#print axioms Hanoi.stageTail_absorb
#print axioms Hanoi.stage_bounds_strong
#print axioms Hanoi.stage_bounds

-- Hanoi/Transfer.lean
#print axioms Hanoi.transfer_upper
#print axioms Hanoi.transfer_lower
#print axioms Hanoi.propagate_witness

-- Hanoi/UpperAverage.lean
#print axioms Hanoi.upper_average
