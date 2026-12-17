import PSCCUniformModels
import PSCCUniformPieces
import PSCCUniformCleanup
import PSCCUniformShortModel

namespace PSCC

/-- The uniform large-threshold part of the proof, with no model or
    repair premises left to discharge. -/
theorem pscc_uniform_large_threshold_proved : UniformLargeThreshold :=
  uniform_large_threshold_of_models (196*400+96+1)
    (section4_uniform_model_groups 400 section4_piece_parameters_400_uniform
      (section4_uniform_cleanup 400))
    (paper_uniform_short_interval_cover (196*400+96+1))

/-- The manuscript's simultaneous bound: an absolute C works for every
    0 < δ < 1 and every nonempty finite set of integers. -/
theorem pscc_uniform_bound_proved : UniformBound :=
  uniform_bound_of_large_threshold pscc_uniform_large_threshold_proved

end PSCC
