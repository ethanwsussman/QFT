import YangMills.Response.Contours.NumbersOfTheStepAreFiniteProof
import YangMills.Expansion.Coupling.CoefficientOfALocalDensityProof
namespace YangMills.Construction.SlopeCoefficient
open TorusFields ExponentialSums

theorem expDecayTorusSumBounded_proof : ExpDecayTorusSumBounded := fun c hc => by
  refine ⟨expLatticeSum c, expLatticeSum_pos hc, fun n _ y => ?_⟩
  simpa only [neg_mul, TorusFields.supDist_comm y] using sum_torus_exp_le hc y
end YangMills.Construction.SlopeCoefficient
