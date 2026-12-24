import YangMills.Gibbs.Tests.RegularityAndSupportsOfTheUnitKernelsProof
import YangMills.Gibbs.Geometry.SeparatedTuplesAndIsometries
import YangMills.Gibbs.Fields.SmearedDensityAndActionOfIsometries
import YangMills.Polymers.States.DominationOnTheLeastTorusProof
import YangMills.Polymers.Observables.WilsonResponses
import YangMills.Polymers.Observables.ChainStatesAndDensities

namespace YangMills.Construction.StateLaws
open InfiniteLattice (AmbientSpace)
open TorusMetric
lemma abs_apply_le_euclid (v : AmbientSpace) (μ : Fin 4) : |v μ| ≤ euclidNormVec v := by apply Parametrix.UnitKernelSupport.abs_apply_le_euclidNormVec
end YangMills.Construction.StateLaws
