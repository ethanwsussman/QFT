import YangMills.Continuum.Tests.OrthogonalBlockEmbedding
import YangMills.Gibbs.Reflection.LatticeRepresentatives
import YangMills.Gibbs.Geometry.LiftsAndInducedMaps
open Matrix MeasureTheory
namespace YangMills.Construction.OrthogonalAction
open Orthogonal SeparatedTuples
open InfiniteLattice (AmbientSpace)
noncomputable def matMap (Q : orthogonalGroupFour) : AmbientSpace → AmbientSpace := fun x => Q.1 *ᵥ x
end YangMills.Construction.OrthogonalAction
