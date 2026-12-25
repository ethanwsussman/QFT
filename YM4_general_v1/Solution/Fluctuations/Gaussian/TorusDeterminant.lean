import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Solution.Renormalization.Kernels.FirstStep
import Solution.BlockAverages.Covariance
import Solution.Geometry.Charts.WilsonVariation
import Solution.GaugeFixing.GaugeSlice
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct
noncomputable section
namespace YangMills.GaugeGroups.SimpleModel
open HelixRank Construction TorusFields TorusContours TorusBlocks LatticePaths MomentLaw Tower Matrix
open GaugeDatum.ExponentialLocalCharts
variable (S : SimpleModel)

/-- The adjoint action of a link in the orthonormal colour basis. -/
def linkAdjoint (g : S.D.G) (a b : Fin S.D.dim) : ℝ :=
  S.colour a (S.D.linkMul (S.D.linkMul (S.D.toSpace g) (S.basis b)) (S.D.linkStar (S.D.toSpace g)))

theorem linkAdjoint_one (a b : Fin S.D.dim) :
    S.linkAdjoint 1 a b = if a = b then 1 else 0 := by
  change S.colour a (1 * (S.basis b : S.D.TraceMatrix) * star 1) = _; rw [one_mul, star_one, mul_one]
  exact orthonormal_iff_ite.mp S.basis.orthonormal a b

variable (L n : ℕ) [NeZero n]
local notation "AX" => Fin 4 → S.D.TraceMatrix

end YangMills.GaugeGroups.SimpleModel
end

noncomputable section
namespace YangMills.GaugeGroups.SimpleModel
open HelixRank Construction Tower Matrix Filter Topology
variable (S : SimpleModel) (L n k : ℕ) [NeZero L] [NeZero n] (x y : S.D.traceLieAlgebra)

def fullSaddleDecidable (I J T : Type) [DecidableEq I] [DecidableEq J] [DecidableEq T] :
    DecidableEq ((I ⊕ J) ⊕ T) := inferInstance

local instance torusCoordinatesDecidable :
    DecidableEq ((S.levelColours L n k 0 ⊕ Fin S.D.dim ×
      RunningCouplingSlope.Helix.NoiseJet.Slot (levelBonds L n k) k) ⊕ S.levelColours L n k k) :=
  fullSaddleDecidable _ _ _
