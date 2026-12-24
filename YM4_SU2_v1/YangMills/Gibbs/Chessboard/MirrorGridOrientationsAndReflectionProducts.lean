import YangMills.Gibbs.Chessboard.GridsCellsAndCopies
import YangMills.Gibbs.Fields.ResamplingAndCylinderFunctions
import YangMills.Gibbs.Fields.WilsonKernelOnObservables
open MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
namespace YangMills.Construction.MirrorGridsAllSides
abbrev GridSetup : Type := ChessboardTori.ChessboardSetup
def conjFun {X : Type*} (F : X → ℂ) : X → ℂ := fun x => conj (F x)
namespace GridSetup
variable (G : GridSetup)
variable {G} in
def periodicGibbs : Set (Measure G.GaugeField) := InfiniteLattice.periodicGibbsSet G.L G.K G.β
def integralOf (ν : Measure G.GaugeField) (A : G.GaugeField → ℂ) : ℂ := ∫ U, A U ∂ν
end GridSetup
end YangMills.Construction.MirrorGridsAllSides
end
