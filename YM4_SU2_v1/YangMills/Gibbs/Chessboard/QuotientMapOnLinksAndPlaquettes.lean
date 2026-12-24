import YangMills.Gibbs.Chessboard.GridsCellsAndCopies
import YangMills.Gibbs.Fields.WilsonWindowsAndGibbsStates
open Set
namespace YangMills.Construction.ChessboardTori
namespace PeriodSubgroup
variable {D : ChessboardSetup} (P : PeriodSubgroup D)
def LiftIsGaugeField (U : P.GaugeConfig) : Prop := ∀ b : D.Link, P.liftField U b.opposite = (P.liftField U b)⁻¹
open Classical in
noncomputable def liftGaugeField (U : P.GaugeConfig) : D.GaugeField :=
  if h : P.LiftIsGaugeField U then ⟨P.liftField U, h⟩
  else InfiniteLattice.trivialField D.mesh
def ProjMapsFaces : Prop := Function.Surjective P.projFace ∧
  ∀ p : D.Plaquette, P.faceCenter (P.projFace p) = P.proj p.center
def ProjFibresArePeriodOrbits : Prop := ∀ p p' : D.Plaquette,
    P.projFace p = P.projFace p' ↔ ∃ v ∈ D.periodSubgroupOfGrid P.mult, p' = D.shiftPlaquette p v
def LiftMatchesFaces : Prop := (∀ U : P.GaugeConfig, P.LiftIsGaugeField U) ∧ ∀ (U : P.GaugeConfig) (p : D.Plaquette),
    InfiniteLattice.faceEnergy (P.liftGaugeField U) p = P.faceEnergy U (P.projFace p)
end PeriodSubgroup
def ProjOnEdgesAndFaces.Statement : Prop := ∀ (D : ChessboardSetup) (P : PeriodSubgroup D),
    P.ProjMapsFaces ∧ P.ProjFibresArePeriodOrbits ∧ P.LiftMatchesFaces
end YangMills.Construction.ChessboardTori
