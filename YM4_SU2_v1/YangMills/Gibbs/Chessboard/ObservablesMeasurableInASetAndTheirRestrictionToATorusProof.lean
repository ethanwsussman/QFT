import YangMills.Gibbs.Chessboard.ChessboardFunctional
import YangMills.Gibbs.Chessboard.SignsOfPeriodicStatesAgainstTheTori
import YangMills.Gibbs.Fields.LimitsAndPeriodicStates
import YangMills.Gibbs.Reflection.CovarianceAlgebraAndLocalisationOfTheRepresentativesProof
open MeasureTheory Set
namespace YangMills.Construction.ChessboardTori
open InfiniteLattice (AmbientSpace Link GaugeField LinkVariables)
namespace MeasurableObservables
variable {a : ℝ}
theorem eq_on_linksWithin {S : Set AmbientSpace} {U V : GaugeField a}
    (hUV : ∀ l ∈ InfiniteLattice.positiveLinksWithin a S, U l = V l) :
    ∀ l ∈ (InfiniteLattice.linksWithin S : Set (Link a)), U l = V l := fun l hl => by
  rcases InfiniteLattice.mem_positiveLinks_or_opposite_mem l with h₁ | h₁
  · exact hUV l ⟨h₁, hl⟩
  · have hr := hUV l.opposite ⟨h₁, hl.2, hl.1⟩
    have hU := U.2 l.opposite; have hV := V.2 l.opposite
    rw [InfiniteLattice.Link.opposite_opposite] at hU hV; rw [hU, hV, hr]
end MeasurableObservables
end YangMills.Construction.ChessboardTori
