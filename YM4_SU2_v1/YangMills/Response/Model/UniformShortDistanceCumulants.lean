import YangMills.Response.MultilinearityAndInversionOfTheConnectedFunctionsProof
import YangMills.Response.Model.TopStatementDefs
import YangMills.Response.Coupling.TrajectoryParameters

open Filter MeasureTheory Set
open scoped Topology

namespace YangMills.Construction.TotalDensitySystem
open LimitTheorem

def ShortDistanceMixture (S : CumulantFamily) : Prop := ∀ (n : ℕ) [NeZero n], 2 ≤ n → n ≤ 8 →
    ∀ (X : TestSpaces.SepTupleOfCard n) (Y : ℕ → TestSpaces.SepTupleOfCard n), (∀ i, (Y i).1 =
    TotalDensities.dyadicRescale i X.1) → Tendsto (fun p => (TrajectoryData.logSlope * Real.log ((2 : ℝ) ^ p)) ^ n *
    connectedFn (centredOf S) (Y p)) atTop (𝓝 (TotalDensities.shortDistanceLimit X.1))

end YangMills.Construction.TotalDensitySystem
