import YangMills.Gibbs.Towers.TheFunctionalInTheBackgroundGauge
namespace YangMills.Construction.FormOnAFibre
def VertexFunctionsAreEuclidean.Statement : Prop :=
  ∀ L m k j : ℕ, Conventions.IsAdmissibleBlockingFactor L → 0 < m → j ≤ k → Tower.VertexFunctionsEuclidean L m k j
end YangMills.Construction.FormOnAFibre
