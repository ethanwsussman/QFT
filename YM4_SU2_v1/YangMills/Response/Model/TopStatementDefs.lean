import YangMills.Response.Observables.PairsAtALevel
import YangMills.Response.Observables.TowerAtTheParameters
import YangMills.Lattice.Coordinates.ToriLatticesNormsAndFunctionsOfFinitelyManyVariables
import YangMills.Response.Model.TheoremOverASystemWithFiveBounds
import YangMills.Response.Model.BoundedRuns
import YangMills.Response.Correlations.CyclicFormulaOfTheLaw
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
open scoped ContDiff

namespace YangMills.Construction.TotalDensitySystem
def BoundedDatum (ℓ : TorusLumps.StepParameters) (Bs g : ℝ) (K : ℕ) (β : ℝ) : Prop :=
  TotalDensities.BoundedRun ℓ Bs g K β
def BoundedPair (ℓ : TorusLumps.StepParameters) (Bs g : ℝ) (K : ℕ+) (β : ℝ) : Prop := BoundedDatum ℓ Bs g K β
structure FlowAsymptotics (ℓ : TorusLumps.StepParameters) (Bs g : ℝ) : Prop where
  asymptotically_free : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ (K : ℕ) (β : ℝ), 1 ≤ K → BoundedDatum ℓ Bs g K β →
    |β / Real.log (1 / PeriodicLattice.meshSize ℓ.side (K : ℤ)) - SystemsWithFiveBounds.asymptoticFreedomSlope| ≤ δ K
def HasVolumeFirstLimits (ℓ : TorusLumps.StepParameters) (Bs g : ℝ) : Prop :=
  ∀ Q : SystemsWithFiveBounds.PairSequence ℓ.side (BoundedPair ℓ Bs g), ∃ (φ : ℕ+ → ℕ+)
    (hφ : Tendsto φ atTop atTop) (S : LimitTheorem.CumulantFamily), StrictMono φ ∧ (Q.subseq φ hφ).Defines S
end YangMills.Construction.TotalDensitySystem

namespace YangMills.Construction.TotalDensities
def dyadicRescale {n : ℕ} (i : ℕ) (f : Fin n → (Fin 4 → ℝ) → ℝ) : Fin n → (Fin 4 → ℝ) → ℝ :=
  fun k x => f k ((2 : ℝ) ^ i • x)
def shortDistanceLimit {n : ℕ} [NeZero n] (f : Fin n → (Fin 4 → ℝ) → ℝ) : ℝ :=
  CyclicFormula.cyclicMomentFormula n fun k x => f k (WithLp.ofLp x)
structure ShortDistanceLimitNonGaussian : Prop where
  two_pos : ∃ X : TestSpaces.SepTupleOfCard 2, (∀ i, ContDiff ℝ ∞ (X.1 i)) ∧ 0 < shortDistanceLimit X.1
  four_pos : ∃ X : TestSpaces.SepTupleOfCard 4, (∀ i, ContDiff ℝ ∞ (X.1 i)) ∧ 0 < shortDistanceLimit X.1
end YangMills.Construction.TotalDensities
