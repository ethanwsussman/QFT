import YangMills.Gibbs.Fields.LatticeMotionsAndHalfSpaces
import YangMills.Gibbs.Reflection.HalfSpacesAndSeparatedTuples
open Filter MeasureTheory Topology
noncomputable section
namespace YangMills.Construction.ReflectionPositivity.ApproximatingSequences
open InfiniteLattice (GaugeField RefinedGaugeField ElementaryPlaquette refinedSpacing
  faceEnergy)
structure LatticeApproximation (L : ℕ) where
  cutoff : ℕ+ → ℕ+
  tendsto_cutoff : Tendsto cutoff atTop atTop
  state : ∀ j, Measure (RefinedGaugeField L (cutoff j))
  isProbabilityMeasure_state : ∀ j, IsProbabilityMeasure (state j)
  offset : ℕ+ → ℝ
namespace LatticeApproximation
variable {L : ℕ} (T : LatticeApproximation L)
section Products
variable {𝕜 : Type*} [RCLike 𝕜]
def smearedField (j : ℕ+) (f : (Fin 4 → ℝ) → 𝕜) (U : RefinedGaugeField L (T.cutoff j)) : 𝕜 :=
  ∑ᶠ p : ElementaryPlaquette (refinedSpacing L (T.cutoff j)), f p.center * ((faceEnergy U p - T.offset j : ℝ) : 𝕜)
def latticeProduct (j : ℕ+) (X : List ((Fin 4 → ℝ) → 𝕜)) (U : RefinedGaugeField L (T.cutoff j)) : 𝕜 :=
  (X.map fun f => T.smearedField j f U).prod
end Products
end LatticeApproximation
end YangMills.Construction.ReflectionPositivity.ApproximatingSequences
