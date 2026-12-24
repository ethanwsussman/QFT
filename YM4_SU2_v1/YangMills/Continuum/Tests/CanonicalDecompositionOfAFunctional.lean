import YangMills.Gibbs.Tests.PlateauOfAFunctionOnTuples
open Filter MeasureTheory Topology
noncomputable section
namespace YangMills.Construction.SeparatedTuples
structure DecompositionData where
  space : Type
  [topologicalSpace : TopologicalSpace space] [measurableSpace : MeasurableSpace space]
  [borelSpace : BorelSpace space]
  law : Measure space
  comp : space → TupleFunctional
attribute [instance] DecompositionData.topologicalSpace DecompositionData.measurableSpace
  DecompositionData.borelSpace
namespace DecompositionData
structure IsMixtureOf (A : DecompositionData) (σ : TupleFunctional) : Prop where
  compact : CompactSpace A.space
  isProb : IsProbabilityMeasure A.law
  fullSupport : A.law.IsOpenPosMeasure
  continuous_comp : ∀ X : SepTuple, Continuous fun ξ => A.comp ξ X
  integral_comp : ∀ X : SepTuple, ∫ ξ, A.comp ξ X ∂A.law = σ X
end DecompositionData
end YangMills.Construction.SeparatedTuples
