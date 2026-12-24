import YangMills.Continuum.Tests.SeparatedTuplesAsListsAndAsMaps
import YangMills.Gibbs.Fields.CutoffLattice
open MeasureTheory
noncomputable section
namespace YangMills.Construction.InfiniteLattice.CutoffRepresentative
open YangMills.Construction.CutoffLattice YangMills.Construction.TupleLists
def centredSmearedField {a : ℝ} (ν : Measure (GaugeField a)) (f : AmbientSpace → ℝ)
    (U : GaugeField a) : ℝ := smearedEnergy f U - ∫ V, smearedEnergy f V ∂ν
def centredProduct (L K : ℕ) (ν : Measure (FieldsAt L K)) (X : TestSpaces.SepTuple) (U : FieldsAt L K) : ℝ :=
  ∏ i, centredSmearedField ν (X.2.1 i) U
def centredProductLinear (L K : ℕ) (ν : Measure (FieldsAt L K)) : SeparatedTuples.FormalSpan →ₗ[ℂ] FieldsAt L K → ℂ :=
  SeparatedTuples.linearExtend fun X U => ((centredProduct L K ν (ofList X) U : ℝ) : ℂ)
end YangMills.Construction.InfiniteLattice.CutoffRepresentative
