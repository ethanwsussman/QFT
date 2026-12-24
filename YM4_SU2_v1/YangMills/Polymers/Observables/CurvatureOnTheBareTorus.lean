import YangMills.Lattice.Coordinates.WilsonGibbsMeasure
import YangMills.Polymers.Observables.ExpansionWeightsAndMeans
noncomputable section
open MeasureTheory
namespace YangMills.Construction.WeightedResponses
open TorusFields
variable {m : ℕ}
def wilsonLaw (β : ℝ) (m : ℕ) [NeZero m] : Measure (TorusField m) := (fieldHaar m).withDensity fun W => ENNReal.ofReal
    (Real.exp (-β * wilsonAction Finset.univ W) / ∫ W', Real.exp (-β * wilsonAction Finset.univ W') ∂(fieldHaar m))
def curvatureObservable [NeZero m] (h : PlaquetteWeight m) (W : TorusField m) : ℝ :=
  ∑ p ∈ plaquettesIn Finset.univ, h p * plaquetteEnergyOf W p
theorem sum_siteResponse_eq_curvatureObservable [NeZero m] (h : PlaquetteWeight m) (W : TorusField m) :
    ∑ y : TorusSite m, siteResponse y W h = curvatureObservable h W := by
  unfold siteResponse curvatureObservable; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_div, sum_vertexMultiplicity_sites]; ring
def connectedCurvature (β : ℝ) (m : ℕ) [NeZero m] {k : ℕ} (h : Fin k → PlaquetteWeight m) : ℂ :=
  Cumulants.mixedCumulant (wilsonLaw β m) fun i => curvatureObservable (h i)
def SupportsSeparated (L t : ℕ) (d : ℝ) (h h' : PlaquetteWeight m) : Prop :=
  ∀ p p' : OrientedPlaquette m, h p.1 ≠ 0 → h' p'.1 ≠ 0 → d ≤ barycentreDist L t p.1 p'.1
end YangMills.Construction.WeightedResponses
end
