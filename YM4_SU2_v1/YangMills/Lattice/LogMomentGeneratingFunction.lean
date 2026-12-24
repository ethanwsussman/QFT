import YangMills.Lattice.Coordinates.HolomorphyInCoordinates
import YangMills.Lattice.Coordinates.WilsonGibbsMeasure
import YangMills.Foundations.Analysis.BoundedComplexExpectation
open MeasureTheory
noncomputable section
namespace YangMills.Construction.Cumulants
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
def shiftTuple (x : Fin n → Ω → ℝ) (c : Fin n → ℝ) : Fin n → Ω → ℝ := fun i ω => x i ω + c i
def restrictTuple (x : Fin n → Ω → ℝ) (J : Finset (Fin n)) : Fin J.card → Ω → ℝ := fun a => x (J.orderEmbOfFin rfl a)
open Classical in
def finsetMoment (ν : Measure Ω) (x : Fin n → Ω → ℝ) (J : Finset (Fin n)) : ℂ :=
  if J = ∅ then 1 else
    Probability.complexExpectation ν fun ω => ((∏ l ∈ J, x l ω : ℝ) : ℂ)
def finsetCumulant (ν : Measure Ω) (x : Fin n → Ω → ℝ) (J : Finset (Fin n)) : ℂ := mixedCumulant ν (restrictTuple x J)
end YangMills.Construction.Cumulants
