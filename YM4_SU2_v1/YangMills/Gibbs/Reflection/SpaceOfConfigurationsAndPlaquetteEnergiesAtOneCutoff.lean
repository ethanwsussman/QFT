import YangMills.Lattice.Coordinates.ObservablesAndTestNorms
import YangMills.Gibbs.Coordinates.ActionOnBondsAndPlaquettes
open MeasureTheory Set
namespace YangMills.Construction.ReflectionPositivity.CutoffMirrors
noncomputable def relabelInvert {A A' : Type} (τ : A' ≃ A) (ε : A' → ℤˣ)
    (g : A → Matrices.ComplexMatrix2.specialUnitary) : A' → Matrices.ComplexMatrix2.specialUnitary :=
  fun b' => g (τ b') ^ ((ε b' : ℤˣ) : ℤ)
def RelabelInvertMeasurePreserving : Prop := ∀ (A A' : Type) [Finite A] [Finite A'] (τ : A' ≃ A) (ε : A' → ℤˣ),
    IsHomeomorph (relabelInvert τ ε) ∧ Measure.map (relabelInvert τ ε) (Matrices.ComplexMatrix2.haarPi A) =
        Matrices.ComplexMatrix2.haarPi A'
namespace FieldSpaceAndFaceEnergies
def Statement : Prop := RelabelInvertMeasurePreserving ∧ ∀ (s : Conventions.StandingParameters) (β : ℝ), 0 < β →
      IsProbabilityMeasure (PeriodicLattice.wilsonGibbsMeasure s.L s.m s.K β) ∧
      PeriodicLattice.wilsonGibbsMeasure s.L s.m s.K β
        (PeriodicLattice.compactGaugeFields s.L s.m ((s.K : ℕ) : ℤ))ᶜ = 0 ∧
      ∀ f : s.Torus → ℝ,
        Measurable (fun U : ↥(PeriodicLattice.compactGaugeFields s.L s.m ((s.K : ℕ) : ℤ)) =>
          PeriodicLattice.smearedObservable f U.1) ∧
        TestFunctions.IsBoundedFun fun U : ↥(PeriodicLattice.compactGaugeFields s.L s.m ((s.K : ℕ) : ℤ)) =>
          PeriodicLattice.smearedObservable f U.1
end FieldSpaceAndFaceEnergies
end YangMills.Construction.ReflectionPositivity.CutoffMirrors
