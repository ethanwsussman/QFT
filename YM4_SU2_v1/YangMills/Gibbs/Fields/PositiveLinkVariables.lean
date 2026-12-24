import YangMills.Gibbs.Fields.PeriodicFieldDescent
import YangMills.Gibbs.Fields.WilsonKernelOnObservables
noncomputable section
open MeasureTheory Set YangMills.Construction.InfiniteLattice

namespace YangMills.Construction.CutoffLinks
structure CutoffData extends Conventions.StandingParameters where
  coupling : ℝ
  coupling_pos : 0 < coupling
namespace CutoffData
variable (d : CutoffData)
abbrev spacing : ℝ := PeriodicLattice.meshSize d.L ((d.K : ℕ) : ℤ)
abbrev PeriodicSite : Type := PeriodicLattice.Site d.L d.m ((d.K : ℕ) : ℤ)
abbrev PeriodicBond : Type := PeriodicLattice.Bond d.L d.m ((d.K : ℕ) : ℤ)
abbrev PeriodicPlaquette : Type := PeriodicLattice.Plaquette d.L d.m ((d.K : ℕ) : ℤ)
abbrev PeriodicFields : Type := PeriodicLattice.CompactGaugeField d.L d.m ((d.K : ℕ) : ℤ)
abbrev projLink (b : Link d.spacing) : d.PeriodicBond := projectLink d.L d.m ((d.K : ℕ) : ℤ) b
abbrev liftField (U : d.PeriodicFields) : GaugeField d.spacing := liftCompactField U
def faceAction (P : d.PeriodicPlaquette) (U : d.PeriodicFields) : ℝ := PeriodicLattice.plaquetteCost U.1 P
end CutoffData
def PeriodicFieldsAtPositiveLinks : Prop := ∀ d : CutoffData, Finite d.PeriodicPlaquette ∧
    (∀ P : d.PeriodicPlaquette, ∀ U : d.PeriodicFields, d.faceAction P U ∈ Icc (0 : ℝ) 2) ∧
    ∀ v : PeriodicLattice.PositivelyOrientedBond d.L d.m ((d.K : ℕ) : ℤ) → Matrices.ComplexMatrix2.specialUnitary,
      ∃ U : d.PeriodicFields, (∀ l, U.linkValue l.1 = v l) ∧ U.1 = PeriodicLattice.gaugeFieldOfPositive v
end YangMills.Construction.CutoffLinks
