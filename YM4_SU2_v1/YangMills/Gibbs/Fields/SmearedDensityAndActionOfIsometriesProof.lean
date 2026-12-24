import YangMills.Gibbs.Fields.SmearedDensityAndActionOfIsometries
import YangMills.Gibbs.Fields.FunctionsOfSomeOfTheBondsAndClassesStableUnderBoundedLimitsProof
open MeasureTheory Set
namespace YangMills.Construction.InfiniteLattice.SmearedEnergyAndSymmetryAction
open FieldsAtSpacing.LinkFunctions
theorem main_holds : Main := fun a ha f hf => by
  have h : {p : ElementaryPlaquette a | f p.center ≠ 0}.Finite :=
    (finite_plaquettes_center_mem ha hf.2.2.isCompact.isBounded).subset fun _ hp => subset_tsupport f hp
  exact ⟨h, smearedEnergy_eq_finsetSum h,
    IsBoundedObservable.of_continuous (Complex.continuous_ofReal.comp (continuous_smearedEnergy h))⟩
end YangMills.Construction.InfiniteLattice.SmearedEnergyAndSymmetryAction
