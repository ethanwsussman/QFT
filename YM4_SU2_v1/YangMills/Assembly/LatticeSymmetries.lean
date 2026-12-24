import YangMills.Gibbs.Fields.OpenCylinder.Limit
import YangMills.Gibbs.Fields.FoldInequalityProof
import YangMills.Gibbs.Fields.PositivityAtAMirrorExtendsFromContinuousLocalObservablesProof
import YangMills.Gibbs.Fields.EquilibriumEquationsGaugeInvarianceAndCompactnessProof
import YangMills.Gibbs.Fields.LocalFunctionAndGaugeProperties
import YangMills.Gibbs.Fields.FunctionsStatesSupportsClassesMirrorsAndPeriodGroupsProof
import YangMills.Polymers.Fields.BondsAndCutPlaquettesAtAMirrorProof
import YangMills.Gibbs.Fields.MovesOfBondsSupportsAndPlaquettesProof
import YangMills.Gibbs.Fields.SmearedDensityAndActionOfIsometriesProof
import YangMills.Expansion.SpaceOfConfigurationsAndLatticeIsometriesProof
import YangMills.Gibbs.Fields.TwoWaysOfNamingALatticeMirrorProof
import YangMills.Polymers.Fields.MeasurabilityIsDependenceOnVariablesAtEverySpacingProof
import YangMills.Response.Fields.EquilibriumEquationInAWindowThatEmbedsInATorusProof
import YangMills.Assembly.DensityBounds
namespace YangMills.Construction.TheStatementsProvedTogether.LatticeSymmetries
alias infiniteLattice_field_isometry_properties := InfiniteLattice.FieldSymmetries.symmetryProperties
section
open InfiniteLattice GaugeFieldLinkFamilies MeasurableIffDependsOnlyProof
theorem infinite_lattice_local_function_properties : LocalFunctionPropertiesForAllSpacings :=
  fun _ ha => localFunctionProperties_of ha (linkFamilies_holds ha) (measurableIffDependsOnly_of_pos ha)
theorem plaquette_properties_all_spacings (a : ℝ) (ha : 0 < a) : PlaquetteProperties a :=
  PlaquetteProperties.of_measurableIffDependsOnly ha (measurableIffDependsOnly_of_pos ha)
theorem gibbsSpecification_props_everyMesh : SpecificationPropertiesAtEveryMesh :=
  fun a β ha => WilsonKernelFacts.specificationProperties β
    ⟨linkFamilies_holds ha, plaquette_properties_all_spacings a ha, measurableIffDependsOnly_of_pos ha⟩
theorem infinite_lattice_bond_gauge_basic : ElementaryLatticeFacts := by
  intro a β ha hβ; have localFns := infinite_lattice_local_function_properties a ha
  exact ⟨linkFamilies_holds ha, plaquette_properties_all_spacings a ha, gibbsSpecification_props_everyMesh a β ha,
    localFns, gaugeTransformProperties_holds a, periodicMeasuresCubicInvariance_holds ha,
    measurableIffDependsOnly_of_pos ha, latticeSymmetryProperties_of ha localFns⟩
end
theorem normal_family_reflection_identities : NormalFamilies.ReflectionIdentities.Statement :=
  NormalFamilies.ReflectionIdentities.holds NormalFamilies.Properties.statement_holds infiniteLattice_field_isometry_properties
theorem gibbs_class_gauge_invariant_compact : InfiniteLattice.GibbsClassStructure :=
  InfiniteLattice.GibbsClassProof.gibbsClassStructure
    TheStatementsProvedTogether.cutoff_reflection_configuration_plaquette_energy
    infinite_lattice_bond_gauge_basic infiniteLattice_field_isometry_properties
alias lattice_isometry_action_observables := InfiniteLattice.SymmetryAction.symmetryActionOnObservables
theorem states_weak_compact_invariant : InfiniteLattice.WeakCompactnessAndSymmetryOfStates :=
  InfiniteLattice.WeakCompactness.weakCompactnessAndSymmetryOfStates_holds infinite_lattice_bond_gauge_basic lattice_isometry_action_observables
theorem infinite_lattice_basic_structure : InfiniteLattice.BasicStructure.Statement :=
  InfiniteLattice.BasicStructure.statement_holds states_weak_compact_invariant
    InfiniteLattice.LatticeMirrorNaming.statement_holds infiniteLattice_field_isometry_properties
    infinite_lattice_bond_gauge_basic gibbs_class_gauge_invariant_compact
    NormalFamilies.PeriodLatticeProof.periodLatticeProperties_holds
open PeriodicLattice PeriodicLattice.WilsonWeightGaugeInvariance in
theorem periodic_fields_at_positive_links : CutoffLinks.PeriodicFieldsAtPositiveLinks := fun d => by
  have hL : 1 < d.L := lt_of_lt_of_le (by norm_num) d.isAdmissible.2
  have : Finite d.PeriodicSite := site_finite (by omega : 0 < d.L) d.K
  refine ⟨GradLaplacianCommutation.plaquette_finite, fun P U => plaquetteEnergy_mem_Icc U.2 P, fun v => ?_⟩
  have hm := gaugeFieldOfPositive_mem (opposite_not_positivelyOriented hL d.K.pos) v
  exact ⟨⟨_, hm⟩, fun l => Subtype.ext (gaugeFieldOfPositive_apply_of_pos v l.2), rfl⟩
alias wilsonWeight_gauge_invariant := PeriodicLattice.WilsonWeightGaugeInvariance.statement_holds
alias smeared_energy_isometry_action := InfiniteLattice.SmearedEnergyAndSymmetryAction.main_holds
theorem plaquette_energy_indep_basepoint_orientation : GibbsAtFixedSpacing.FaceEnergyIndependentOfBasepointAndOrientation :=
  GibbsAtFixedSpacing.FaceEnergyInvariance.faceEnergyIndependent_of_plaquetteProperties plaquette_properties_all_spacings
theorem links_cut_plaquettes_at_reflection_plane : NormalFamilies.LinksAndCutPlaquettesAtLevel :=
  NormalFamilies.LevelCuts.linksAndCutPlaquettesAtLevel NormalFamilies.Properties.statement_holds infinite_lattice_bond_gauge_basic
end YangMills.Construction.TheStatementsProvedTogether.LatticeSymmetries

namespace YangMills.Construction.TheStatementsProvedTogether


theorem isometries_transport_links_supports_plaquettes :
    YangMills.Construction.GibbsAtFixedSpacing.SymmetriesTransportLinksSupportsAndPlaquettes :=
  GibbsAtFixedSpacing.symmetriesTransportLinksSupportsAndPlaquettes_holds
    LatticeSymmetries.infiniteLattice_field_isometry_properties
    LatticeSymmetries.plaquette_energy_indep_basepoint_orientation

end YangMills.Construction.TheStatementsProvedTogether

namespace YangMills.Construction.TheStatementsProvedTogether.ReflectionPositivityChain
open YangMills.Construction.TheStatementsProvedTogether.LatticeSymmetries
  (infinite_lattice_bond_gauge_basic normal_family_reflection_identities links_cut_plaquettes_at_reflection_plane)
theorem reflection_positivity_of_local_continuous : InfiniteLattice.ReflectionPositivityExtendsFromLocal :=
  InfiniteLattice.reflectionPositivityExtendsFromLocal_holds
    (GibbsAtFixedSpacing.QuadraticMeanApproximation.regionMeasurableApproximable_of one_pos)
    normal_family_reflection_identities
theorem fold_inequality : NormalFamilies.SymmetricFoldedStateBound :=
  NormalFamilies.OpenCylinder.folded infinite_lattice_bond_gauge_basic
    (isometries_transport_links_supports_plaquettes 1 one_pos) links_cut_plaquettes_at_reflection_plane
end YangMills.Construction.TheStatementsProvedTogether.ReflectionPositivityChain
