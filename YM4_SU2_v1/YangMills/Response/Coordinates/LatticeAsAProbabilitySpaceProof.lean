import YangMills.Gibbs.Coordinates.BondsOfTheTorusLatticeAndThePeriodicExtension
import YangMills.Lattice.Coordinates.LatticeAsAProbabilitySpace
import YangMills.Response.Bounds.TentsOfASmallSideProof
import YangMills.Continuum.Geometry.GeometryAndFreeKernelOfATestPairProof
open MeasureTheory Set
noncomputable section
namespace YangMills.Construction.LatticeProbability.ProbabilitySpaceProof
open YangMills.Construction.Probability (IsBoundedRealRV)
section Carried
variable {X : Type*} [MeasurableSpace X] {S : Set X}
theorem integral_eq_integral_comap_subtype {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hS : MeasurableSet S)
    (ν : Measure X) (hnull : ν Sᶜ = 0) (G : X → E) : ∫ x, G x ∂ν = ∫ u : S, G u ∂(ν.comap Subtype.val) := by
  rw [integral_subtype_comap hS G, Measure.restrict_eq_self_of_ae_mem]
  exact measure_eq_zero_iff_ae_notMem.1 hnull |>.mono fun x hx => by simpa using hx
end Carried
section Cutoff
variable {s : Conventions.StandingParameters} {β : ℝ} (hβ : 0 < β)
  (hA : ReflectionPositivity.CutoffMirrors.FieldSpaceAndFaceEnergies.Statement)
include hβ hA
theorem measurableSet_compactGaugeFields :
    MeasurableSet (PeriodicLattice.compactGaugeFields s.L s.m ((s.K : ℕ) : ℤ)) := by
  exact (PeriodicLattice.isClosed_compactGaugeFields _ _ _).measurableSet
theorem wilsonGibbsMeasure_compl_eq_zero : PeriodicLattice.wilsonGibbsMeasure s.L s.m s.K β
      (PeriodicLattice.compactGaugeFields s.L s.m ((s.K : ℕ) : ℤ))ᶜ = 0 := (hA.2 s β hβ).2.1
theorem isProbabilityMeasure_gibbs : IsProbabilityMeasure (gibbsMeasureOn s β) := by
  have := (hA.2 s β hβ).1
  apply (MeasurableEmbedding.subtype_coe (measurableSet_compactGaugeFields hβ hA)).isProbabilityMeasure_comap
  rw [Subtype.range_coe, ae_iff]; exact wilsonGibbsMeasure_compl_eq_zero hβ hA
theorem observableOn_isBoundedRealRV (f : s.Torus → ℝ) : IsBoundedRealRV (observableOn s f) := by
  obtain ⟨hm, C, hC⟩ := (hA.2 s β hβ).2.2 f; exact ⟨hm, C, hC⟩
variable {n : ℕ}
theorem momentGeneratingFunction_eq (f : Fin n → s.Torus → ℝ) (t : Fin n → ℂ) :
    Cumulants.momentGeneratingFunction (PeriodicLattice.wilsonGibbsMeasure s.L s.m s.K β)
    (fun i => PeriodicLattice.smearedObservable (f i)) t = Cumulants.momentGeneratingFunction
    (gibbsMeasureOn s β) (observableVector s f) t := integral_eq_integral_comap_subtype
    (measurableSet_compactGaugeFields hβ hA) _ (wilsonGibbsMeasure_compl_eq_zero hβ hA) _
theorem cumulantOfObservables_eq (f : Fin n → s.Torus → ℝ) :
    cumulantOfObservables s β f = Cumulants.mixedCumulant (gibbsMeasureOn s β) (observableVector s f) := by
  unfold cumulantOfObservables PeriodicLattice.gibbsCumulant Cumulants.mixedCumulant
  simp only [momentGeneratingFunction_eq hβ hA f]
end Cutoff
end YangMills.Construction.LatticeProbability.ProbabilitySpaceProof
