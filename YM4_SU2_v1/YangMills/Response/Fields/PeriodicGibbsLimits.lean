import YangMills.Response.States.WilsonsLawIsAProbabilityProof
import YangMills.Polymers.Fields.ActionOfTheLatticeIsometriesOnObservablesProof
noncomputable section
open MeasureTheory

namespace YangMills.Construction.InfiniteLattice
def TorusWeakLimitsArePeriodicGibbs : Prop :=
  ∀ L K : ℕ, Conventions.IsAdmissibleBlockingFactor L → 0 < K → ∀ β : ℝ, 0 < β →
    {ν | IsInfiniteVolumeLimit L K β ν} ⊆ periodicGibbsSet L K β

def TorusLimitsSubsetPeriodicGibbs : Prop := ∀ s : Conventions.StandingParameters, ∀ β : ℝ, 0 < β →
    ∀ ν, IsWeakLimitAlongSides s.L s.K β ν → IsPeriodicGibbs β ν
theorem torusWeakLimitsArePeriodicGibbs_holds (hGibbs : TorusLimitsSubsetPeriodicGibbs)
    (hP : WilsonLaw.LiftedWilsonMeasureIsProbability) : TorusWeakLimitsArePeriodicGibbs := fun L K hL hK β hβ => by
  let s : Conventions.StandingParameters := ⟨L, hL, ⟨K, hK⟩, 1⟩
  have hL' : 1 < L := by have := hL.2; omega
  exact @fun ν hν => hGibbs s β hβ ν (IsInfiniteVolumeLimit.weakLimitAlongSides hν hL' fun m _ => hP L m K β hL')

/-- Existence of weak infinite-volume limits at a fixed spacing. -/
def InfiniteVolumeLimitsExist : Prop := ∀ L K : ℕ, Conventions.IsAdmissibleBlockingFactor L → 0 < K →
    ∀ β : ℝ, 0 < β → ∃ ν, IsInfiniteVolumeLimit L K β ν

end YangMills.Construction.InfiniteLattice
namespace YangMills.Construction


/-- Compactness of probability measures supplies a torus limit directly. -/
theorem InfiniteLattice.infiniteVolumeLimitsExist_holds (hP : WilsonLaw.LiftedWilsonMeasureIsProbability) :
    InfiniteLattice.InfiniteVolumeLimitsExist := fun L K hL _ β _ => by
  let a : ℝ := PeriodicLattice.meshSize L (K : ℤ)
  have hL' : 1 < L := by have := hL.2; omega
  let P : ℕ → ProbabilityMeasure (InfiniteLattice.GaugeField a) :=
    fun i => ⟨InfiniteLattice.liftedWilsonMeasure L i K β, hP L i K β hL'⟩
  obtain ⟨ν, φ, hφ, hν⟩ := InfiniteLattice.GaugeField.tendsto_subseq P
  have hlimit : InfiniteLattice.IsInfiniteVolumeLimit L K β (ν : Measure _) := by
    refine ⟨ν.property, φ, hφ, fun F => ?_⟩
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν) F
  exact ⟨(ν : Measure _), hlimit⟩

end YangMills.Construction

namespace YangMills.Construction.InfiniteLattice
namespace PeriodicLift
variable {a : ℝ}
def linkEndpoints (S : Finset (Link a)) : Set (LatticePoint a) := {x | ∃ e ∈ S, x = e.initial ∨ x = e.terminal}
def endpointDiameter (S : Finset (Link a)) : ℝ :=
  Metric.diam ((fun x : LatticePoint a => (x : AmbientSpace)) '' linkEndpoints S)
def ShiftInvariant (s : Conventions.StandingParameters) (β : ℝ) : Prop := ∀ v : LatticePoint
    (PeriodicLattice.meshSize s.L ((s.K : ℕ) : ℤ)), IsSymmetricUnder (liftedWilsonMeasure s.L s.m s.K β) (shift v)
def KernelInvariantInWindow (s : Conventions.StandingParameters) (β : ℝ) : Prop :=
  ∀ (L S : Finset (Link (PeriodicLattice.meshSize s.L ((s.K : ℕ) : ℤ))))
    (hL : (L : Set (Link (PeriodicLattice.meshSize s.L ((s.K : ℕ) : ℤ)))) ⊆ S)
    (hS : (S : Set (Link (PeriodicLattice.meshSize s.L ((s.K : ℕ) : ℤ)))) ⊆
      positiveLinkSet (PeriodicLattice.meshSize s.L ((s.K : ℕ) : ℤ))),
    WilsonOperator.thickenedLinks L ⊆ S → endpointDiameter S < s.side →
        ∀ F : GaugeField (PeriodicLattice.meshSize s.L ((s.K : ℕ) : ℤ)) → ℂ,
          IsBoundedObservable F → DependsOnlyOnLinks (S : Set _) F →
            ∫ U, GibbsEquivalences.specKernel (OneSpacing.meshSize_pos s) β L (hL.trans hS) F U
                ∂liftedWilsonMeasure s.L s.m s.K β =
              ∫ U, F U ∂liftedWilsonMeasure s.L s.m s.K β
end PeriodicLift
def PeriodicLift.Statement : Prop := ∀ s : Conventions.StandingParameters, ∀ β : ℝ, 0 < β →
    PeriodicLift.ShiftInvariant s β ∧ PeriodicLift.KernelInvariantInWindow s β
end YangMills.Construction.InfiniteLattice
open MeasureTheory Filter Set
namespace YangMills.Construction.InfiniteLattice.PeriodicGibbsOfTorusLimits
open YangMills.Construction.GibbsAtFixedSpacing
variable {a : ℝ}
theorem specKernel_eq_conditionalExpectation (ha : 0 < a) (β : ℝ) (W : LinkWindow a)
    (h𝓛 : (W.links : Set (Link a)) ⊆ positiveLinkSet a) (F : GaugeField a → ℂ) :
    GibbsEquivalences.specKernel ha β W.links h𝓛 F = W.conditionalExpectation ha β F := funext fun U => by
  have hw (U' : GaugeField a) : Real.exp (-wilsonLinkEnergy β W.links U') = W.localWeight β U' := by
    simp only [wilsonLinkEnergy, LinkWindow.localWeight,
      CutoffStates.plaquettesTouching_eq_facesTouching ha h𝓛, neg_mul]
    rfl
  simp only [GibbsEquivalences.specKernel, wilsonLinkKernel, linkKernel, LinkWindow.conditionalExpectation,
    hw, GibbsEquivalences.overwriteLinks_eq_glue ha W]
  rfl
theorem torusLimitsSubsetPeriodicGibbs_holds (hElem : ElementaryLatticeFacts)
    (hWindow : PeriodicLift.Statement) (hClass : GibbsClassStructure) : TorusLimitsSubsetPeriodicGibbs := by
  rintro s β hβ ν ⟨hprob, n, hpos, hside, hlim⟩; have ha := OneSpacing.meshSize_pos s
  obtain ⟨-, -, hSpec, -, -, -, hLoc, hSym⟩ := hElem _ β ha hβ
  let t : ℕ → Conventions.StandingParameters := fun i => ⟨s.L, s.isAdmissible, s.K, ⟨n i, hpos i⟩⟩
  have hperiodic : IsPeriodicMeasure ν := by
    refine ⟨⊤, inferInstance, fun v _ => ?_⟩
    have hr := hSym (shift v); refine (hr.2.2.2 ν hprob).2.2.mpr (fun F hF => ?_)
    have hg : (shift v).actOn F ∈ continuousLocalFunctions _ := by rw [← hr.2.1]; exact Set.mem_image_of_mem _ hF
    refine tendsto_nhds_unique ?_ (hlim F hF.2.2)
    exact (hlim _ hg.2.2).congr fun i => (hWindow (t i) β hβ).1 v F hF.1
  have hkeep : ν ∈ gibbsClass ha β := ⟨hprob, fun window F hF => by
    let 𝓛 := window.links; have h𝓛 := GibbsEquivalences.links_subset_positiveLinks window
    have hG := (hSpec window).2.2.1 F hF
    obtain ⟨W, hWpos, hWfin, hFW⟩ := (hLoc.2.2.2 F hF.1).mp hF.2.1
    have hfin := hWfin.union (WilsonOperator.thickenedLinks_finite 𝓛); let S := hfin.toFinset
    refine tendsto_nhds_unique ((hlim _ hG.2.2).congr' ?_) (hlim F hF.2.2)
    filter_upwards [hside.eventually_gt_atTop (PeriodicLift.endpointDiameter S)] with i hi
    rw [← specKernel_eq_conditionalExpectation ha β window h𝓛 F]
    refine (hWindow (t i) β hβ).2 𝓛 S ?_ (@fun e he => ?_) ?_ hi F hF.1 ?_
    · exact fun e he => hfin.mem_toFinset.mpr (Or.inr (Or.inl he))
    · rcases hfin.mem_toFinset.mp he with h | h
      · exact mem_positiveLinks_iff.mpr (hWpos h)
      · exact WilsonOperator.thickenedLinks_subset h𝓛 h
    · exact fun e he => hfin.mem_toFinset.mpr (Or.inr he)
    · exact fun U V h => hFW U V fun e he => congrFun h ⟨e, hfin.mem_toFinset.mpr (Or.inl he)⟩⟩
  exact ⟨⟨hprob, ha, fun W F hF => (hClass _ ha β hβ).1 W F hF ν hkeep⟩, hperiodic⟩
end YangMills.Construction.InfiniteLattice.PeriodicGibbsOfTorusLimits
