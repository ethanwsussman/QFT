import YangMills.Response.Model.ConditionsOfTheMainStatement
import YangMills.Polymers.Contours.WilsonsMeasureOnTheFieldsOfATorus
import YangMills.Moments.Model.TheCouplingsGiveTheWindow
open Set

namespace YangMills.Construction.TotalDensitySystem.ShortDistanceLawAtFewPoints
def Statement : Prop := TotalDensities.HoldsAtAdmissibleParameters fun T y => TotalDensities.ForSmallCoupling fun g =>
    (∃ mFloor : ℕ, BranchHot.FiniteReferencePairLowerBoundAt (T.stepParameters y) (2 * T.B) g mFloor) ∧
    ∀ (Q : SystemsWithFiveBounds.PairSequence (T.stepParameters y).side
    (BoundedPair (T.stepParameters y) (2 * T.B) g)) (S : LimitTheorem.CumulantFamily),
    Q.Defines S → ShortDistanceMixture S
end YangMills.Construction.TotalDensitySystem.ShortDistanceLawAtFewPoints

namespace YangMills.Construction.TotalDensities
def VolumeLimitsAndConstants : Prop := TotalDensities.HoldsAtAdmissibleParameters fun T y =>
    TotalDensities.ForSmallCoupling fun g => TotalDensitySystem.HasVolumeFirstLimits
    (T.stepParameters y) (2 * T.B) g ∧ TotalDensitySystem.CouplingConstants (T.stepParameters y) (2 * T.B) g

end YangMills.Construction.TotalDensities

namespace YangMills.Construction.TopAux
open TotalDensities RenormalizationStepParameters TrajectoryData CouplingFlow
open SystemsWithFiveBounds in
private theorem asymptoticFreedomSlope_eq_logSlope : asymptoticFreedomSlope = logSlope := by
  unfold asymptoticFreedomSlope logSlope
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; norm_num

theorem TopWithFlowBound.holds_at (hChoose : ClusterExpansionOfAStep.ParametersCanBeChosen)
    (hN : VolumeLimitsAndConstants) (hFlowData : CouplingFlow.FlowEstimateExists)
    {Q : ParameterAssignment → ℝ → Prop} (hQ : HoldsAtAdmissibleParameters Q) : ∃ Lstar : ℕ, ∀ L : ℕ,
    Odd L → Lstar ≤ L → ∃ (T : ParameterAssignment) (y γ : ℝ), (T.stepParameters y).side = L ∧ 2 ≤ 2 *
    T.B ∧ 0 < γ ∧ Q T y ∧ ∀ g ∈ Ioc 0 γ, TotalDensitySystem.CouplingConditions (T.stepParameters y) (2 * T.B) g := by
  obtain ⟨A, hA, hP⟩ := HoldsAtAdmissibleParameters.and
    (HoldsAtAdmissibleParameters.and hN (trajectoryData_at_admissibleSchedules hFlowData)) hQ
  obtain ⟨_, _, _, _, hChosen⟩ := hChoose 1 le_rfl
  obtain ⟨N₀, hN₀⟩ := hChosen A.property hA.property_eventually
  refine ⟨max N₀ (A.sideFloor 1), fun L hodd hge => ?_⟩
  obtain ⟨T, hc, -, -, -, -, hs, hC, hrt, hσ, hn, hCs, hK, hadm, hprop⟩ :=
    hN₀ L hodd ((le_max_left ..).trans hge) (A.derivBoundFloor 1) A.rateCeiling
      A.thresholdCeiling A.n₀Floor A.CsFloor A.NFloor hA.rateCeiling_pos hA.thresholdCeiling_pos
  obtain ⟨y, hy⟩ := hP T hadm
    ⟨by rw [hc, hs]; exact (le_max_right ..).trans hge, by rw [hc]; exact hC, hrt,
      hσ, hn, hCs, hK, hprop⟩
  obtain ⟨⟨⟨floor, hLimits⟩, D, hFit⟩, hQT⟩ := hy y le_rfl; subst L
  obtain ⟨γ, hγ, hfl⟩ := TopWithFlowBound.intervalAboveFloor floor
  refine ⟨T, y, γ, rfl, by linarith [hadm.B_ge], hγ.1, hQT, fun g hg => ?_⟩
  obtain ⟨hV, hC⟩ := hLimits g hg.1 (hfl g hg)
  obtain ⟨e, he, h⟩ := betaLogCutoffRatio hFit g; refine ⟨⟨⟨e, he, fun K β hK hp => ?_⟩⟩, hV, hC⟩
  simpa only [asymptoticFreedomSlope_eq_logSlope] using! h K β hK hp
end YangMills.Construction.TopAux
