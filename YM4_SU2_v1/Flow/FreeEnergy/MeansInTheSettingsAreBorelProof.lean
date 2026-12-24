import YangMills.Response.SumOverTheLevelsOfTheFlow
open MeasureTheory
namespace YangMills.Construction.FreeEnergies
open ClusterExpansionOfAStep StepGas StepSettings StepCosts RenormalizationStepParameters TorusFields TorusLumps WeightedResponses BlockAverages
  LumpContours ColdStepAtMirrorFrames
theorem settingMean_measurable (hC : GasConfigIsAdmissibleSetting) (hM : MeasurableContourMeanStatement)
    (hS : ShareMeasurability.LevelShareOffHotMeasurable) : settingMeanMeasurableStatement := by
  refine ⟨fun _ => 1, fun _ => one_pos, fun T hT _ K => ?_⟩; obtain ⟨y₀, hy⟩ := hC T hT
  refine ⟨max y₀ (max T.floorMin (200 * T.B)), fun y hy0 R A _ hA n _ G hG F hF => ?_⟩
  have hR := hA.onFamily
  obtain ⟨hy₁, ⟨hyT, hyB⟩⟩ := (max_le_iff.mp hy0).imp id max_le_iff.mp; have hfit := hR.params_admissible hT hyT
  have hset := hy y hy₁ R hR (hA.nextCoupling_le (hyB.trans hR.le_coupling)) n G hG
  refine GasWeight.measurable_on_admissible_configs G hset (fun s bd => settingMean s bd F) ?_
  intro bd X _ Yt free bad b base ω hb hω hs
  have hW := GasWeight.measurable_field_prod G.coarse G.region Yt free bad b base ω hb
  have h := GasWeight.measurable_weightedMean_family G hT hR hG hfit hS hM Yt free bad b base ω hb hω hs _
    ((hF Yt bd b).comp (hW.prodMk (hω.comp measurable_fst)))
  unfold settingMean chartDensity; simpa only [GasWeight.settingOfParts, Function.comp_def] using h
end YangMills.Construction.FreeEnergies
