import YangMills.Moments.FreeEnergy.BadBlocksArePaid
import YangMills.Response.Contours.EnergyNearAClassProof
open scoped Quaternion Classical
namespace YangMills.Construction.HullsInEveryVolume
open ClusterExpansionOfAStep WeightedResponses BlockAverages TorusFields TorusLumps TorusBalls StepSettings StepMarks RenormalizationStepParameters
  StepFrames HoleOnTori LumpContours TorusFrames ColdStepAtMirrorFrames
open StepCosts (chartCoord frameCoord)
theorem badBlocksPaidByEnergy_holds (hF : FrameNearMinimizer)
    (hTab : HoleSavingAtFixedParameters) : badBlocksPaidByEnergy := by
  intro Tb y hD hfit c hρ hcut hrf hgap n _ hB V W b bad hb hmark
  have hσ : 0 < (Tb.stepParameters y).threshold := hfit.σ_pos
  have hLn : (Tb.stepParameters y).side ∣ n := hB.1
  have hLge : 2 ^ 16 ≤ (Tb.stepParameters y).side := hfit.L_ge
  have hn₀ : 4096 ≤ (Tb.stepParameters y).n₀ := hfit.n₀_ge
  have h4096 : 4096 ≤ n := by nlinarith [hB.2]
  have hn64 : 64 ≤ n := by omega
  have hNe : NeZero (n * (Tb.stepParameters y).side) :=
    ⟨mul_ne_zero (NeZero.ne n) (NeZero.ne (Tb.stepParameters y).side)⟩
  have hmark' := hmark; unfold markLaw at hmark'; rw [if_pos ⟨hLn, hn64⟩] at hmark'
  by_cases hsub : bad ⊆ markedBonds c.toStepSetup (hotCoreSites c.toStepSetup V)
  swap
  · rw [if_neg hsub] at hmark'; exact absurd rfl hmark'
  rw [if_pos hsub] at hmark'
  have hfar (e) (he : e ∈ bad) : 5 * ((Tb.stepParameters y).threshold / 64) / 8 ≤
      ‖((chartCoord (Tb.stepParameters y) V W e : imaginaryQuaternions) : ℍ[ℝ]) -
        ((frameCoord (Tb.stepParameters y) c.anchorRadius c.depth (clusterRange c.coupling / 2 ^ 11) V e :
          imaginaryQuaternions) : ℍ[ℝ])‖ := by
    have hm : 1 - bondMark c.toStepSetup V W e ≠ 0 := fun h => by
      apply hmark'; exact Finset.prod_eq_zero (hsub he) (by rw [if_pos he, h])
    have hpos : 0 < c.toStepSetup.ballRadius := div_pos hσ (by norm_num : (0 : ℝ) < 64)
    exact GasStep.deviation_ge_of_mark_ne (R := c.toStepSetup) (W' := W) V hpos hcut hm rfl
  set S : Finset (TorusSite n) :=
    Finset.univ \ TorusLumps.thickening lumpRange (torusHotSites (Tb.stepParameters y) V) with hS
  have hsit : IsStepSituation (Tb.stepParameters y) (clusterRange c.nextCoupling) V S
      (minimalHull (Tb.stepParameters y) (clusterRange c.nextCoupling) V) (Tb.stepParameters y).threshold :=
    Or.inl ⟨hB, rfl, rfl, rfl⟩
  have hleast := ClassNeighbourhood.isMinimizingField_readAtLevel hfit hD.chain hD.σ_le
    complementOfThickenedLumpsRegular WholeCellCost.wholeCellCost_eq_minimalAction c.depth hsit
  have hchart := ClassNeighbourhood.chartCoord_minimizingField (Tb.stepParameters y) hfit.L_odd (by omega)
    (Tb.stepParameters y).coupling Tb.ρA c.depth S V
    (ClassNeighbourhood.norm_minimizerCoord_lt_pi hD.chain.2.2.2.1 hD.chain.2.2.2.2.1)
  set Wl := minimizingField (Tb.stepParameters y).coupling Tb.ρA (Tb.stepParameters y).side c.depth S V with hWl
  have hframes := (hF (Tb.stepParameters y) Tb.δ₁ Tb.lam Tb.ρA Tb.σA Tb.cg Tb.N hfit hD.chain hD.σ_le) c.depth
    (clusterRange c.coupling) (clusterRange c.nextCoupling) n V S _ (Tb.stepParameters y).threshold hrf hsit
  have hsv : HoleSavingBounds (Tb.stepParameters y) Tb.cE := hTab Tb hD y
  have hoff : awayFromLumps (∅ : Finset (Finset (TorusSite n))) = Finset.univ := by
    simp [awayFromLumps, TorusLumps.thickening]
  have hhotV : torusHotLumps (Tb.stepParameters y) V = topHotLumps (Tb.stepParameters y) Finset.univ V := by
    have hp (k) : (stepBlockFrame (Tb.stepParameters y).side (n / (Tb.stepParameters y).side)).period 0 k = n := by
      simp only [BlockFrame.period, stepBlockFrame, BlockFrame.top, Nat.sub_zero, zero_add, pow_one]
      exact Nat.div_mul_cancel hLn
    unfold torusHotLumps topHotLumps; rw [HotStepLumps.levelSites_eq_image hp]; rfl
  have hS' : awayFromLumps (∅ : Finset (Finset (TorusSite n))) \ TorusLumps.thickening lumpRange
    ((topHotLumps (Tb.stepParameters y) (awayFromLumps (∅ : Finset (Finset (TorusSite n)))) V).biUnion id) =
    S := hoff.symm ▸ (hhotV ▸ rfl)
  have hframe := (CoarseFactors.image_stepHotLumps (Tb.stepParameters y) W).symm
  have hW2 : torusHotSites (Tb.stepParameters y) W =
      stepLumpSites (Tb.stepParameters y) (StepCosts.stepHotLumps (Tb.stepParameters y) W) := by
    unfold torusHotSites stepLumpSites; rw [hframe, Finset.image_biUnion]; rfl
  have hW3 : (torusHotLumps (Tb.stepParameters y) W).card = (StepCosts.stepHotLumps (Tb.stepParameters y) W).card := by
    rw [hframe]
    exact Finset.card_image_of_injective _ (CoarseFactors.image_toTorusSite_injective (Tb.stepParameters y))
  have hW4 : StepCosts.stepHotLumps (Tb.stepParameters y) W = HoleOnTori.stepHotLumps (Tb.stepParameters y) Finset.univ W := by
    unfold StepCosts.stepHotLumps HoleOnTori.stepHotLumps
    have hp (k) : (stepBlockFrame (Tb.stepParameters y).side n).period 0 k = n * (Tb.stepParameters y).side := by
      simp [BlockFrame.period, stepBlockFrame, BlockFrame.top]
    rw [HotStepLumps.levelSites_eq_image hp]; rfl
  have hbs := MarkedIntegrals.MarkedIntegralIdentity.sitesInBlocks_univ (n := n) (Tb.stepParameters y).side
  have hbases : IsBaseChoice (Tb.stepParameters y).baseDepth (HoleOnTori.stepHotLumps (Tb.stepParameters y)
    (sitesInBlocks (Tb.stepParameters y).side (awayFromLumps (∅ : Finset (Finset (TorusSite n))))) W) b := by
    rw [hoff, hbs, ← hW4]; exact (Finset.mem_filter.mp hb).2
  have hres := hsv.holed c.depth n hLn h4096 ∅ (by simp) V W Wl b
    (fun _ _ z hz => by simp [TorusLumps.thickening] at hz) (by rw [hS']; exact hleast)
    (by simp)
    (fun _ _ z hz => by simp [TorusLumps.thickening] at hz) hbases
  unfold HoleSavingOnTorus at hres; rw [hS', hoff, hbs, ← hW4, ← hW2, ← hW3] at hres
  have hsubset : bad.image (fun e => parentBlock (Tb.stepParameters y).side e.1) ⊆
      chartDeviationSites (Tb.stepParameters y) ((Tb.stepParameters y).threshold / 128) S V W Wl := by
    intro Y hY; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨hcb, hoffC⟩ := Finset.mem_filter.mp (hsub he)
    have hC : parentBlock (Tb.stepParameters y).side e.1 ∉
        minimalHull (Tb.stepParameters y) (clusterRange c.nextCoupling) V := hoffC
    have hlarge := hrf.large
    have hnext := (TopLevelSites.stepSituation_box_of_not_mem hfit hrf hsit hC).1
    have hself : parentBlock (Tb.stepParameters y).side e.1 ∈ S := hnext _ (by rw [supDist_self]; omega)
    have hnb := ClassNeighbourhood.supDist_parentBlock_of_near hfit ((supDist_add_unitStep_le e.1 e.2).trans (by omega))
    rw [TorusFields.supDist_comm] at hnb; refine Finset.mem_filter.mpr ⟨hself, e, ?_, rfl, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_sitesInBlocks.mpr hself, mem_sitesInBlocks.mpr (hnext _ (hnb.trans (by omega)))⟩
    · rw [hchart e hcb]; have hfr := (hframes e hcb hC).2
      have hρ' : c.anchorRadius = Tb.ρA := hρ; have hfe := hρ' ▸ hfar e he
      exact ClassNeighbourhood.chartDeviation_of_separated hfe (hfr.trans hgap)
  have hcard : ((bad.image (fun e => parentBlock (Tb.stepParameters y).side e.1)).card : ℝ) ≤
      ((chartDeviationSites (Tb.stepParameters y) ((Tb.stepParameters y).threshold / 128) S V W Wl).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  have hcE : 0 ≤ Tb.cE := hD.cE_pos.le
  have ha : 0 ≤ (Tb.stepParameters y).coupling := by have := hfit.a_ge; linarith
  have hκ : 0 ≤ (Tb.stepParameters y).κ := hfit.κ_pos.le
  have hA : 0 ≤ actionAtLevel (Tb.stepParameters y).coupling (Tb.stepParameters y).side (c.depth + 1) S V :=
    TorusFields.actionAtLevel_nonneg ha _ _ _ _
  have h1 : 0 ≤ 6 * (Tb.stepParameters y).κ * (Tb.stepParameters y).threshold ^ 2 *
      ((topHotLumps (Tb.stepParameters y) Finset.univ V).card : ℝ) := by positivity
  have h2 : 0 ≤ (Tb.stepParameters y).κ / 4 * (Tb.stepParameters y).threshold ^ 2 *
      ((torusHotLumps (Tb.stepParameters y) W).card : ℝ) := by positivity
  have h3 := mul_le_mul_of_nonneg_left hcard hcE
  have hbonds : bondsWithin (Finset.univ : Finset (TorusSite n)) = Finset.univ := by
    ext e; simp [HoleOnTori.bondsWithin]
  have hfitsum : ∑ e ∈ bondsWithin (Finset.univ : Finset (TorusSite n)),
        HoleOnTori.bondFit (Tb.stepParameters y) (StepCosts.stepHotLumps (Tb.stepParameters y) W) W V b e =
      ∑ e : TorusBond n, StepCosts.bondFit (Tb.stepParameters y) W V b e := hbonds.symm ▸ rfl
  rw [hfitsum] at hres
  exact show Tb.cE * ((bad.image (fun e => parentBlock (Tb.stepParameters y).side e.1)).card : ℝ) ≤
      actionAtLevel (Tb.stepParameters y).coupling (Tb.stepParameters y).side c.depth
          (Finset.univ \ TorusLumps.thickening lumpRange (torusHotSites (Tb.stepParameters y) W)) W +
        (Tb.stepParameters y).κ * (Tb.stepParameters y).threshold ^ 2 * ((torusHotLumps (Tb.stepParameters y) W).card : ℝ) +
        (Tb.stepParameters y).coupling * ∑ e : TorusBond n, StepCosts.bondFit (Tb.stepParameters y) W V b e from by
    linarith
end YangMills.Construction.HullsInEveryVolume
