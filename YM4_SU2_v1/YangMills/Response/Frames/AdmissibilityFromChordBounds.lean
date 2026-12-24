import YangMills.Polymers.Defects.EnergyInTheChart
import YangMills.Polymers.Chains.FloorOfTheChartFormProof
import YangMills.Response.Frames.ExpansionUnderAGaugeOfTheTopProof
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages
open scoped Classical
variable {F : BlockFrame}

theorem IsAdmissibleChartPoint.of_chord_bounds (hcov : ColdStepAtMirrorFrames.BlocksCoverLowerLevel) {L : ℕ}
    {σA s₁ e : ℝ} (hF : IsBlockTorus L F) (hL : Odd L) (he0 : 0 ≤ e) (he : e ≤ 1 / (64 * (L : ℝ))) (hs₁ : 0 ≤ s₁)
    (hlt : s₁ + 8 * e < σA) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) (hw : ∀ b ∈
    chordBonds (finiteCells F), ‖w b.1 b.2‖ ≤ e) (hV : IsSmallCurvature s₁ V) : IsAdmissibleChartPoint L σA w V := by
  obtain ⟨hFL, n, hn, hext⟩ := hF
  have hodd : Odd F.blockSide := hFL ▸ hL
  have hs : ∀ i, 2 ≤ F.extent i := fun i => by rw [hext i]; omega
  have hpos : ∀ i, 0 < F.extent i := fun i => by have := hs i; omega
  refine ⟨fun b hb => (hw b hb).trans he, fun p hp => ?_⟩
  have hcold : IsCold (finiteCells F) F.top s₁ V := fun p hp => by
    simp only [innerPlaquettes, Finset.mem_filter] at hp; exact hV p hp.2.1
  have hmem := (FrameTorusAction.mem_innerPlaquettes_iff_of_all_sites (hcov F hodd hpos) p).mpr hp
  exact (GaugeFixing.plaquetteDefect_chartedField_le hs hodd (finiteCells F) V s₁ e hs₁ hcold w he0
    (fun b ht => hw b ((hcov.mem_chordBonds_iff hodd hpos _).2 ht)) p hmem).trans_lt (by linarith)
open scoped Quaternion
theorem chartedFieldContourBound_holds : ChartedFieldContourBound := fun F w V ε hL hs hε hw c h π hh => by
  have hne (y : F.Cell) (i : Fin 4) : y + unitStep F.top i ≠ y :=
    fun he => GaugeFixing.unitStep_top_ne_zero hs i (add_eq_left.mp he)
  exact ChartFit.bondContour_near hL hne V hε (fun b ht =>
    hw b ((blocksCoverLowerLevel.mem_chordBonds_iff hL (F.extent_ge_of_lower hs (by omega)) _).2 ht)) c.1 c.2 π hh
open scoped ContDiff
namespace FitAlongTranslates
theorem norm_contourAverage_near_one (hcont : ChartedFieldContourBound) (hL : Odd F.blockSide)
    (hs : ∀ i, 2 ≤ F.extent i) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    (hw : ∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2‖ ≤ 1 / (64 * (F.blockSide : ℝ))) (c : F.Site F.top × Fin 4) :
    1 / 2 ≤ ‖_root_.YangMills.Construction.BlockAverages.contourAverage (chartedField w V) c‖ ∧ ‖_root_.YangMills.Construction.BlockAverages.contourAverage (chartedField w V) c‖ ≤ 2 := by
  have hLpos : (0 : ℝ) < F.blockSide := by exact_mod_cast hL.pos
  have hBounds := NearBlockMean.norm_contour_bounds hL (chartedField w V) c (V c.1 c.2)
    (r := 5 / 64) fun h hh π => by
      have h1 := hcont F w V (1 / (64 * (F.blockSide : ℝ))) hL hs (by positivity) hw c h π hh
      rwa [show 5 * (F.blockSide : ℝ) * (1 / (64 * (F.blockSide : ℝ))) = 5 / 64 by field_simp] at h1
  constructor <;> linarith [hBounds.1, hBounds.2]
noncomputable def reCLM : ℍ[ℝ] →L[ℝ] ℝ := RunningCouplingSlope.quatReCLM
/-- The fit is one analytic function of the contour mean and the translated top bond. -/
private noncomputable def fitPair (z : ℍ[ℝ] × ℍ[ℝ]) : ℝ := ‖z.1‖ - reCLM (z.1 * star z.2)

private theorem fitPair_smooth {z : ℍ[ℝ] × ℍ[ℝ]} (hz : 1 / 2 ≤ ‖z.1‖) : ContDiffAt ℝ ω fitPair z :=
  ((contDiffAt_norm ℝ (norm_pos_iff.mp (by linarith : 0 < ‖z.1‖))).comp z contDiffAt_fst).sub
    (reCLM.contDiff.contDiffAt.comp z
      (contDiffAt_fst.mul (ChartCoordinates.starCLM.contDiff.contDiffAt.comp z contDiffAt_snd)))

end FitAlongTranslates
open FitAlongTranslates BlockOffsets HolonomyCalculus in
theorem blockFitAnalyticAlongTranslates_holds (hcont : ChartedFieldContourBound) : BlockFitAnalyticAlongTranslates := by
  obtain ⟨D, hD0, hD⟩ := translatedChartAnalytic_holds
  intro L hLo; let K := Metric.closedBall (0 : ℍ[ℝ]) 2 ∩ {q | 1 / 2 ≤ ‖q‖}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  choose C hC0 hC using fun j : ℕ => ScaleDerivatives.exists_uniform_derivative_bound
    (n := j) (F := fitPair) (hK.prod (isCompact_closedBall (0 : ℍ[ℝ]) 1))
    (fun z hz => (fitPair_smooth hz.1.2).of_le le_top)
  let B (k j : ℕ) := max (holonomyBoundUpTo (D k) (5 * L) j) (D k j)
  have hB0 (k j) : 0 ≤ B k j := (hD0 k j).trans (le_max_right _ _)
  let Dm (k j : ℕ) := ∑ s ∈ Finset.range (j + 1), B k s
  have hDm0 (k j) : 0 ≤ Dm k j := Finset.sum_nonneg fun s _ => hB0 k s
  refine ⟨fun k j => (Fintype.card (OrderedFinpartition j) : ℝ) * C j * (Dm k j + 1) ^ j,
    fun k j => by positivity [hDm0 k j, hC0 j], ?_⟩
  intro F w V k ξ μ c hFL hs hw; subst hFL
  have hDc := (hD F w V k ξ μ).1; have hDb := (hD F w V k ξ μ).2
  set X : (Fin k → ℝ) → F.GaugeField F.depth := fun σ => translatedChart w V ξ μ σ with hXdef
  have hX (x i) : ContDiff ℝ ω (fun σ => ((X σ x i : UnitQuaternion) : ℍ[ℝ])) := (hDb x i).1
  set M : (Fin k → ℝ) → ℍ[ℝ] := fun σ => _root_.YangMills.Construction.BlockAverages.contourAverage (X σ) c with hM
  have hMc : ContDiff ℝ ω M := contDiff_contourAverage X hX c
  have hM0 : M 0 = _root_.YangMills.Construction.BlockAverages.contourAverage (chartedField w V) c := by
    simp only [hM, hXdef, translatedChart_at_zero]
  obtain ⟨n1, n2⟩ := norm_contourAverage_near_one hcont hLo hs w V hw c; rw [← hM0] at n1 n2
  let T : (Fin k → ℝ) → ℍ[ℝ] := fun σ => ((translatedTop V μ σ c.1 c.2 : UnitQuaternion) : ℍ[ℝ])
  have hTc : ContDiff ℝ ω T := (hDc c.1 c.2).1
  have hPair := (hMc.prodMk hTc).contDiffAt (x := 0) |>.analyticAt
  have hFit := (fitPair_smooth (z := (M 0, T 0)) n1).analyticAt
  refine ⟨hFit.comp (f := fun σ => (M σ, T σ)) (x := 0) hPair, fun hξ hμ j v hv => ?_, ?_⟩
  · have hBx (x) (i) (j') : ‖iteratedFDeriv ℝ j' (fun σ => ((X σ x i : UnitQuaternion) : ℍ[ℝ])) 0‖ ≤ D k j' := by
      refine (hDb x i).2.1 ?_ (fun l => hξ l (x, i)) (fun l => hμ l _ _) j'
      if ht : IsAxialTreeBond (x, i) then exact Or.inr ht else ?neg
      · left
        have hpos : ∀ i, 0 < F.extent i := F.extent_ge_of_lower hs (by omega)
        refine (hw (x, i) ((blocksCoverLowerLevel.mem_chordBonds_iff hLo hpos _).2 ht)).trans ?_
        have hL1 : (1 : ℝ) ≤ F.blockSide := by
          obtain ⟨m, hm⟩ := hLo; exact_mod_cast (show 1 ≤ F.blockSide by omega)
        exact (div_le_one (by positivity)).mpr (by linarith)
    have hT0 : ‖T 0‖ = 1 := CStarRing.norm_coe_unitary (translatedTop V μ 0 c.1 c.2)
    refine Calculus.norm_iteratedFDeriv_comp_apply_le j fitPair (fun σ => (M σ, T σ))
      0 (C j) (Dm k j) (hC0 j).le (hDm0 k j) hPair hFit ?_ ?_ v hv
    · exact fun p hp => hC j p hp (M 0, T 0) ⟨⟨by simpa using n2, n1⟩, by simpa using hT0.le⟩
    · intro s _ hs'
      rw [iteratedFDeriv_prodMk hMc.contDiffAt hTc.contDiffAt le_top, ContinuousMultilinearMap.opNorm_prod]
      refine le_trans ?_ (Finset.single_le_sum (f := B k) (fun s _ => hB0 k s)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hs')))
      exact max_le_max (norm_iteratedFDeriv_contourAverage_le X hLo hX (hD0 k) 0 hBx c s)
        ((hDc c.1 c.2).2 (fun l => hμ l _ _) s)
  · intro σ σ' h
    have hcell : ∀ b : F.Site F.depth × Fin 4,
      (enclosingCell b.1 = c.1 ∨ enclosingCell b.1 = c.1 + unitStep F.top c.2) →
      X σ b.1 b.2 = X σ' b.1 b.2 := fun b hb => (hDb b.1 b.2).2.2 σ σ' fun l hl => h l (Or.inr ⟨b, hb, hl⟩)
    have hmean : _root_.YangMills.Construction.BlockAverages.contourAverage (X σ) c = _root_.YangMills.Construction.BlockAverages.contourAverage (X σ') c := by
      let S : Finset F.Cell := {c.1, c.1 + unitStep F.top c.2}
      have hc : c ∈ innerBonds S F.top := by simp [innerBonds, S, BlockAverages.mem_sitesOfCells_top]
      exact ChartCoordinates.contourAverage_congr hLo le_rfl
        (fun x i hx _ => hcell (x, i) (by simpa [S] using BlockLines.enclosingCell_mem hLo hx)) hc
    have htop : translatedTop V μ σ c.1 c.2 = translatedTop V μ σ' c.1 c.2 := by
      have e : ∑ l, σ l • μ l c.1 c.2 = ∑ l, σ' l • μ l c.1 c.2 :=
        Finset.sum_congr rfl fun l _ => by
          by_cases hl : μ l c.1 c.2 = 0
          · simp [hl]
          · rw [h l (Or.inl hl)]
      show expUnit (∑ l, σ l • μ l c.1 c.2) * V c.1 c.2 = expUnit (∑ l, σ' l • μ l c.1 c.2) * V c.1 c.2; rw [e]
    show blockFit (X σ) (translatedTop V μ σ) c = blockFit (X σ') (translatedTop V μ σ') c
    unfold blockFit; rw [hmean, htop]
theorem minimalActionGaugeInvariant : MinimalActionGaugeInvariant := fun F a S k hk hL =>
  GaugeFixing.minimalAction_gaugeTransform BlockAverages.gaugeCovarianceStatement_holds hL a S k hk
end YangMills.Construction.ColdStepAtMirrorFrames
