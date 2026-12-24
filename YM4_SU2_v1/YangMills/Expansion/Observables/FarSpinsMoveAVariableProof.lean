import YangMills.Expansion.Observables.SplitOfAConvexLaw
import YangMills.Expansion.FreeEnergy.MeanScoresOverTheGasProof
import YangMills.Expansion.Observables.OneStepOfSeveralResponsesProof
namespace YangMills.Construction.WeightedResponses
open TorusFields TorusLumps StepSettings StepCosts BlockOffsets
def BondScoresAgreeNearBlocks : Prop :=
  ∀ (R : StepSetup) (n n' : ℕ) [NeZero n] [NeZero n'] (s : ChartSetting R n) (s' : ChartSetting R n')
    (Y : TorusSite n) (Y' : TorusSite n') (m k : ℕ) (η : FreeCoords s.free) (η' : FreeCoords s'.free)
    (h : Fin 4 → ℤ) (i : Fin 4),
    R.params.Admissible → 16 ≤ n → 16 ≤ n' → s.free ⊆ chartBonds R.params.side n →
    SettingsAgreeNear s s' Y Y' m → 5 ≤ k → k ≤ m → CoordsAgreeNear s s' Y Y' k η η' → OffsetInBox 1 h →
    OffsetInBox 1 (h + Pi.single i 1) →
    bondScore R.params R.coupling (s.field η) s.coarse s.bases (Y + siteOfInt h, i) =
      bondScore R.params R.coupling (s'.field η') s'.coarse s'.bases (Y' + siteOfInt h, i)
open ClusterExpansionOfAStep.BlockCosts in
theorem bondScoresAgreeNearBlocks_holds (hloc : BondKernelLocality) (hsb : BondScoreProperties) :
    BondScoresAgreeNearBlocks := by
  intro R n n' _ _ s s' Y Y' m k η η' h i hfit h16 h16' hf hag hk4 hk hnear hh hh'; unfold bondScore
  rw [bondFit_eq hloc hfit h16 h16' hf hag hk4 hk hnear h i hh hh',
    (hsb R.params hfit R.coupling n s.bases (Y + siteOfInt h, i)).1,
    (hsb R.params hfit R.coupling n' s'.bases (Y' + siteOfInt h, i)).1,
    meanNorm_eq hloc hfit h16 h16' hf hag hk4 hk hnear h i hh hh']
end YangMills.Construction.WeightedResponses
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction
open Dobrushin FreeEnergies WeightedResponses StepSettings StepGas RenormalizationStepParameters StepCosts TorusFields
  TorusLumps CoreColumns BlockOffsets
open BlockAverages hiding unitStep
namespace ResponseInTheExpansion.FarSpin
open scoped Classical
variable {R : StepSetup} {n : ℕ} [NeZero n] {G : GasGround R n}
theorem spinLabelScore_eq_zero_of_not_mem {s : R.labels.Ω → ℝ} {i : G.GasSpin}
    {y : TorusSite (n * R.params.side)} (hy : y ∉ i.1.2) (v : G.SpinValue i) : spinLabelScore s G i y v = 0 := by
  rcases v with u | w
  · rfl
  · simp [spinLabelScore, hy]
section Means
variable {free : Finset (TorusBond (n * R.params.side))}
theorem _root_.YangMills.SharedProofs.inBalls_of_chartDensity_ne_zero (s : ChartSetting R n) {η : FreeCoords s.free}
    (h : chartDensity s η ≠ 0) : s.InBalls η := fun b => by
  have h2 := (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul h)) b (Finset.mem_univ _)
  unfold ColdStepAtMirrorFrames.cutoffFactor at h2; by_contra hc
  rw [if_neg (fun hlt => hc hlt.le)] at h2; exact h2 rfl
theorem chartDensity_nonneg (s : ChartSetting R n) (η : FreeCoords s.free) : 0 ≤ chartDensity s η := by
  unfold chartDensity ChartSetting.cutoffProduct
  refine mul_nonneg (Finset.prod_nonneg fun b _ => ?_) (Real.exp_pos _).le
  unfold ColdStepAtMirrorFrames.cutoffFactor; split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl
theorem settingMean_liveCase {s : ChartSetting R n}
    (hl : ∀ η, s.InBalls η → IsLiveState R.params R.coupling R.labelWeight (s.field η) s.support s.labelling)
    (bad : Finset (TorusBond (n * R.params.side))) (F : CaseFunction R n) : settingMean s bad (liveCaseFunction F) =
      weightedMean (chartDensity s) fun η => F (s.field η) s.support s.labelling bad s.bases := by
  exact WeightedMean.congr_support fun η hη => if_pos (hl η (SharedProofs.inBalls_of_chartDensity_ne_zero s hη))
end Means
section Atoms
def bondScoreMean (G : GasGround R n) (c : TorusBond n) (σ : G.Config) : ℝ := chartBondScore (configSetting G σ) c
structure FarSpinSetup (A : ResponseSetup R) (G : GasGround R n) : Prop where
  response : A.HasControl
  row : R.HasExpansions
  fit : R.params.Admissible
  comparison : ChartResponseComparisonAt R A
  n₀_le : R.params.n₀ ≤ n
  setting_admissible : ∀ σ, G.pairConstraint.IsAdmissible σ → (configSetting G σ).IsAdmissible
  chartDensity_facts : ∀ σ, G.pairConstraint.IsAdmissible σ → Integrable (chartDensity (configSetting G σ)) ∧
    0 < ∫ η, chartDensity (configSetting G σ) η
  settingMean_measurable : ∀ F : CaseFunction R n, IsMeasurableCaseFunction F →
    open Classical in Measurable fun σ : G.Config =>
      if G.pairConstraint.IsAdmissible σ then settingMean (configSetting G σ) (G.badBondsOf σ) F else 0
  C₀_ge : 12 + 40 * R.params.coupling ≤ A.responseParams.C₀
  abs_bondScore_le : ∀ (W : TorusField (n * R.params.side)) (V : TorusField n) (b : BaseChoice R.params.side n)
    (c : TorusBond n), |bondScore R.params R.coupling W V b c| ≤ 2
  measurable_bondScore : ∀ (b : BaseChoice R.params.side n) (c : TorusBond n),
    Measurable fun p : TorusField (n * R.params.side) × TorusField n => bondScore R.params R.coupling p.1 p.2 b c
variable {A : ResponseSetup R}
theorem FarSpinSetup.blockSide (h : FarSpinSetup A G) : IsBlockTorusSide R.params (n * R.params.side) :=
  IsBlockTorusSide.of_coarse_floor h.n₀_le
theorem FarSpinSetup.isLiveState (h : FarSpinSetup A G) {σ : G.Config} (hσ : G.pairConstraint.IsAdmissible σ)
    (η : FreeCoords (configSetting G σ).free) (hη : (configSetting G σ).InBalls η) :
    IsLiveState R.params R.coupling R.labelWeight ((configSetting G σ).field η) (configSetting G σ).support
      (configSetting G σ).labelling := isLiveState_chartField h.row h.fit h.n₀_le (h.setting_admissible σ hσ) hη
theorem agree_of_far_change (hodd : Odd R.params.side) {σ σ' : G.Config} {j : G.GasSpin}
    (hd : ∀ k, k ≠ j → σ k = σ' k) {Y : TorusSite n} {m : ℕ} (hg : m + 2 ≤ setGap {Y} j.1.core) : SettingsAgreeNear
    (configSetting G σ) (configSetting G σ') Y Y m := ClusterExpansionOfAStep.GasColumns.agree_of_one_far_spin G hodd
    (fun _ ha => hg.trans (CoreColumns.setGap_le (Finset.mem_singleton_self Y) ha)) hd
theorem FarSpinSetup.measurable_liveCaseFunction_centered (h : FarSpinSetup A G)
    (f : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side))) (y : TorusSite (n * R.params.side))
    (Yt : Finset (TorusSite (n * R.params.side))) (bad : Finset (TorusBond (n * R.params.side)))
    (b : StepCosts.BaseChoice R.params.side n) :
    Measurable fun p : TorusField (n * R.params.side) × (Yt → R.labels.Ω) =>
      liveCaseFunction (R := R) (n := n) (fun W Yt ωt _ _ => centeredHullResponse A.cold A.hull (n * R.params.side) y W Yt ωt f)
        p.1 Yt p.2 bad b :=
  centeredHullResponse_borel y Yt f (WeightedResponses.measurableSet_isLiveState Yt (h.row.2.borel _ h.blockSide Yt).1)
    (h.response.bounds.hull_borel _ h.blockSide y Yt f)
theorem FarSpinSetup.integrable_centeredHull (h : FarSpinSetup A G) {σ : G.Config}
    (hσ : G.pairConstraint.IsAdmissible σ) {f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)}
    (hsz : weightNorm R.params.side R.depth f ≤ 1) (y : TorusSite (n * R.params.side)) :
    Integrable fun η => centeredHullResponse A.cold A.hull (n * R.params.side) y ((configSetting G σ).field η)
      (configSetting G σ).support (configSetting G σ).labelling f * chartDensity (configSetting G σ) η := by
  have hm := (h.measurable_liveCaseFunction_centered f y (configSetting G σ).support
    (G.badBondsOf σ) (configSetting G σ).bases).comp
    ((ClusterExpansionOfAStep.ChartSetting.measurable_field (configSetting G σ)).prodMk
      (measurable_const (a := (configSetting G σ).labelling)))
  have hi := WeightedMean.integrable_mul_of_bound (h.chartDensity_facts σ hσ).1 (chartDensity_nonneg _) hm
    (M := A.responseParams.C₀ + chartSiteScore A (configSetting G σ) y) fun η hη => by
      have live := h.isLiveState hσ η (SharedProofs.inBalls_of_chartDensity_ne_zero _ hη)
      simp only [Function.comp_apply, liveCaseFunction, if_pos live]
      refine (h.response.bounds.size_hull _ h.blockSide y _ _ _ live f).trans (mul_le_of_le_one_right ?_ hsz)
      exact add_nonneg (zero_le_one.trans (h.response.params_admissible.one_le_C₀ h.fit.a_ge))
        (siteScore_nonneg_of_nonneg h.response.price.nonneg _ _ _)
  refine hi.congr (Filter.Eventually.of_forall fun η => ?_)
  by_cases hη : chartDensity (configSetting G σ) η = 0
  · simp only [hη, mul_zero]
  · have hl := h.isLiveState hσ η (SharedProofs.inBalls_of_chartDensity_ne_zero _ hη)
    simp only [Function.comp_apply, liveCaseFunction, if_pos hl]
theorem FarSpinSetup.integrable_bondScore (h : FarSpinSetup A G) {σ : G.Config} (hσ : G.pairConstraint.IsAdmissible σ)
    (c : TorusBond n) : Integrable fun η => bondScore R.params R.coupling ((configSetting G σ).field η)
    (configSetting G σ).coarse (configSetting G σ).bases c * chartDensity (configSetting G σ) η := by
  set s := configSetting G σ with hs
  have hm : Measurable fun η : FreeCoords s.free => bondScore R.params R.coupling (s.field η) s.coarse s.bases c := by
    have h2 : Measurable fun η : FreeCoords s.free => (s.field η, s.coarse) :=
      (ClusterExpansionOfAStep.ChartSetting.measurable_field s).prodMk measurable_const
    exact ((h.measurable_bondScore s.bases c).comp h2 :)
  exact WeightedMean.integrable_mul_of_bound (h.chartDensity_facts σ hσ).1 (chartDensity_nonneg _) hm (M := 2) fun η _ =>
    h.abs_bondScore_le _ _ _ _
theorem FarSpinSetup.gasSupportMean_eq (h : FarSpinSetup A G) {σ : G.Config}
    (hσ : G.pairConstraint.IsAdmissible σ) {f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)}
    (hsz : weightNorm R.params.side R.depth f ≤ 1) :
    gasSupportMean A G f σ = ∑ y ∈ lowerSites f, chartResponse A (configSetting G σ) y f +
      R.params.coupling / 2 * A.coeff * ∑ Y ∈ upperSites f, blockMean R.params.side (R.depth + 1) n Y f *
        ∑ i : Fin 4, (bondScoreMean G (Y, i) σ + bondScoreMean G (Y - unitStep n i, i) σ) -
      caseMean R ∅ (trivialField n) (emptyCoarseState R) (supportResponseSum A (trivialField n) f) := by
  obtain ⟨hdi, hdm⟩ := h.chartDensity_facts σ hσ
  let s := configSetting G σ; let d := chartDensity s
  let F (y) (η : FreeCoords s.free) :=
    centeredHullResponse A.cold A.hull (n * R.params.side) y (s.field η) s.support s.labelling f
  let B (c) (η : FreeCoords s.free) := bondScore R.params R.coupling (s.field η) G.coarse s.bases c
  let P (Y : TorusSite n) (i : Fin 4) (η : FreeCoords s.free) := B (Y, i) η + B (Y - unitStep n i, i) η
  let M (Y : TorusSite n) := blockMean R.params.side (R.depth + 1) n Y f
  let U (Y : TorusSite n) (η : FreeCoords s.free) := M Y * ∑ i, P Y i η
  have iF (y) : Integrable fun η => F y η * d η := h.integrable_centeredHull hσ hsz y
  have iB (c) : Integrable fun η => B c η * d η := h.integrable_bondScore hσ c
  have iP (Y i) : Integrable fun η => P Y i η * d η := by simp only [P, add_mul]; exact (iB _).add (iB _)
  have iU (Y) : Integrable fun η => U Y η * d η := by
    simp only [U, mul_assoc, Finset.sum_mul]; exact (integrable_finsetSum _ fun i _ => iP Y i).const_mul _
  have il : Integrable fun η => (∑ y ∈ lowerSites f, F y η) * d η := by
    simp only [Finset.sum_mul]; exact integrable_finsetSum _ fun y _ => iF y
  have iu : Integrable fun η => (R.params.coupling / 2 * A.coeff * ∑ Y ∈ upperSites f, U Y η) * d η := by
    simp only [mul_assoc, Finset.sum_mul]
    exact ((integrable_finsetSum _ fun Y _ => iU Y).const_mul A.coeff).const_mul _
  simp only [gasSupportMean, chartResponse, bondScoreMean, settingMean_liveCase (h.isLiveState hσ)]
  change weightedMean d (fun η => ((∑ y ∈ lowerSites f, F y η) +
    R.params.coupling / 2 * A.coeff * ∑ Y ∈ upperSites f, U Y η) - _) = _
  rw [WeightedMean.sub_const _ hdi hdm.ne' (by simp only [add_mul]; exact il.add iu),
    WeightedMean.add il iu, WeightedMean.sum _ (g := F) (fun y _ => iF y), WeightedMean.const_mul,
    WeightedMean.sum _ (g := U) (fun Y _ => iU Y)]
  congr 3; refine Finset.sum_congr rfl fun Y _ => ?_
  unfold U; rw [WeightedMean.const_mul, WeightedMean.sum _ (g := P Y) (fun i _ => iP Y i)]
  congr 1; exact Finset.sum_congr rfl fun i _ => WeightedMean.add (iB _) (iB _)
theorem FarSpinSetup.responses_close (h : FarSpinSetup A G) {σ σ' : G.Config}
    (hσ : G.pairConstraint.IsAdmissible σ) (hσ' : G.pairConstraint.IsAdmissible σ')
    {j : G.GasSpin} (hd : ∀ k, k ≠ j → σ k = σ' k) {Y : TorusSite n} {m : ℕ}
    (hm : (R.range : ℝ) / (4 * R.params.side) ≤ m) (hg : m + 2 ≤ setGap {Y} j.1.core) :
    ChartResponsesClose A (configSetting G σ) (configSetting G σ') Y Y (Real.exp (-(R.params.rt * m / 2 ^ 5))) :=
  (h.comparison.2 n n _ _ Y Y m h.n₀_le h.n₀_le (h.setting_admissible σ hσ)
    (h.setting_admissible σ' hσ')).1 (agree_of_far_change h.fit.L_odd hd hg) hm
theorem FarSpinSetup.abs_bondScoreMean_sub_le (h : FarSpinSetup A G) {σ σ' : G.Config}
    (hσ : G.pairConstraint.IsAdmissible σ) (hσ' : G.pairConstraint.IsAdmissible σ')
    {j : G.GasSpin} (hd : ∀ k, k ≠ j → σ k = σ' k) {Y : TorusSite n} {m : ℕ}
    (hm : (R.range : ℝ) / (4 * R.params.side) ≤ m) (hg : m + 2 ≤ setGap {Y} j.1.core)
    {c : (Fin 4 → ℤ) × Fin 4} (hc : IsBondAtOrigin c) :
    |bondScoreMean G (bondFrom Y c) σ - bondScoreMean G (bondFrom Y c) σ'| ≤
      2 * Real.exp (-(R.params.rt * m / 2 ^ 5)) := by
  exact ((h.responses_close hσ hσ' hd hm hg).2 c hc).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))

theorem chartSiteScore_eq (A : ResponseSetup R) {n' : ℕ} [NeZero n'] {s : ChartSetting R n} {s' : ChartSetting R n'}
    {Y : TorusSite n} {Y' : TorusSite n'} {m : ℕ} {o : Fin 4 → ℤ}
    (ag : SettingsAgreeAwayFromFrames s s' Y Y' m) (ho : o ∈ centredCube R.params.side) :
    chartSiteScore A s (fineSite R.params.side Y 0 o) = chartSiteScore A s' (fineSite R.params.side Y' 0 o) := by
  have hb0 : OffsetInBox m (0 : Fin 4 → ℤ) := fun i => by simp
  unfold chartSiteScore siteScore; by_cases hz : fineSite R.params.side Y 0 o ∈ s.support
  · have hz' := (ag.support_iff 0 o hb0 ho).mp hz
    rw [dif_pos hz, dif_pos hz', ag.labelling_eq 0 o hz hz' hb0 ho]
  · rw [dif_neg hz, dif_neg (mt (ag.support_iff 0 o hb0 ho).mpr hz)]
theorem FarSpinSetup.responseObservable (st : FarSpinSetup A G) {c : ℝ}
    (paid : SpinScoreIntegralBound A G (G.spinActivity c)) (Z : TorusSite n)
    (o : Fin 4 → ℤ) (ho : o ∈ centredCube R.params.side)
    (h h₀ : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side))) {u : ℝ}
    (hread : ∀ s : ChartSetting R n, s.IsAdmissible → chartResponse A s (fineSite R.params.side Z 0 o) h =
      chartResponse A s (fineSite R.params.side Z 0 o) h₀)
    (hu : weightNorm R.params.side R.depth h₀ ≤ u) (hu0 : 0 ≤ u) :
    IsGasObservable G Z c A.responseParams.C₀ u (recordedSiteScore A G (fineSite R.params.side Z 0 o))
      (fun σ => chartResponse A (configSetting G σ) (fineSite R.params.side Z 0 o) h)
      (fun σ => chartSiteScore A (configSetting G σ) (fineSite R.params.side Z 0 o)) := by
  let y := fineSite R.params.side Z 0 o
  have hpr := st.response.price
  have hs0 (σ) : 0 ≤ chartSiteScore A (configSetting G σ) y := siteScore_nonneg_of_nonneg hpr.nonneg _ _ _
  have hc := st.response.params_admissible.one_le_C₀ st.fit.a_ge
  refine ⟨hc, hu0, siteScore_nonneg_of_nonneg hpr.nonneg _ _ _, ?_, ?_, @fun σ hσ => ?_, ?_, ?_⟩
  · let F : CaseFunction R n := fun W Yt ωt _ _ => centeredHullResponse A.cold A.hull (n * R.params.side) y W Yt ωt h
    convert (st.settingMean_measurable (liveCaseFunction F) (st.measurable_liveCaseFunction_centered h y)) using 1
    funext σ; unfold restrictAdmissible; split_ifs with hσ
    · exact (settingMean_liveCase (st.isLiveState hσ) (G.badBondsOf σ) F).symm
    · rfl
  · refine ClusterExpansionOfAStep.GasWeight.measurable_on_admissible_configs G st.setting_admissible
      (fun s _ => chartSiteScore A s y) ?_
    intro bd X _ Yt free bad b base ω hb hω hs; exact (measurable_siteScore hpr.borel Yt y).comp hω
  · have hs := st.setting_admissible σ hσ; rw [hread _ hs]
    exact (st.comparison.1 n _ st.n₀_le hs y h₀).trans
      (mul_le_mul_of_nonneg_left hu (add_nonneg (zero_le_one.trans hc) (hs0 σ)))
  · refine ⟨Finset.univ.filter fun i : G.GasSpin => y ∈ i.1.2, fun i => spinLabelScore A.score G i y,
      ⟨?_, fun i => measurable_spinLabelScore hpr.borel i y, ?_, ?_⟩⟩
    · intro i hi
      have hblock : parentBlock R.params.side y = Z := by
        unfold y; rw [parentBlock_fineSite st.fit.L_odd Z 0 o ho, siteOfInt_zero_offset, add_zero]
      exact GasSupport.Meets.mem_core (Or.inr ⟨y, (Finset.mem_filter.mp hi).2, hblock⟩)
    · intro σ hσ; rcases FreeEnergies.siteScore_cases A G σ y with ⟨-, h⟩ | ⟨i, hi, hv, h⟩
      · exact Or.inl h.le
      · exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hv, h.le⟩
    · refine @fun i _ σ hσ => le_trans ?_ (paid i σ hσ); refine lintegral_mono fun v => ?_
      have ht := FreeEnergies.sum_spinLabelScore_le_spinScore (A := A) hpr.nonneg i v {y}
      rw [Finset.sum_singleton] at ht; gcongr
  · intro i σ σ' hσ hσ' hd m hm hg; have ag := agree_of_far_change (G := G) st.fit.L_odd hd hg
    refine ⟨chartSiteScore_eq A ag.toSettingsAgreeAwayFromFrames ho, ?_⟩
    rw [hread _ (st.setting_admissible σ hσ), hread _ (st.setting_admissible σ' hσ')]
    have key := (st.responses_close hσ hσ' hd hm hg).1 o ho h₀ h₀ (fun _ _ _ _ _ => rfl)
    exact key.trans (mul_le_mul_of_nonneg_left hu (mul_nonneg (add_nonneg zero_le_one (hs0 σ)) (Real.exp_pos _).le))

theorem FarSpinSetup.measurable_bondScoreMean (h : FarSpinSetup A G) (c : TorusBond n) :
    open Classical in Measurable fun σ => if G.pairConstraint.IsAdmissible σ then FarSpin.bondScoreMean G c σ else 0 := by
  have hc (σ : G.Config) : (configSetting G σ).coarse = G.coarse := rfl
  simp only [bondScoreMean, chartBondScore, hc]
  refine h.settingMean_measurable (fun W _ _ _ b => bondScore R.params R.coupling W G.coarse b c) ?_
  intro Yt bad b
  have hm : Measurable fun p : TorusField (n * R.params.side) × (Yt → R.labels.Ω) => (p.1, G.coarse) :=
    measurable_fst.prodMk measurable_const
  simpa only [Function.comp_def] using (h.measurable_bondScore b c).comp hm
theorem FarSpinSetup.abs_bondScoreMean_le (h : FarSpinSetup A G) (σ : G.Config) (c : TorusBond n) :
    |bondScoreMean G c σ| ≤ 2 :=
  WeightedMean.abs_le (by norm_num) (FarSpin.chartDensity_nonneg _) fun η _ => h.abs_bondScore_le _ _ _ _
theorem FarSpinSetup.scoreObservable (st : FarSpinSetup A G) (c : ℝ)
    (Z : TorusSite n) (b : (Fin 4 → ℤ) × Fin 4) (hb : IsBondAtOrigin b) : IsGasObservable G Z c A.responseParams.C₀ 1 0
      (fun σ => chartBondScore (configSetting G σ) (bondFrom Z b)) (fun _ => 0) := by
  have hsize : 2 ≤ A.responseParams.C₀ := by linarith only [st.response.params_admissible.C₀_ge, st.fit.a_ge]
  refine ⟨(by norm_num : (1 : ℝ) ≤ 2).trans hsize, zero_le_one, le_rfl, st.measurable_bondScoreMean _, ?_, ?_, ?_, ?_⟩
  · convert (measurable_const (a := (0 : ℝ)) (β := G.Config)) using 1
    funext σ; simp [restrictAdmissible]
  · exact fun σ _ => by simpa only [bondScoreMean, add_zero, mul_one] using (st.abs_bondScoreMean_le σ (bondFrom Z b)).trans hsize
  · exact ⟨∅, fun _ _ => 0, ⟨by simp, fun _ => measurable_const, fun _ _ => Or.inl le_rfl, by simp⟩⟩
  · exact @fun i σ σ' hσ hσ' hd m hm hg => ⟨rfl, by simpa using (st.responses_close hσ hσ' hd hm hg).2 b hb⟩
end Atoms
-- Parents
theorem parentBlock_mem_weightSupportSites {L t n : ℕ} [NeZero L] [NeZero n] (f : PlaquetteWeight (fineSide L (t + 1) n))
    {y : TorusSite (n * L)} (hy : y ∈ weightSupportSites L t (n * L) f) :
    parentBlock L y ∈ weightSupportSites L (t + 1) n f := by
  rw [← image_weightSupportSites f]; exact Finset.mem_image_of_mem _ hy
-- Main
variable {A : ResponseSetup R}
theorem abs_gasSupportMean_sub_le (h : FarSpinSetup A G)
    {f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)} (hsz : weightNorm R.params.side R.depth f ≤ 1)
    (hhat : ∀ Y, |blockMean R.params.side (R.depth + 1) n Y f| ≤ 1) (hne : (upperSites f).Nonempty)
    {σ₁ σ₀ : G.Config} (h₁ : G.pairConstraint.IsAdmissible σ₁) (h₀ : G.pairConstraint.IsAdmissible σ₀)
    {j : G.GasSpin} (hd : ∀ k, k ≠ j → σ₁ k = σ₀ k) {m : ℕ}
    (hm : (R.range : ℝ) / (4 * R.params.side) ≤ m) (hg : ∀ Y ∈ upperSites f, m + 2 ≤ setGap {Y} j.1.core) :
    |gasSupportMean A G f σ₁ - gasSupportMean A G f σ₀| ≤
      4 * lowerSizeConst A f * spinScore A G (lowerSites f) σ₀ * Real.exp (-(R.params.rt * m / 2 ^ 5)) := by
  set E := Real.exp (-(R.params.rt * m / 2 ^ 5)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  set As := lowerSites f with hAs; set Ap := upperSites f with hAp
  have hpar : (open Classical in As.image (parentBlock R.params.side)) = Ap := image_weightSupportSites f
  have hcard : Ap.card ≤ As.card := hpar ▸ Finset.card_image_le
  have hnA : As.Nonempty := Finset.image_nonempty.mp (hpar.symm ▸ hne : (As.image (parentBlock R.params.side)).Nonempty)
  have hcA : (0 : ℝ) < As.card := by exact_mod_cast hnA.card_pos
  set sh : TorusSite (n * R.params.side) → ℝ := fun y => chartSiteScore A (configSetting G σ₀) y with hsh
  rw [h.gasSupportMean_eq h₁ hsz, h.gasSupportMean_eq h₀ hsz]
  have site (y) (hy : y ∈ As) : |chartResponse A (configSetting G σ₁) y f - chartResponse A (configSetting G σ₀) y f| ≤ (1 + sh y) * E := by
    obtain ⟨o, ho, he⟩ := exists_fineSite_of_parentBlock h.fit.L_odd (parentBlock R.params.side y) y rfl
    have ag := h.responses_close h₀ h₁ (fun k hk => (hd k hk).symm) hm (hg _ (parentBlock_mem_weightSupportSites f hy))
    have b := ag.1 o ho f f (fun _ _ _ _ _ => rfl); rw [← he, abs_sub_comm] at b
    exact b.trans (mul_le_of_le_one_right (mul_nonneg
      (add_nonneg zero_le_one (siteScore_nonneg_of_nonneg h.response.price.nonneg _ _ _)) hE0) hsz)
  have bond (Y) (hY : Y ∈ Ap) (i : Fin 4) : |bondScoreMean G (Y, i) σ₁ - bondScoreMean G (Y, i) σ₀| ≤ 2 * E ∧
      |bondScoreMean G (Y - unitStep n i, i) σ₁ - bondScoreMean G (Y - unitStep n i, i) σ₀| ≤ 2 * E := by
    constructor
    · simpa only [bondFrom_origin] using
        h.abs_bondScoreMean_sub_le h₁ h₀ hd hm (hg Y hY) (c := (0, i)) (Or.inl rfl)
    · simpa only [bondFrom_predecessor] using
        h.abs_bondScoreMean_sub_le h₁ h₀ hd hm (hg Y hY) (c := (-(Pi.single i 1), i)) (Or.inr rfl)
  set cc := R.params.coupling / 2 * A.coeff with hcc
  set vv := caseMean R ∅ (trivialField n) (emptyCoarseState R) (supportResponseSum A (trivialField n) f) with hvv
  have h8 : (8 : ℝ) * (2 * E) = 16 * E := by ring
  have comparison := GasResponse.abs_expansion_sub_le As Ap
    (fun y => chartResponse A (configSetting G σ₁) y f) (fun y => chartResponse A (configSetting G σ₀) y f)
    (fun y => (1 + sh y) * E) (fun Y i => bondScoreMean G (Y, i) σ₁) (fun Y i => bondScoreMean G (Y, i) σ₀)
    (fun Y i => bondScoreMean G (Y - unitStep n i, i) σ₁) (fun Y i => bondScoreMean G (Y - unitStep n i, i) σ₀)
    (fun Y => blockMean R.params.side (R.depth + 1) n Y f) cc vv (2 * E) site bond (fun Y _ => hhat Y)
  rw [h8] at comparison
  have ha := h.fit.a_ge; have hC := h.C₀_ge
  have hcc' : |cc| ≤ R.params.coupling := by
    rw [hcc, abs_mul, abs_of_nonneg (by linarith : 0 ≤ R.params.coupling / 2)]
    nlinarith [h.response.abs_coeff_le, abs_nonneg A.coeff]
  set Ss := ∑ y ∈ As, sh y with hSs
  have hSs0 : 0 ≤ Ss := Finset.sum_nonneg fun y _ => siteScore_nonneg_of_nonneg h.response.price.nonneg _ _ _
  have hN : spinScore A G As σ₀ = 1 + (As.card : ℝ)⁻¹ * Ss := (gasMeanSiteScore_eq_spinScore (A := A) h₀ As).symm
  have hNc : (As.card : ℝ) * spinScore A G As σ₀ = As.card + Ss := hN.symm ▸ (by field_simp)
  have hsum : ∑ y ∈ As, (1 + sh y) * E = (As.card + Ss) * E := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have hAc : (Ap.card : ℝ) ≤ As.card := by exact_mod_cast hcard
  have hcost : |cc| * ((Ap.card : ℝ) * (16 * E)) ≤ R.params.coupling * ((As.card : ℝ) * (16 * E)) :=
    mul_le_mul hcc' (mul_le_mul_of_nonneg_right hAc (by positivity)) (by positivity) (by linarith)
  refine comparison.trans ((add_le_add le_rfl hcost).trans ?_); rw [hsum]
  have hcap : 1 + 16 * R.params.coupling ≤ 4 * A.responseParams.C₀ := by linarith
  have hadj := mul_le_mul_of_nonneg_right hcap (mul_nonneg (add_nonneg hcA.le hSs0) hE0)
  change _ ≤ 4 * (A.responseParams.C₀ * (As.card : ℝ)) * spinScore A G As σ₀ * E
  have hra : 0 ≤ R.params.coupling := by linarith
  linarith only [hadj, congrArg (fun z => A.responseParams.C₀ * z * E) hNc, mul_nonneg (mul_nonneg hra hSs0) hE0]
theorem withFarSpinSetup (htwo : ChartResponseComparison) (hsc : BondScoreProperties)
    (hcfg : ClusterExpansionOfAStep.GasConfigIsAdmissibleSetting) (hmass : SettingMassEqIntegral)
    (hborel : settingMeanMeasurableStatement) : AtEveryControlledStep fun _ R A =>
    ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround → FarSpinSetup A G := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and htwo (AtSmallStepRate.and hmass hborel)) ?_
  rintro T hT ⟨H₃, ⟨y₄, H₄⟩, H₅⟩ K; obtain ⟨y₃, H₃⟩ := H₃ K; obtain ⟨y₅, H₅⟩ := H₅ K
  obtain ⟨y₈, H₈⟩ := hcfg T hT
  refine ⟨max T.floorMin (max y₃ (max y₄ (max y₅ (max y₈ (200 * T.B))))), fun y hy R A hK hAT n _ G hG => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨hy0, hy3, hy4, hy5, hy8, hy9⟩ := hy
  have hOT := hAT.onFamily; have hfit := hOT.params_admissible hT hy0
  have hn := StepGas.GasGround.canonical_side_le hG
  have hadm := H₈ y hy8 R hOT (hAT.nextCoupling_le (hy9.trans hOT.le_coupling)) n G hG
  exact {
    response := hAT.admissible
    row := hOT.isStep.1
    fit := hfit
    comparison := H₃ y hy3 R A hK hAT
    n₀_le := hn
    setting_admissible := hadm
    chartDensity_facts := fun σ hσ => by
      obtain ⟨a1, a2, -⟩ := H₄ y hy4 R hOT n (hOT.n₀_eq ▸ hn) (configSetting G σ) (hadm σ hσ); exact ⟨a1, a2⟩
    settingMean_measurable := H₅ y hy5 R A hK hAT n G hG
    C₀_ge := by linarith only [hAT.admissible.params_admissible.C₀_ge]
    abs_bondScore_le := fun W V b c => (hsc R.params hfit R.coupling n b c).2.2.1 W V
    measurable_bondScore := fun b c => (hsc R.params hfit R.coupling n b c).2.2.2 }

theorem gasSupportFarSpinBoundsAt_holds (st : FarSpinSetup A G)
    {f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)} (hsz : weightNorm R.params.side R.depth f ≤ 1)
    (hhat : ∀ Y, |blockMean R.params.side (R.depth + 1) n Y f| ≤ 1) (hne : (upperSites f).Nonempty)
    (hmeas : ∀ (Yt : Finset (TorusSite (n * R.params.side))) (bad : Finset (TorusBond (n * R.params.side)))
      (b : BaseChoice R.params.side n),
      Measurable fun p : TorusField (n * R.params.side) × (Yt → R.labels.Ω) =>
        liveCaseFunction (centeredSupportResponse A G.coarse f) p.1 Yt p.2 bad b)
    (hsize : ∀ (W : TorusField (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω)
      (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n),
      IsLiveState R.params R.coupling R.labelWeight W Yt ωt → |centeredSupportResponse A G.coarse f W Yt ωt bad b| ≤
        4 * lowerSizeConst A f * meanSiteScore A.score (lowerSites f) Yt ωt) : GasSupportFarSpinBoundsAt A G f := by
  refine ⟨st.settingMean_measurable _ hmeas, fun σ hσ => ?_, fun _ _ _ _ hv h₀ hd hm hg => abs_gasSupportMean_sub_le st hsz hhat hne hv h₀ hd hm hg⟩
  · obtain ⟨hdi, hdm⟩ := st.chartDensity_facts σ hσ
    have e0 : gasSupportMean A G f σ = weightedMean (chartDensity (configSetting G σ)) fun η =>
        centeredSupportResponse A G.coarse f ((configSetting G σ).field η) (configSetting G σ).support
          (configSetting G σ).labelling (G.badBondsOf σ) (configSetting G σ).bases :=
      settingMean_liveCase (fun η hη => st.isLiveState hσ η hη) _ _
    refine e0.symm ▸ WeightedMean.abs_le_of_pos_mass hdm (chartDensity_nonneg _) fun η hη₀ => ?_
    have hη := SharedProofs.inBalls_of_chartDensity_ne_zero _ hη₀
    rw [← gasMeanSiteScore_eq_spinScore hσ]
    exact hsize _ _ _ (G.badBondsOf σ) (configSetting G σ).bases (st.isLiveState hσ η hη)
end ResponseInTheExpansion.FarSpin
end YangMills.Construction
end

namespace YangMills.Construction.ResponseInTheExpansion
open MeasureTheory
open WeightedResponses StepSettings TorusFields TorusLumps BlockOffsets TorusBalls RenormalizationStepParameters StepGas
  ColdStepAtMirrorFrames ClusterExpansionOfAStep ClusterExpansionOfAStep.BallLaws SettingShifts ConvexDecoupling
namespace FarSupports
-- Setting
variable {R : StepSetup} (A : ResponseSetup R) {n : ℕ} [NeZero n]
theorem blockBondScores_eq_of_coordsAgreeNear (hS : BondScoresAgreeNearBlocks) (hfit : R.params.Admissible)
    {s : ChartSetting R n} (hs : s.IsAdmissible) {Y : TorusSite n} {k : ℕ} (hk : 7 ≤ k) (hn : 2 * k + 2 < n)
    {η η' : FreeCoords s.free} (hnear : CoordsAgreeNear s s Y Y k η η') :
    blockBondScores (s.field η) s.coarse s.bases Y = blockBondScores (s.field η') s.coarse s.bases Y := by
  unfold blockBondScores; have hn16 : 16 ≤ n := by omega
  have hag := settingsAgreeNear_refl s hs Y k hn
  refine Finset.sum_congr rfl fun i _ => ?_
  have box0 : OffsetInBox 1 (0 : Fin 4 → ℤ) := fun l => by simp
  have box1 : OffsetInBox 1 (Pi.single i 1 : Fin 4 → ℤ) := fun l => by
    rcases (open Classical in Decidable.em (l = i)) with rfl | h
    · simp
    · simp [Pi.single_eq_of_ne h]
  have box2 : OffsetInBox 1 (-(Pi.single i 1) : Fin 4 → ℤ) := fun l => by simpa using box1 l
  have e1 := hS R n n s s Y Y k k η η' 0 i hfit hn16 hn16 hs.subset_chart hag (by omega) le_rfl hnear box0
    (by simpa using box1)
  have e2 := hS R n n s s Y Y k k η η' (-(Pi.single i 1)) i hfit hn16 hn16 hs.subset_chart hag (by omega) le_rfl
    hnear box2 (by simpa using box0)
  have o0 : Y + siteOfInt (0 : Fin 4 → ℤ) = Y := funext fun l => by simp [siteOfInt]
  have o1 : Y + siteOfInt (-(Pi.single i 1) : Fin 4 → ℤ) = Y - unitStep n i := by
    rw [BlockOffsets.unitStep_eq_siteOfInt, sub_eq_add_neg]; congr 1
    funext l; simp [siteOfInt]
  rw [o0] at e1; rw [o1] at e2; rw [e1, e2]
end FarSupports

open ProbabilityTheory
open scoped Classical
open FreeEnergies CoreColumns StepCosts ConvexDecoupling ClusterExpansionOfAStep FarWeightVariables SettingShifts
open BlockAverages hiding unitStep

theorem separatedProductInChart (hconv : SettingsUniformlyConvex) (htie : ChartPotentialConvex)
    (hsplit : ProductMeanNearMeanProduct) (hnum : PolynomialBelowExponential) (hS : BondScoresAgreeNearBlocks)
    (hsize : centeredSupportResponseBounds) : separatedProductInChartStatement := by
  obtain ⟨rf, hrf, Hf⟩ := factorization_of_coordinate_locality hconv htie hsplit hnum
  obtain ⟨rs, hrs, Hs⟩ := hsize
  refine ⟨fun p => min (rf p) (rs p), fun p => lt_min (hrf p) (hrs p), fun T hT hrt K => ?_⟩
  obtain ⟨yf, C, -, hfloor, hC, Hf⟩ := Hf T hT (hrt.trans (min_le_left _ _))
  obtain ⟨ys, Hs⟩ := Hs T hT (hrt.trans (min_le_right _ _)) K
  refine ⟨max yf ys, C, hC, fun y hy R A hK hAT n _ s hn hs bad ι I f D hI hFsep => ?_⟩
  have hon := hAT.onFamily; have hyf := (le_max_left _ _).trans hy
  have hys := (le_max_right _ _).trans hy; have hfit := hon.params_admissible hT (hfloor.trans hyf)
  have hodd : Odd R.params.side := by rw [hon.params_eq]; exact hT.L_odd
  have hside : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn
  have live (η : FreeCoords s.free) (hη : s.InBalls η) := isLiveState_chartField hon.isStep.1 hfit hn hs hη
  let X (i : ι) := centeredSupportResponse A s.coarse (f i)
  let Xv (i : ι) (η : FreeCoords s.free) := X i (s.field η) s.support s.labelling bad s.bases
  let onChart (η : FreeCoords s.free) : TorusField (n * R.params.side) × (s.support → R.labels.Ω) :=
    (s.field η, s.labelling)
  let onCase (i : ι) (p : TorusField (n * R.params.side) × (s.support → R.labels.Ω)) : ℝ :=
    liveCaseFunction (X i) p.1 s.support p.2 bad s.bases
  let G (i : ι) : FreeCoords s.free → ℝ := onCase i ∘ onChart
  let P (i : ι) := lowerMajorant A (f i) s.support s.labelling
  have sizes (i : ι) (hi : i ∈ I) := Hs y hys R A hK hAT n hn s.coarse (f i)
    (hFsep.weightNorm_le i hi) (hFsep.nonempty i hi)
  have hfield : Measurable onChart := (ClusterExpansionOfAStep.ChartSetting.measurable_field s).prodMk measurable_const
  have hcase (i : ι) (hi : i ∈ I) : Measurable (onCase i) := (sizes i hi).1 s.support bad s.bases
  have hGm (i : ι) (hi : i ∈ I) : Measurable (G i) := Measurable.comp (g := onCase i) (f := onChart) (hcase i hi) hfield
  have hGv (i : ι) (η : FreeCoords s.free) (hη : s.InBalls η) : G i η = Xv i η := by
    simp only [G, Function.comp_apply, onChart, onCase, Xv, liveCaseFunction, if_pos (live η hη)]
  have hsizeG (i : ι) (hi : i ∈ I) (η : FreeCoords s.free) (hη : s.InBalls η) : |G i η| ≤ P i := by
    simpa only [hGv i η hη] using! (sizes i hi).2.2 (s.field η) s.support s.labelling bad s.bases (live η hη)
  have hSA : ∑ i ∈ I, ((upperSites (f i)).card : ℝ) ≤ totalLowerSites I f :=
    Finset.sum_le_sum fun i _ => Nat.cast_le.mpr (FreeEnergies.card_upperSites_le (R := R) (f i))
  refine Hf y hyf R hon n s hn hs ι I (fun i => upperSites (f i)) G P
    (totalLowerSites I f) D hI hFsep.nonempty hSA hFsep.range_le
    (fun i hi j hj hij Y hY Y' hY' => hFsep.separated i hi j hj hij Y (TorusLumps.subset_thickening_self _ 2 hY) Y'
    (TorusLumps.subset_thickening_self _ 2 hY')) hGm hsizeG (fun i hi hk hkn hrm η η' hη hη' hnear => ?_)
  rw [hGv i η hη, hGv i η' hη']; simp only [Xv, X, P]
  let k := D / 8; have hResp := hAT.admissible
  let mass := ((lowerSites (f i)).card : ℝ) * meanSiteScore A.score (lowerSites (f i)) s.support s.labelling
  have hMass : 0 ≤ mass := mul_nonneg (Nat.cast_nonneg _)
    (zero_le_one.trans (one_le_meanSiteScore_of_nonneg hResp.price.nonneg _ _ _))
  have hC : 1 ≤ 4 * A.responseParams.C₀ := by linarith only [hResp.params_admissible.one_le_C₀ hfit.a_ge]
  have hBound : mass ≤ lowerMajorant A (f i) s.support s.labelling := calc
    mass ≤ (4 * A.responseParams.C₀) * mass := le_mul_of_one_le_left hMass hC
    _ = _ := by unfold mass lowerMajorant lowerSizeConst; ring
  set As := weightSupportSites R.params.side R.depth (n * R.params.side) (f i) with hAs
  set Ap := weightSupportSites R.params.side (R.depth + 1) n (f i) with hAp
  set E := Real.exp (-R.params.decayRate * ((R.params.side * k - R.params.side : ℕ) : ℝ)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have scores : ∑ Y ∈ Ap, blockMean R.params.side (R.depth + 1) n Y (f i) *
          blockBondScores (s.field η) s.coarse s.bases Y =
      ∑ Y ∈ Ap, blockMean R.params.side (R.depth + 1) n Y (f i) * blockBondScores (s.field η') s.coarse s.bases Y := by
    refine Finset.sum_congr rfl fun Y hY => ?_
    rw [FarSupports.blockBondScores_eq_of_coordsAgreeNear hS hfit hs hk hkn (hnear Y hY)]
  simp only [centeredSupportResponse, sub_sub_sub_cancel_right, supportResponseSum, ← hAs, ← hAp]
  rw [scores, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  have hn2 : 2 ≤ n := by omega
  have one (y) (hy : y ∈ As) :
      |centeredHullResponse A.cold A.hull (n * R.params.side) y (s.field η) s.support s.labelling (f i) -
        centeredHullResponse A.cold A.hull (n * R.params.side) y (s.field η') s.support s.labelling (f i)| ≤
        (1 + siteScore A.score s.support s.labelling y) * E := by
    have hY := FarSpin.parentBlock_mem_weightSupportSites (f i) hy
    obtain ⟨o, ho, hyo⟩ := exists_fineSite_of_parentBlock hodd (parentBlock R.params.side y) y rfl
    have hst := statesAgreeNear_of_chartSettings hodd hn2 hn2 hs.subset_chart
      (settingsAgreeNear_refl s hs _ k hkn) (by omega) le_rfl (hnear _ hY) ho le_rfl
    rw [← hyo] at hst
    have := hResp.bounds.forget (n * R.params.side) (n * R.params.side) hside hside (s.field η) (s.field η')
      s.support s.support s.labelling s.labelling y y
      (R.params.side * k - R.params.side) (f i) (f i) (live η hη) (live η' hη') hrm hst (fun _ _ _ _ _ => rfl)
    have hs0 := add_nonneg zero_le_one
      (WeightedResponses.siteScore_nonneg_of_nonneg hResp.price.nonneg s.support s.labelling y)
    exact this.trans (mul_le_of_le_one_right (mul_nonneg hs0 hE0) (hFsep.weightNorm_le i hi))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum one).trans ?_); rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (le_of_eq ?_) hE0).trans (mul_le_mul_of_nonneg_right hBound hE0)
  have hnAs : As.Nonempty := lowerSites_nonempty (hFsep.nonempty i hi)
  have hc : (As.card : ℝ) ≠ 0 := by positivity [hnAs.card_pos]
  show _ = (As.card : ℝ) * (1 + (As.card : ℝ)⁻¹ * ∑ y ∈ As, siteScore A.score s.support s.labelling y)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; field_simp
end YangMills.Construction.ResponseInTheExpansion
