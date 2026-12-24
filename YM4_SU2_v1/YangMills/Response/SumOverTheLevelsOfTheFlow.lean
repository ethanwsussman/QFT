import YangMills.Response.Observables.MomentsOfTheFlow
import YangMills.Response.Observables.LevelsOfAFlow
import YangMills.Response.Observables.CasesAtAMarkedStep
import YangMills.Response.Correlations.ObservablesCompletedByScores
import YangMills.Response.Observables.PairsAtALevel
namespace YangMills.Construction.FreeEnergies
section
open StepSettings StepGas TorusFields TorusLumps RenormalizationStepParameters WeightedResponses
structure IsImageTower (Tb : ParameterAssignment) (y : ℝ) (T : StageTower (Tb.stepParameters y)) (β : ℝ) (k : ℕ) : Prop
    extends ResponseInTheExpansion.IsTowerAtParameters Tb y T β k where
  siteDensities_eq : ∀ j < k, T.siteDensities (T.stage j).toStepSetup = (T.stage j).toStepSetup.stateDensity Tb.lam
  step_data : ∀ j ≤ k, (T.stage j).toStepSetup.IsSymmetricWeight ∧
    (T.stage j).nextCoupling = (T.stage j).toStepSetup.shiftedCoupling Tb.lam ∧
    |(T.stage j).nextCoupling - (T.stage j).coupling| ≤ 2 * Tb.B

theorem IsImageTower.mono {Tb : ParameterAssignment} {y β : ℝ} {T : StageTower (Tb.stepParameters y)} {k t : ℕ}
    (h : IsImageTower Tb y T β k) (ht : t ≤ k) : IsImageTower Tb y T β t := ⟨h.toIsTowerAtParameters.mono ht,
    fun j hj => h.siteDensities_eq j (hj.trans_le ht), fun j hj => h.step_data j (hj.trans ht)⟩
end
open MeasureTheory
noncomputable section
open TorusLumps TorusFields StepGas StepSettings WeightedResponses ResponseInTheExpansion ClusterExpansionOfAStep
variable {ℓ : StepParameters} {T : StageTower ℓ}
def functionSites (L : ℕ) [NeZero L] (f : FinePlaquetteFunction) (s n : ℕ) [NeZero n] : Finset (TorusSite n) :=
  weightSupportSites L s n (fineWeight f (fineSide L s n))
def fittedResponse (S : ScoredStageTower T) (f : FinePlaquetteFunction) (s n : ℕ)
    [NeZero n] (q : StageState T s n) : ℝ := ∑ z ∈ functionSites ℓ.side f s n,
    centeredHullResponse (S.setup s).cold (S.setup s).hull n z q.1 q.2.1 q.2.2 (fineWeight f _)
def scoreMeanOver (S : ScoredStageTower T) (f : FinePlaquetteFunction) (s n : ℕ) [NeZero n]
    (q : StageState T s n) : ℝ := meanSiteScore (S.setup s).score (functionSites ℓ.side f s n) q.2.1 q.2.2
def centering (S : ScoredStageTower T) (f : FinePlaquetteFunction) : (s n : ℕ) → [NeZero n] → ℝ
  | 0, _, _ => 0
  | s + 1, n, _ => centering S f s (n * ℓ.side) +
      caseMean (T.stage s).toStepSetup (n := n) ∅ (trivialField n) (emptyCoarseState _)
        (supportResponseSum (S.setup s) (trivialField n) (fineWeight f _))
def completedCentered (S : ScoredStageTower T) (f : FinePlaquetteFunction) (s n : ℕ) [NeZero n]
    (u : MarkedSample ℓ s n) : ℝ := completedObservable T S.coeffs s n (fineWeight f _) u - centering S f s n
def conditionalProduct (S : ScoredStageTower T) (β : ℝ) {k : ℕ} (f : Fin k → FinePlaquetteFunction)
    (I : Finset (Fin k)) (s n : ℕ) [NeZero n] : MarkedSample ℓ s n → ℝ :=
  (markedSampleLaw T β s n)[fun u => ∏ i ∈ I, completedCentered S (f i) s n u | stageSigma T s n]
end

def ReadsCasesAt {ℓ : TorusLumps.StepParameters} (T : WeightedResponses.StageTower ℓ) (β : ℝ) (s n : ℕ) [NeZero n] : Prop :=
  let μ := WeightedResponses.markedSampleLaw T β (s + 1) n
  ∀ (F φ : TorusFields.TorusField n → WeightedResponses.CaseFunction (T.stage s).toStepSetup n),
    Measurable (caseOnState T s n F) → Measurable (caseOnState T s n φ) →
    (∀ᵐ x ∂μ, CaseIntegrableAtSample T s n F x) → (∀ᵐ x ∂μ, CaseIntegrableAtSample T s n φ x) →
    ∀ (D : WeightedResponses.MarkedSample ℓ (s + 1) n → ℝ) (K : ℝ), Integrable D μ →
    (∀ᵐ x ∂μ, |D x| ≤ K) → (∀ᵐ x ∂μ, |D x - caseLift T s n F x| ≤ caseLift T s n φ x) →
    ∀ᵐ x ∂μ, |μ[D | WeightedResponses.stageSigma T (s + 1) n] x - caseMeanAtSample T s n F x| ≤
      caseMeanAtSample T s n φ x
def conditionalMeanReadsCasesStatement : Prop :=
  WeightedResponses.HoldsAtAdmissibleParameters fun Tb y => ∀ (T : WeightedResponses.StageTower (Tb.stepParameters y)) (β : ℝ) (s n : ℕ) [NeZero n],
    ResponseInTheExpansion.IsTowerAtParameters Tb y T β s → ColdStepAtMirrorFrames.IsCutoff ((Tb.stepParameters y).threshold / 64) T.base.barrierFn → T.MarksMeasurable →
    (T.stage s).toStepSetup.IsWellPosed → TorusLumps.IsBlockTorusSide (Tb.stepParameters y) (n * (Tb.stepParameters y).side) → (Tb.stepParameters y).side ∣ n →
    ReadsCasesAt T β s n

open RenormalizationStepParameters TorusLumps ClusterExpansionOfAStep WeightedResponses
section
open StepSettings TorusFields StepGas ColdStepAtMirrorFrames
structure ScoredStageTower.ControlledFlow {Tb : ParameterAssignment} {y : ℝ} {T : StageTower (Tb.stepParameters y)}
    (S : ScoredStageTower T) (β : ℝ) (tp : ℕ) : Prop where
  stageOnFlow : ∀ u ≤ tp, ResponseInTheExpansion.StageOnFlow Tb S.params y β u ⟨T.stage u, S.setup u⟩
  startsAtWilson : ResponseInTheExpansion.StageTower.StartsAtWilson T β
  isCutoff_bottom : IsCutoff ((Tb.stepParameters y).threshold / 64) T.base.barrierFn
  marksMeasurable : T.MarksMeasurable
  params_eq : ∀ u, (S.setup u).responseParams = S.params
  score_zero : ∀ w, (S.setup 0).score w = 0
  cold_zero : ∀ (n : ℕ) [NeZero n] (z : TorusSite n) (W : TorusField n) (f : FinePlaquetteFunction),
    (S.setup 0).cold n z W (fineWeight f _) = siteResponse z W (fineWeight f n)
  hull_zero : ∀ (n : ℕ) [NeZero n] (z : TorusSite n) (W : TorusField n) (Y : Finset (TorusSite n))
    (ω : Y → (T.stage 0).labels.Ω) (f : FinePlaquetteFunction),
    (S.setup 0).hull n z W Y ω (fineWeight f _) = siteResponse z W (fineWeight f n)
  score_succ : ∀ u < tp, (S.setup (u + 1)).score = coarseLabelScore S.params.s₁ (S.setup u).score
  cold_succ : ∀ u < tp, (S.setup (u + 1)).cold = (S.setup u).coldStep
  hull_succ : ∀ u < tp, (S.setup (u + 1)).hull = (S.setup u).hullStep
variable {Tb : ParameterAssignment} {y β : ℝ} {T : StageTower (Tb.stepParameters y)} {S : ScoredStageTower T} {k t : ℕ}
theorem ScoredStageTower.ControlledFlow.restrictStages (h : S.ControlledFlow β k) (ht : t ≤ k) : S.ControlledFlow β t :=
  { h with
    stageOnFlow := fun u hu => h.stageOnFlow u (hu.trans ht)
    score_succ := fun u hu => h.score_succ u (hu.trans_le ht)
    cold_succ := fun u hu => h.cold_succ u (hu.trans_le ht)
    hull_succ := fun u hu => h.hull_succ u (hu.trans_le ht) }
theorem ScoredStageTower.ControlledFlow.isFlowStep (h : S.ControlledFlow β k) (t : ℕ) (ht : t ≤ k) :
    IsFlowStep Tb y β t (T.stage t).toStepSetup := by
  have st := h.stageOnFlow t ht
  exact ⟨st.onFamily.onFamily, st.depth_eq, st.coupling_eq, st.nextCoupling_eq, st.functional_eq⟩
theorem ScoredStageTower.ControlledFlow.isAdmissible (h : S.ControlledFlow β k) (t : ℕ) (ht : t ≤ k) :
    (S.setup t).HasControl := (h.stageOnFlow t ht).onFamily.admissible
theorem ScoredStageTower.ControlledFlow.towerAtCutoff (h : S.ControlledFlow β k) (ht : t ≤ k) :
    ResponseInTheExpansion.IsTowerAtParameters Tb y T β t where
  startsAtWilson := h.startsAtWilson
  coupling_eq j hj := by
    by_cases hjt : j ≤ t
    · exact (h.isFlowStep j (hjt.trans ht)).coupling_eq
    · obtain rfl : j = t + 1 := by omega
      exact (h.isFlowStep t ht).nextCoupling_eq
  onFamily j hj := (h.isFlowStep j (hj.trans ht)).onFamily
end

def scoredTowerExistsStatement : Prop :=
  ∀ a : ℝ, 1 ≤ a → ∃ (L₀ : ℕ) (rt₀ : ChainParameters → ℝ) (C₀ : ℝ), (∀ c, 0 < rt₀ c) ∧ ∀ L : ℕ, Odd L → L₀ ≤ L →
    ∀ Tb : ParameterAssignment, Tb.coupling = a → Tb.side = L → Tb.Admissible → Tb.ColdStepHolds →
      Tb.HoldsFrom SelectedColdRegimeAt → Tb.rt ≤ rt₀ Tb.toChainParameters → C₀ ≤ Tb.derivBound →
      ∃ Kr : ResponseParameters, ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
      ExpansionHolds (Tb.stepParameters y) → ∀ (β : ℝ) (tp : ℕ), CouplingsAboveFloor (Tb.stepParameters y) β tp →
        ∃ (T : StageTower (Tb.stepParameters y)) (S : ScoredStageTower T), S.params = Kr ∧ S.ControlledFlow β tp ∧ IsImageTower Tb y T β tp
end YangMills.Construction.FreeEnergies
namespace YangMills.Construction.ResponseInTheExpansion
open WeightedResponses TorusFields
open Classical TorusLumps in
theorem image_weightSupportSites {L : ℕ} [NeZero L] {t n : ℕ} [NeZero n] (f : PlaquetteWeight (fineSide L (t + 1) n)) :
    (weightSupportSites L t (n * L) f).image (parentBlock L) = weightSupportSites L (t + 1) n f := by
  ext Y
  simp only [weightSupportSites, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, WeightedResponses.isPlaquetteAt_succ]
  constructor
  · rintro ⟨y, ⟨p, hp, hf⟩, rfl⟩; exact ⟨p, ⟨y, rfl, hp⟩, hf⟩
  · rintro ⟨p, ⟨y, rfl, hp⟩, hf⟩; exact ⟨y, ⟨p, hp, hf⟩, rfl⟩
end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction.FreeEnergies
open MeasureTheory
noncomputable section
open StepSettings StepGas TorusFields TorusLumps RenormalizationStepParameters WeightedResponses ResponseInTheExpansion
variable {R : StepSetup} {n : ℕ} [NeZero n]
def parentBlocks (S : Finset (TorusSite (n * R.params.side))) : Finset (TorusSite n) :=
  open Classical in S.image (parentBlock R.params.side)
def coarseSiteScore (A : ResponseSetup R) (q : CoarseState R n) (Y : TorusSite n) : ℝ :=
  siteScore (coarseLabelScore A.responseParams.s₁ A.score) q.1 q.2 Y
def meanSiteScoresStepBound : Prop :=
  AtEveryControlledStep fun T R A => ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround →
    ∀ (ι : Type) (I : Finset ι) (B : ι → Finset (TorusSite (n * R.params.side))), (∀ i ∈ I, (B i).Nonempty) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) →
      CaseIntegrable R G.cut G.coarse G.state (fun _ Yt ωt _ _ => ∏ i ∈ I, meanSiteScore A.score (B i) Yt ωt) ∧
      caseMean R G.cut G.coarse G.state (fun _ Yt ωt _ _ => ∏ i ∈ I, meanSiteScore A.score (B i) Yt ωt) ≤
        Real.exp (I.card * Real.exp (-(7 * T.gasRate * R.coupling))) *
          ∏ i ∈ I, meanSiteScore (coarseLabelScore A.responseParams.s₁ A.score) (parentBlocks (B i)) G.state.1 G.state.2
open Classical in
def liveCaseFunction (F : CaseFunction R n) : CaseFunction R n :=
  fun W Yt ωt bad b => if IsLiveState R.params R.coupling R.labelWeight W Yt ωt then F W Yt ωt bad b else 0
def lowerSites (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) :
    Finset (TorusSite (n * R.params.side)) := weightSupportSites R.params.side R.depth (n * R.params.side) f
def upperSites (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) : Finset (TorusSite n) :=
  weightSupportSites R.params.side (R.depth + 1) n f
theorem parentBlocks_lowerSites (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) :
    parentBlocks (lowerSites f) = upperSites f := image_weightSupportSites f
theorem card_upperSites_le (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) :
    (upperSites f).card ≤ (lowerSites f).card := by
  rw [← parentBlocks_lowerSites]; exact Finset.card_image_le
def settingMean (s : ChartSetting R n) (bad : Finset (TorusBond (n * R.params.side))) (F : CaseFunction R n) : ℝ :=
  weightedMean (chartDensity s) fun η => F (s.field η) s.support s.labelling bad s.bases
def gasSupportMean (A : ResponseSetup R) (G : GasGround R n)
    (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) (σ : G.Config) : ℝ :=
  settingMean (configSetting G σ) (G.badBondsOf σ) (liveCaseFunction (centeredSupportResponse A G.coarse f))
def gasMeanSiteScore (A : ResponseSetup R) (G : GasGround R n) (B : Finset (TorusSite (n * R.params.side)))
    (σ : G.Config) : ℝ := meanSiteScore A.score B (configSetting G σ).support (configSetting G σ).labelling
def lowerSizeConst (A : ResponseSetup R) (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) : ℝ :=
  A.responseParams.C₀ * ((lowerSites f).card : ℝ)
end

def gasMeanScoreProductBound : Prop :=
  WeightedResponses.AtEveryControlledStep fun T R A => ∀ (n : ℕ) [NeZero n] (G : StepGas.GasGround R n), G.IsCanonicalGround →
    ∀ (ι : Type) (I : Finset ι) (B : ι → Finset (TorusFields.TorusSite (n * R.params.side))), (∀ i ∈ I, (B i).Nonempty) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) → WeightedResponses.CaseIntegrable R G.cut G.coarse G.state
        (fun _ Yt ωt _ _ => ∏ i ∈ I, ResponseInTheExpansion.meanSiteScore A.score (B i) Yt ωt) ∧
      Integrable (fun σ => ∏ i ∈ I, gasMeanSiteScore A G (B i) σ) (G.gibbsLaw ∅) ∧
      G.expectation ∅ (fun σ => ∏ i ∈ I, gasMeanSiteScore A G (B i) σ) ≤
        Real.exp (I.card * Real.exp (-(7 * T.gasRate * R.coupling))) *
          ∏ i ∈ I, ResponseInTheExpansion.meanSiteScore (WeightedResponses.coarseLabelScore A.responseParams.s₁ A.score)
            (parentBlocks (B i)) G.state.1 G.state.2

open StepSettings StepGas StepCosts TorusFields WeightedResponses
def settingMeanMeasurableStatement : Prop :=
  AtEveryControlledStep fun _ R _ => ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround →
    ∀ F : CaseFunction R n,
    (∀ (Yt : Finset (TorusSite (n * R.params.side))) (bad : Finset (TorusBond (n * R.params.side)))
      (b : BaseChoice R.params.side n),
      Measurable fun p : TorusField (n * R.params.side) × (Yt → R.labels.Ω) => F p.1 Yt p.2 bad b) →
    open Classical in Measurable fun σ : G.Config =>
      if G.pairConstraint.IsAdmissible σ then settingMean (configSetting G σ) (G.badBondsOf σ) F else 0

open TorusLumps RenormalizationStepParameters ResponseInTheExpansion
def supportResponseMeanAt (R : StepSetup) (A : ResponseSetup R) (n : ℕ) [NeZero n]
    (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) : Prop :=
    (∀ G : GasGround R n, G.IsCanonicalGround →
      CaseIntegrable R G.cut G.coarse G.state (centeredSupportResponse A G.coarse f) ∧
      caseMean R G.cut G.coarse G.state (centeredSupportResponse A G.coarse f) =
        ∑ Y ∈ weightSupportSites R.params.side (R.depth + 1) n f,
        (caseMean R G.cut G.coarse G.state (caseResponse A G.coarse Y f) -
          caseMean R ∅ (trivialField n) (emptyCoarseState R) (caseResponse A (trivialField n) Y f))) ∧
    (R.params.n₀ ≤ n → weightNorm R.params.side R.depth f ≤ 1 →
      ∀ (W : TorusField (n * R.params.side)) (V : TorusField n) (b : BaseChoice R.params.side n),
        |R.params.coupling / 2 * A.coeff * ∑ Y ∈ weightSupportSites R.params.side (R.depth + 1) n f,
            blockMean R.params.side (R.depth + 1) n Y f * blockBondScores (R := R) W V b Y -
            caseMean R ∅ (trivialField n) (emptyCoarseState R) (supportResponseSum A (trivialField n) f)| ≤
          2 * (A.responseParams.C₀ * ((weightSupportSites R.params.side R.depth (n * R.params.side) f).card : ℝ)))
def supportResponseMeanStatement : Prop :=
  AtEveryControlledStep fun _ R A => ∀ (n : ℕ) [NeZero n] f, supportResponseMeanAt R A n f
end YangMills.Construction.FreeEnergies
open MeasureTheory
namespace YangMills.Construction.FreeEnergies
section
open TorusFields TorusLumps StepSettings StepGas WeightedResponses ResponseInTheExpansion
section Core
variable {Tb₀ : RenormalizationStepParameters.ParameterAssignment} {y₀ : ℝ}
local notation "ℓ" => (Tb₀.stepParameters y₀)
variable {T : StageTower (Tb₀.stepParameters y₀)}
structure StageFacts (S : ScoredStageTower T) (β : ℝ) (tp : ℕ) : Prop where
  fit : (ℓ).Admissible
  flow : S.ControlledFlow β tp
  variable_mean : ∀ u < tp, ∀ (n : ℕ) [NeZero n] f, supportResponseMeanAt (T.stage u).toStepSetup (S.setup u) n f
  read : ∀ u < tp, ∀ (n : ℕ) [NeZero n], IsBlockTorusSide ℓ n → ReadsCasesAt T β u n
  grounds : ∀ u < tp, ∀ (n : ℕ) [NeZero n], IsBlockTorusSide ℓ n → ∀ᵐ x ∂(markedSampleLaw T β (u + 1) n),
    (hotCaseGround (T.stage u).toStepSetup x.2.2.1 (stageState T (u + 1) n x).2).IsCanonicalGround ∧
    IsLiveState ℓ (T.stage (u + 1)).coupling (T.stage (u + 1)).labelWeight x.2.2.1 (stageState T (u + 1) n x).2.1
      (stageState T (u + 1) n x).2.2
def FittedIsConditionalMean (S : ScoredStageTower T) (β : ℝ) (f : FinePlaquetteFunction) (s n : ℕ) [NeZero n] : Prop :=
  (∃ fm : StageState T s n → ℝ, Measurable fm ∧
    (∀ (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → (T.stage s).labels.Ω),
      IsLiveState ℓ (T.stage s).coupling (T.stage s).labelWeight W Y ω →
        fm (W, ⟨Y, ω⟩) = fittedResponse S f s n (W, ⟨Y, ω⟩)) ∧
    ∀ᵐ a ∂(markedSampleLaw T β s n), fm (stageState T s n a) = fittedResponse S f s n (stageState T s n a)) ∧
  (∀ᵐ a ∂(markedSampleLaw T β s n), fittedResponse S f s n (stageState T s n a) =
    ((markedSampleLaw T β s n)[completedCentered S f s n | stageSigma T s n]) a)
end Core

def fittedResponseIsConditionalMeanAt (Tb : RenormalizationStepParameters.ParameterAssignment)
    (Kr : WeightedResponses.ResponseParameters) (y : ℝ) : Prop := ∀ (β : ℝ) (T : WeightedResponses.StageTower
    (Tb.stepParameters y)) (S : ScoredStageTower T) (tp : ℕ), S.params = Kr → S.ControlledFlow β tp →
    CouplingsAboveFloor (Tb.stepParameters y) β tp → StageFacts S β tp ∧ ∀ (f : FinePlaquetteFunction) (s : ℕ),
    s ≤ tp → ∀ (n : ℕ) [NeZero n], IsBlockTorusSide (Tb.stepParameters y) n → FittedIsConditionalMean S β f s n
def fittedResponseIsConditionalMeanStatement : Prop := AtResponseParameters fittedResponseIsConditionalMeanAt
end
open RenormalizationStepParameters TorusLumps ClusterExpansionOfAStep WeightedResponses
def levelSumBoundStatement : Prop :=
  AtResponseParameters fun Tb _ y => ∀ (β : ℝ) (tp : ℕ), CouplingsAboveFloor (Tb.stepParameters y) β tp →
    ∑ u ∈ Finset.range tp, Real.exp (-(7 * Tb.gasRate * flowCoupling (Tb.stepParameters y) β u)) ≤ 1

open TorusFields StepGas StepSettings ResponseInTheExpansion
def flowStatesAreGroundsStatement : Prop :=
  AtResponseParameters fun Tb Kr y => ∀ (β : ℝ) (T : StageTower (Tb.stepParameters y))
    (S : ScoredStageTower T) (tp : ℕ),
    S.params = Kr → S.ControlledFlow β tp → CouplingsAboveFloor (Tb.stepParameters y) β tp →
    (∀ u < tp, (T.stage u).toStepSetup.IsWellPosed) ∧ ∀ (n : ℕ) [NeZero n], IsBlockTorusSide (Tb.stepParameters y) n →
      (∀ w ≤ tp, ∀ᵐ d ∂(markedSampleLaw T β w n),
        IsLiveState (Tb.stepParameters y) (T.stage w).coupling (T.stage w).labelWeight
          (stageState T w n d).1 (stageState T w n d).2.1 (stageState T w n d).2.2) ∧
      ∀ u < tp, ∀ᵐ d ∂(markedSampleLaw T β (u + 1) n),
        (hotCaseGround (T.stage u).toStepSetup d.2.2.1 (stageState T (u + 1) n d).2).IsCanonicalGround
end YangMills.Construction.FreeEnergies
