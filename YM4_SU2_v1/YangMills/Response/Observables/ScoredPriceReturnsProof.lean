import YangMills.Response.Observables.ImageOfAResponse
namespace YangMills.Construction.WeightedResponses
open MeasureTheory
open YangMills.Construction.TorusFields YangMills.Construction.StepSettings YangMills.Construction.StepCosts
variable {R : StepSetup} {n : ℕ} [NeZero n]
noncomputable def fieldBlockResponse (A : ResponseSetup R) (V : TorusField n) (Y : TorusSite n)
    (W : TorusField (n * R.params.side)) : ℝ :=
  ∑ b : BaseChoice R.params.side n, baseLaw (R := R) W b *
    (∏ c : (TorusLumps.stepBlockFrame R.params.side n).Cell × Fin 4, TorusLumps.bondKernel R.params R.coupling
        (readAtLevel (TorusLumps.stepBlockFrame R.params.side n) 0 W)
        (readAtLevel (TorusLumps.stepBlockFrame R.params.side n) 1 V) b c) *
    (∑ y ∈ TorusLumps.sitesInBlocks R.params.side {Y},
        responseMass R.params R.depth R.coupling R.labels R.labelWeight A.hull (n * R.params.side) y W +
      R.params.coupling / 2 * A.coeff * blockBondScores W V b Y * R.functional (n * R.params.side) W)
noncomputable def blockResponseIntegral (A : ResponseSetup R) (V : TorusField n) (Y : TorusSite n) : ℝ :=
  ∫ W : TorusField (n * R.params.side), fieldBlockResponse A V Y W ∂(fieldHaar (n * R.params.side))
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction.ResponseInTheExpansion
open TorusFields StepSettings WeightedResponses
def blockResponseIntegralIsometryInvariantStatement : Prop := ∀ (R : StepSetup) (A : ResponseSetup R),
    R.IsWellPosed → A.HasControl → ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n → ∀ (g : TorusIsometry) (y : TorusSite n)
    (V V' : TorusField n), g.Transports V V' → blockResponseIntegral A V' (g.mapSite y) = blockResponseIntegral A V y
end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction.WeightedResponses
open MeasureTheory
open TorusFields TorusLumps StepSettings StepGas ClusterExpansionOfAStep BlockAverages
def coldStepSizeBound {R : StepSetup} (A : ResponseSetup R) : Prop :=
  ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n → ∀ (Y : TorusSite n) (V : TorusField n), IsCold R.params.threshold V →
    ∀ f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n),
      |centeredResponse A.coldStep n Y V f| ≤ (A.responseParams.C₀ - 1) * weightNorm R.params.side (R.depth + 1) f
abbrev StepShapeBounds {R : StepSetup} (A : ResponseSetup R) (hL : CoarseLabelFacts R) : Prop :=
  ResponseShape R.params (R.depth + 1) R.nextCoupling (coarseLabelSpace R hL) (coarseWeightExpansion R)
    A.coldStep A.hullStep
abbrev StepDecayBounds {R : StepSetup} (A : ResponseSetup R) (hL : CoarseLabelFacts R) : Prop :=
  ResponseDecayBounds R.params (R.depth + 1) R.nextCoupling (coarseLabelSpace R hL) (coarseWeightExpansion R)
    (coarseLabelScore A.responseParams.s₁ A.score) A.coldStep A.hullStep
abbrev StepSizeBounds {R : StepSetup} (A : ResponseSetup R) (hL : CoarseLabelFacts R) : Prop :=
  ResponseSizeBounds R.params A.responseParams (R.depth + 1) R.nextCoupling (coarseLabelSpace R hL)
    (coarseWeightExpansion R) (coarseLabelScore A.responseParams.s₁ A.score) A.coldStep A.hullStep

def responseEqCaseIntegralStatement : Prop :=
  ∀ (R : StepSetup) (A : ResponseSetup R) (hL : CoarseLabelFacts R), R.IsWellPosed → A.HasControl →
    (∀ (n : ℕ) [NeZero n], IsBlockTorusSide R.params n → ∀ (y : TorusSite n) (V : TorusField n),
      responseMass R.params (R.depth + 1) R.nextCoupling (coarseLabelSpace R hL) (coarseWeightExpansion R) A.hullStep n y V =
        blockResponseIntegral A V y) ∧
    ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n → ∀ (y : TorusSite n) (V : TorusField n),
      caseIntegral R ∅ V (emptyCoarseState R) (caseResponse A V y (constOneWeight _)) = blockResponseIntegral A V y
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction.ResponseInTheExpansion
open MeasureTheory WeightedResponses RenormalizationStepParameters StepSettings TorusFields BlockAverages
noncomputable section
open ColdStepAtMirrorFrames Interpolation
variable {n : ℕ}
def coldFieldAboveFrames (R : StepSetup) [NeZero n] (V : TorusField n)
    (η : StepVariable (finiteCells (torusFrame R.params.side R.depth n))) : TorusField (n * R.params.side) :=
  restrictToTorus (n * R.params.side) (interpolatedField 1 R.params.coupling R.anchorRadius R.frameReach
    (readAtLevel (torusFrame R.params.side R.depth n) (torusFrame R.params.side R.depth n).top V) η)
def coldStepMean (R : StepSetup) [NeZero n] (V : TorusField n) (H : StepVariable
    (finiteCells (torusFrame R.params.side R.depth n)) → ℝ) : ℝ := cutoffMean R.ballRadius R.barrierFn
    (familyLawExponent 1 R.params.coupling R.anchorRadius R.coupling R.frameReach (localFamilyOfDensity R.density)
    (readAtLevel (torusFrame R.params.side R.depth n) (torusFrame R.params.side R.depth n).top V)) H
end

open ClusterExpansionOfAStep TorusLumps
def ScoredPriceCoversCoarseScore : Prop := AtEveryControlledStep fun T R A =>
    R.IsWellPosed → R.nextCoupling = R.shiftedCoupling T.lam → ∀ hL : CoarseLabelFacts R,
    PriceBoundsScore R.params R.nextCoupling (coarseLabelSpace R hL) (coarseFactorExpansion R)
    (R.stateDensity T.lam) (coarseLabelScore A.responseParams.s₁ A.score)

def hotRegimeStepStatement : Prop := AtEveryControlledStep fun T R A => R.IsWellPosed →
    R.nextCoupling = R.shiftedCoupling T.lam → ∀ hL : CoarseLabelFacts R,
    PriceBoundsScore R.params R.nextCoupling (coarseLabelSpace R hL) (coarseFactorExpansion R)
    (R.stateDensity T.lam) (coarseLabelScore A.responseParams.s₁ A.score) ∧
    StepShapeBounds A hL ∧ StepDecayBounds A hL ∧ (coldStepSizeBound A → StepSizeBounds A hL)

def scoredComponentPriceBound : Prop :=
  AtSmallStepRate fun T =>
    ∀ s₁ : ℝ, 0 ≤ s₁ → ∃ CE y₀ : ℝ, 0 ≤ CE ∧ ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSettings.StepSetup, R.OnParameters T y →
    R.IsWellPosed → R.nextCoupling = R.shiftedCoupling T.lam → |R.nextCoupling - R.coupling| ≤ 2 * R.params.B →
    ∀ s : R.labels.Ω → ℝ,
      WeightedResponses.PriceBoundsScore R.params R.coupling R.labels R.clusterFactor R.siteDensity s →
    ∀ (n : ℕ) [NeZero n], TorusLumps.IsBlockTorusSide R.params n →
      ∀ (V : TorusFields.TorusField n) (Y : Finset (TorusFields.TorusSite n))
        (ω : Y → TorusLumps.CoarseLabel R.labels.Ω R.params.side) (P : Finset (Finset (TorusFields.TorusSite n))),
      TorusLumps.IsHullState R.params R.nextRange V Y → P ⊆ TorusLumps.chainComponents R.nextRange Y →
      (∀ X ∈ TorusLumps.chainComponents R.nextRange Y \ P, StepSettings.coarseFactorExpansion R n V Y ω X ≠ 0) →
      ∀ M : ℝ, (∀ (ν : ↥(P.biUnion id) → TorusLumps.CoarseLabel R.labels.Ω R.params.side)
          (W : TorusFields.TorusField (n * R.params.side))
          (Yt : Finset (TorusFields.TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω)
          (bad : Finset (TorusFields.TorusBond (n * R.params.side)))
          (b : StepCosts.BaseChoice R.params.side n), TorusLumps.IsHullState R.params R.range W Yt →
          StepSettings.coarseStateOf R (StepSettings.hotCoreSites R V) W Yt ωt bad b =
            ⟨Y, TorusLumps.glueLabel Y (P.biUnion id) ω ν⟩ →
          ClusterExpansionOfAStep.componentExponent R T.cE CE V P W bad Yt ≤ M) →
      (open Classical in
        ∫⁻ ν, (if ∃ X ∈ P, StepSettings.coarseFactorExpansion R n V Y (TorusLumps.glueLabel Y (P.biUnion id) ω ν) X = 0
          then 0 else
          ENNReal.ofReal ((∏ X ∈ P, StepSettings.coarseFactorExpansion R n V Y (TorusLumps.glueLabel Y (P.biUnion id) ω ν) X) *
            Real.exp (∑ z ∈ Finset.univ.filter (fun z : TorusFields.TorusSite n =>
                ∃ u ∈ P.biUnion id, (TorusFields.supDist z u : ℝ) < (R.nextRange : ℝ) / 4),
              R.stateDensity T.lam n z V Y (TorusLumps.glueLabel Y (P.biUnion id) ω ν)) *
            Real.exp (∑ y : (P.biUnion id : Finset (TorusFields.TorusSite n)),
              WeightedResponses.coarseLabelScore s₁ s (ν y))))
          ∂(Measure.pi fun _ : (P.biUnion id : Finset (TorusFields.TorusSite n)) =>
              TorusLumps.coarseLabelMeasure R.labels.μ R.params.side)) ≤
        ENNReal.ofReal (Real.exp M)

open ClusterExpansionOfAStep BlockAverages TorusLumps TorusFields StepSettings RenormalizationStepParameters StepGas StepFloors
  WeightedResponses BlockPlaces LumpContours
namespace CoarseScore
theorem coarseLabelScore_nonneg {Ω : Type} {L : ℕ} {s₁ : ℝ} {s : Ω → ℝ} (h₁ : 0 ≤ s₁) (hs : ∀ w, 0 ≤ s w)
    (w : CoarseLabel Ω L) : 0 ≤ coarseLabelScore s₁ s w := by
  rcases w with u | r
  · exact h₁
  · refine add_nonneg h₁ (Finset.sum_nonneg fun o _ => ?_); rcases r.siteLabel o with u | a
    · exact le_rfl
    · exact hs a
theorem measurable_coarseLabelScore {Ω : Type} [MeasurableSpace Ω] {L : ℕ} (s₁ : ℝ) {s : Ω → ℝ}
    (hs : Measurable s) : Measurable (coarseLabelScore (L := L) s₁ s) := by
  have h : coarseLabelScore (L := L) s₁ s = Sum.elim (fun _ => s₁)
      (fun r => s₁ + ∑ o : BlockOffset L, Sum.elim (fun _ => 0) s (r.siteLabel o)) := funext fun w => by
    rcases w with u | r <;> rfl
  refine h.symm ▸ Measurable.sumElim measurable_const (measurable_const.add ?_)
  exact Finset.measurable_sum _ fun o _ => (Measurable.sumElim measurable_const hs).comp (StateMeasurability.measurable_siteLabel o)
theorem coarseLabelScore_gauge {R : StepSetup} {n : ℕ} [NeZero n] [NeZero R.params.side] {s₁ : ℝ}
    {s : R.labels.Ω → ℝ} (hs : ∀ (m : ℕ) [NeZero m] (Y : Finset (TorusSite m)) (g : TorusSite m → UnitQuaternion)
    (ω : Y → R.labels.Ω) (y : Y), s (R.labels.act Y g ω y) = s (ω y)) (Y : Finset (TorusSite n))
    (g : TorusSite n → UnitQuaternion) (ω : Y → CoarseLabel R.labels.Ω R.params.side) (y : Y) :
    coarseLabelScore s₁ s (coarseGaugeAct (R := R) Y g ω y) = coarseLabelScore s₁ s (ω y) := by
  classical
  unfold coarseGaugeAct
  rcases hw : ω y with u | r
  · rfl
  · show s₁ + _ = s₁ + _; congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    set q : CoarseState R n := ⟨Y, ω⟩ with hq
    have hrec : q.markAt y.1 = some r := by
      rw [CoarseState.markAt, dif_pos y.2]
      show (match ω ⟨y.1, y.2⟩ with
        | Sum.inr s => some s
        | Sum.inl _ => none) = _
      rw [(rfl : (⟨y.1, y.2⟩ : Y) = y), hw]
    have hat : q.labelAt (blockSite y.1 o) = r.siteLabel o := by
      rw [CoarseState.labelAt, parentBlock_blockSite, hrec, siteOffset_blockSite]
    unfold gaugeOnCoarseState
    if h : blockSite (L := R.params.side) y.1 o ∈ q.labelSet then ?pos else simp only [dif_neg h]
    · simp only [dif_pos h, Sum.elim_inr]; rw [hs]
      rcases hl : r.siteLabel o with u | a
      · exact absurd (hat.trans hl) (Finset.mem_filter.mp h).2
      · have h2 : q.labelAt (blockSite y.1 o) = Sum.inr a := hat.trans hl
        suffices h3 : q.labeling ⟨_, h⟩ = a from h3.symm ▸ (by rfl)
        unfold CoarseState.labeling; split
        · rename_i b hb
          exact Sum.inr.inj (hb.symm.trans h2)
        · rename_i b hb
          exact absurd (hb.symm.trans h2) (by simp)
theorem priceBoundsScore_coarse (hb : scoredComponentPriceBound) (hsum : ClassExponentLePrice)
    (htab : ParameterChoiceMeetsClassSum) :
    ∃ rt₀ : ChainParameters → ℝ, (∀ c, 0 < rt₀ c) ∧ ∀ T : ParameterAssignment, T.Admissible →
      T.rt ≤ rt₀ T.toChainParameters →
      ∀ s₁ : ℝ, 0 ≤ s₁ → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → R.IsWellPosed →
        R.nextCoupling = R.shiftedCoupling T.lam → |R.nextCoupling - R.coupling| ≤ 2 * R.params.B →
        ∀ s : R.labels.Ω → ℝ,
        PriceBoundsScore R.params R.coupling R.labels R.clusterFactor R.siteDensity s → ∀ hL : CoarseLabelFacts R,
        PriceBoundsScore R.params R.nextCoupling (coarseLabelSpace R hL) (coarseFactorExpansion R)
          (R.stateDensity T.lam) (coarseLabelScore s₁ s) := by
  obtain ⟨rt₀, hrt₀, hb'⟩ := hb; refine ⟨rt₀, hrt₀, fun T hT hrt s₁ hs₁ => ?_⟩
  obtain ⟨CE, y₀, hCE, hprice⟩ := hb' T hT hrt s₁ hs₁
  obtain ⟨y₂, hy₂⟩ := StepFloors.eventuallyAbove T hT (2 ^ 18 * CE + 2 ^ 17) 1 (by positivity) one_pos
  refine ⟨max y₀ (max y₂ T.floorMin), fun y hy R hOn hwell hx' hmove s hsc hL => ?_⟩
  obtain ⟨hy0, ⟨hy2, hyT⟩⟩ := (max_le_iff.mp hy).imp id max_le_iff.mp; have hℓ := hOn.params_eq
  have hyp : ClassSumHypotheses R.params T.cE CE := hℓ.symm ▸ htab T hT CE 1 y hCE hyT fun x hx => hy₂ x (hy2.trans hx)
  have adm : R.params.Admissible := hℓ.symm ▸ hT.fits y hyT
  have hy1 : R.params.y₁ ≤ R.coupling := hℓ.symm ▸ hOn.le_coupling
  have : NeZero R.params.side := ⟨by have := adm.L_ge; omega⟩
  refine
    { nonneg := coarseLabelScore_nonneg hs₁ hsc.nonneg
      borel := measurable_coarseLabelScore _ hsc.borel
      gauge := fun n _ Y g ω y => coarseLabelScore_gauge hsc.gauge Y g ω y
      price := fun n _ hn V Y ω P hull hP hoff => ?_ }
  refine hprice y hy0 R hOn hwell hx' hmove s hsc n hn V Y ω P hull hP hoff _ ?_
  intro ν W Yt ωt bad b _ hst
  have hY : Y = coarseHull R.params.side R.range R.nextRange bad Yt (hotCoreSites R V) := (congrArg Sigma.fst hst).symm
  exact hsum R.params T.cE CE adm hyp R.coupling R.nextCoupling hy1 hmove n hn.1 V W bad Yt P (hY ▸ hP)
end CoarseScore
open CoarseScore in
theorem scoredPriceCoversCoarseScore_proof (hb : scoredComponentPriceBound)
    (hsum : ClassExponentLePrice) (htab : ParameterChoiceMeetsClassSum) : ScoredPriceCoversCoarseScore := by
  obtain ⟨rt₀, hrt₀, hb'⟩ := priceBoundsScore_coarse hb hsum htab; refine ⟨rt₀, hrt₀, fun T hT hrt K => ?_⟩
  by_cases hs₁ : 0 ≤ K.s₁
  swap
  · refine ⟨T.floorMin, fun y hy R A hK hA => ?_⟩
    exact absurd (hK ▸ (hA.admissible.params_admissible.s₁_pos (hA.onFamily.params_admissible hT hy).a_ge).le) hs₁
  obtain ⟨y₀, hbound⟩ := hb' T hT hrt K.s₁ hs₁; refine ⟨y₀, fun y hy R A hK hA hforms hx' hL => ?_⟩
  subst hK; refine hbound y hy R hA.onFamily hforms hx' ?_ A.score hA.admissible.price hL
  have hB : R.params.B = T.B := by rw [hA.onFamily.params_eq]; rfl
  exact hB.symm ▸ hA.abs_sub_le
end YangMills.Construction.ResponseInTheExpansion
