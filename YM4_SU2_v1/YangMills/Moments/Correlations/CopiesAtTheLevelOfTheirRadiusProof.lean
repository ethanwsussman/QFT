import YangMills.Moments.Correlations.CopiesHaveOneCentringProof
import YangMills.Flow.Towers.TheDrawsStandOnGroundsProof
import YangMills.Flow.FreeEnergy.SmallRadiusAssignments
import YangMills.Moments.Observables.LawOfTheDrawsBelowProof
import YangMills.Moments.Correlations.CopiesAtTheLevelOfTheirRadius
import YangMills.Moments.Correlations.SitesOfACopy
import YangMills.Moments.Correlations.LevelsOfARadiusProof
open scoped Classical

noncomputable section
open MeasureTheory Filter

namespace YangMills.Construction.ResponseInTheExpansion
open FreeEnergies StepSettings TorusLumps WeightedResponses ClusterExpansionOfAStep

variable {ℓ : StepParameters}

private def responseTowerSucc (z : StageWithResponse ℓ) (h : CoarseLabelFacts z.1.toStepSetup) (x' : ℝ)
    (f : LocalDensity) (φ : (n : ℕ) → TorusFields.TorusSite n → TorusFields.TorusField n →
      (Y : Finset (TorusFields.TorusSite n)) → (Y → CoarseLabel z.1.labels.Ω ℓ.side) → ℝ) : StageWithResponse ℓ :=
  ⟨z.1.next h x' f φ,
    { responseParams := z.2.responseParams
      coeff := nextCoeff _ z.2 h
      score := coarseLabelScore z.2.responseParams.s₁ z.2.score
      cold := z.2.coldStep
      hull := z.2.hullStep
      siteRemainder := nextSiteRemainder _ z.2 h
      totalRemainder := nextTotalRemainder _ z.2 h }⟩

def setupStageTower (T : StageTower ℓ) (initial : ResponseSetup T.base.toStepSetup) :
    (j : ℕ) → ResponseSetup (T.stage j).toStepSetup
  | 0 => initial
  | j + 1 => (responseTowerSucc ⟨T.stage j, setupStageTower T initial j⟩
      (T.labelFacts _ T.two_le_side) (T.couplings j) (T.densities j) (T.siteDensities (T.stage j).toStepSetup)).2

theorem setupStageTower_params (T : StageTower ℓ) (initial : ResponseSetup T.base.toStepSetup) :
    ∀ j, (setupStageTower T initial j).responseParams = initial.responseParams
  | 0 => rfl
  | j + 1 => setupStageTower_params T initial j

theorem StageTower.marksMeasurable_of_ranges {Tb : RenormalizationStepParameters.ParameterAssignment} {y : ℝ}
    (T : StageTower (Tb.stepParameters y)) (hTb : Tb.Admissible) (hy : Tb.floorMin ≤ y)
    (hco : MarkLawMeasurable) (hρ : T.base.anchorRadius = Tb.ρA) (hp : T.base.barrierFn = Tb.cutoff)
    (hR : ∀ j, 2 ^ 40 ≤ (T.stage j).toStepSetup.range ∧
      (T.stage j).toStepSetup.range ≤ (T.stage j).toStepSetup.nextRange + 1) : T.MarksMeasurable := by
  intro j n _ bad; by_cases hsz : (Tb.stepParameters y).side ∣ n ∧ 64 ≤ n
  · have hρ' := (T.stage_anchorRadius_eq_base j).trans hρ; obtain ⟨hlarge, hneighbor⟩ := hR j
    have hcut : ColdStepAtMirrorFrames.IsCutoff (T.stage j).toStepSetup.ballRadius (T.stage j).toStepSetup.barrierFn := by
      change ColdStepAtMirrorFrames.IsCutoff (Tb.threshold / 64) (T.stage j).barrierFn
      simpa only [(T.stage_barrierFn_eq_base j).trans hp] using! hTb.cut
    exact hco Tb hTb y (T.stage j).toStepSetup rfl (hTb.fits y hy) hρ' hcut
      (by unfold StepSetup.frameReach; omega) (by unfold StepSetup.frameReach; omega) n hsz.1 hsz.2 bad
  · simp only [markLaw, if_neg hsz]; exact measurable_const

theorem canonical_flow_has_scored_tower {Tb : RenormalizationStepParameters.ParameterAssignment}
    {y β : ℝ} {k : ℕ} {K : ResponseParameters} {z₀ : StageWithResponse (Tb.stepParameters y)}
    (hf : CoarseLabelsStandard) (h₂ : 2 ≤ (Tb.stepParameters y).side)
    (hTb : Tb.Admissible) (hy : Tb.floorMin ≤ y) (hMarks : MarkLawMeasurable) (hInitial : IsInitialStage Tb y β z₀)
    (hSingleton : ∃ point : z₀.1.labels.Ω, (∀ ω, ω = point) ∧ z₀.1.labels.μ {point} = 1 ∧
      ∀ (n : ℕ) [NeZero n] (W : TorusFields.TorusField n) (Y : Finset (TorusFields.TorusSite n))
        (ω : Y → z₀.1.labels.Ω),
        z₀.1.labelWeight n W Y ω = open Classical in
          if Y = thickening (2 * clusterRange β) (torusHotSites (Tb.stepParameters y) W) then wilsonWeight β n W else 0)
    (hFlow : StagesOnFlowUpTo Tb K y β (fun c => hf c.toStepSetup h₂) z₀ k)
    (hLarge : ∀ j ≤ k, 2 ^ 40 + 1 ≤ clusterRange (couplingsAlongFlow (Tb.stepParameters y) β j)) :
    ∃ T : StageTower (Tb.stepParameters y), ∃ S : ScoredStageTower T,
      S.params = K ∧ S.ControlledFlow β k ∧ IsImageTower Tb y T β k ∧
      ∀ j ≤ k, (⟨T.stage j, S.setup j⟩ : StageWithResponse (Tb.stepParameters y)) =
        flowStages Tb y β (fun c => hf c.toStepSetup h₂) z₀ j := by
  obtain ⟨point, hPoint, hMass, hLabel⟩ := hSingleton
  let x (j : ℕ) := couplingsAlongFlow (Tb.stepParameters y) β (min j (k + 1))
  let T : StageTower (Tb.stepParameters y) :=
    { base := z₀.1
      basePoint := point
      couplings := fun j => x (j + 2)
      densities := fun j =>
        (flowStages Tb y β (fun c => hf c.toStepSetup h₂) z₀ j).1.toStepSetup.renormalizedDensity Tb.lam
      siteDensities := fun R => R.stateDensity Tb.lam
      labelFacts := hf
      two_le_side := h₂ }
  let S : ScoredStageTower T := ⟨z₀.2.responseParams, setupStageTower T z₀.2⟩
  have hx (j) (hj : j ≤ k + 1) : x j = couplingsAlongFlow (Tb.stepParameters y) β j :=
    congrArg (couplingsAlongFlow (Tb.stepParameters y) β) (min_eq_left hj)
  have stages (j : ℕ) (hj : j ≤ k) : (⟨T.stage j, S.setup j⟩ : StageWithResponse (Tb.stepParameters y)) =
      flowStages Tb y β (fun c => hf c.toStepSetup h₂) z₀ j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      let step (z : StageWithResponse (Tb.stepParameters y)) (c : ℝ) :=
        responseTowerSucc z (hf z.1.toStepSetup h₂) c (T.densities j) (z.1.toStepSetup.stateDensity Tb.lam)
      exact (congrArg (fun z => step z (x (j + 2))) (ih (by omega))).trans
        (congrArg (step (flowStages Tb y β (fun c => hf c.toStepSetup h₂) z₀ j)) (hx (j + 2) (by omega)))
  have hStage (j) (hj : j ≤ k) : StageOnFlow Tb K y β j ⟨T.stage j, S.setup j⟩ := by
    simpa only [stages j hj] using hFlow j hj
  have hCut : ColdStepAtMirrorFrames.IsCutoff ((Tb.stepParameters y).threshold / 64) z₀.1.barrierFn := by
    simpa only [hInitial.barrierFn_eq] using! hTb.cut
  have hStep (j) (hj : j ≤ k) : 2 ^ 40 + 1 ≤ clusterRange (T.stage j).coupling ∧
      clusterRange (T.stage j).coupling ≤ clusterRange (T.stage j).nextCoupling + 1 := by
    have h := hStage j hj
    exact ⟨(congrArg (fun r => 2 ^ 40 + 1 ≤ clusterRange r) h.coupling_eq).mpr (hLarge j hj),
      h.onFamily.onFamily.isStep.2.2⟩
  -- After the cutoff, freeze the next coupling so all mark laws are measurable.
  have hFixed (j) (hj : k ≤ j) : (T.stage j).nextCoupling = x (k + 1) := by
    cases j with
    | zero => exact hInitial.nextCoupling_eq.trans ((hx 1 (by omega)).symm.trans (congrArg x (by omega)))
    | succ j =>
      change x (j + 2) = x (k + 1); simp only [x, min_self, min_eq_right (show k + 1 ≤ j + 2 by omega)]
  have hRanges (j) : 2 ^ 40 ≤ (T.stage j).toStepSetup.range ∧
      (T.stage j).toStepSetup.range ≤ (T.stage j).toStepSetup.nextRange + 1 := by
    change 2 ^ 40 ≤ clusterRange (T.stage j).coupling ∧
      clusterRange (T.stage j).coupling ≤ clusterRange (T.stage j).nextCoupling + 1
    by_cases hj : j ≤ k
    · exact ⟨(Nat.le_succ _).trans (hStep j hj).1, (hStep j hj).2⟩
    obtain _ | j := j
    · exact (hj (Nat.zero_le _)).elim
    have he : (T.stage (j + 1)).coupling = (T.stage j).nextCoupling := rfl
    rw [he, hFixed j (by omega), hFixed (j + 1) (by omega), ← hFixed k le_rfl]
    have := hStep k le_rfl; omega
  have hStart : ResponseInTheExpansion.StageTower.StartsAtWilson T β := by
    refine ⟨hInitial.depth_eq, hInitial.functional_eq, hPoint, hMass, ?_⟩
    change ∀ (n : ℕ) [NeZero n] (W : TorusFields.TorusField n) (Y : Finset (TorusFields.TorusSite n))
      (ω : Y → z₀.1.labels.Ω), z₀.1.labelWeight n W Y ω = open Classical in
        if Y = thickening (2 * clusterRange z₀.1.coupling) (torusHotSites (Tb.stepParameters y) W) then
          wilsonWeight β n W else 0
    simpa only [hInitial.coupling_eq] using hLabel
  have hMarksT := StageTower.marksMeasurable_of_ranges T hTb hy hMarks
    hInitial.anchorRadius_eq hInitial.barrierFn_eq hRanges
  have hS : S.ControlledFlow β k := by
    have hK : S.params = K := (hFlow 0 (Nat.zero_le _)).params_eq
    refine { stageOnFlow := by rw [hK]; exact hStage
             startsAtWilson := hStart
             isCutoff_bottom := hCut
             marksMeasurable := hMarksT
             params_eq := setupStageTower_params T z₀.2
             score_zero := hInitial.score_eq
             cold_zero := ?_
             hull_zero := ?_
             score_succ := ?_
             cold_succ := fun _ _ => rfl
             hull_succ := fun _ _ => rfl }
    · intro n _ z W f; obtain ⟨K₀, f₀, Λ, Dq, Φ, φ, rfl⟩ := hInitial.isWilson
      rfl
    · intro n _ z W Y ω f; obtain ⟨K₀, f₀, Λ, Dq, Φ, φ, rfl⟩ := hInitial.isWilson
      rfl
    · intro j _; let A := setupStageTower T z₀.2 j
      have hA : A.responseParams = z₀.2.responseParams := setupStageTower_params _ _ _
      exact congrArg (fun C : ResponseParameters => coarseLabelScore C.s₁ A.score) hA
  refine ⟨T, S, (hFlow 0 (Nat.zero_le _)).params_eq, hS,
    ⟨hS.towerAtCutoff le_rfl, fun _ _ => rfl, fun j hj => ?_⟩, stages⟩
  have h := hStage j hj; exact ⟨h.isSymmetricWeight, h.nextCoupling_eq_shifted, h.onFamily.abs_sub_le⟩

end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction.SmallTorusCopies
open FreeEnergies WeightedResponses

private theorem doubledBarycentre_eq_floor (m : ℕ) (p : TorusFields.TorusPlaquette m) (i : Fin 4) :
    ((⌊2 * LevelTestFunctions.barycenterCoord p i⌋ : ℤ) : ZMod (2 * m)) = doubledBarycentre p i := by
  have e : 2 * LevelTestFunctions.barycenterCoord p i =
      ((2 * (p.1 i).val + (if i = p.2.1 then 1 else 0) + (if i = p.2.2 then 1 else 0) : ℕ) : ℝ) := by
    unfold LevelTestFunctions.barycenterCoord
    split_ifs <;> push_cast <;> ring
  rw [e, ← Int.cast_natCast, Int.floor_intCast, Int.cast_natCast]; rfl

def reflectedTowerWeight (m : ℕ) (a₀ : ℝ) (M : ℕ) (k : Fin 4 → ℕ)
    (h : TestFunctions.EuclideanFourSpace → ℝ) : FinePlaquetteFunction :=
  fun x => h (WithLp.toLp 2 fun i => a₀ / 2 * ((((-1 : ZMod (2 * m)) ^ k i * (((⌊2 * x i⌋ : ℤ) : ZMod (2 * m)) -
      2 * (M : ZMod (2 * m)) * (k i : ZMod (2 * m)))).valMinAbs : ℤ) : ℝ))



open TorusLumps ResponseInTheExpansion WeightedResponses ClusterExpansionOfAStep FreeEnergies


open TorusFields TorusLumps RenormalizationStepParameters StepSettings ClusterExpansionOfAStep WeightedResponses ResponseInTheExpansion TestFunctions FreeEnergies TransfersOffTheWalk
private theorem reflectedProductMean_origin {m M : ℕ} [NeZero m] [NeZero M] (e : m = 2 * M) (β a₀ : ℝ)
    (h : EuclideanFourSpace → ℝ) (c : ℝ) : reflectedProductMean β a₀ M 2 0 h c = ∫ W, ∏ k : Fin 4 → Fin 2,
    (curvatureObservable (reflectedWeight (m := m) a₀ M (fun μ => (k μ : ℕ)) h) W - c) ∂(wilsonLaw β m) := by
  subst m
  have htr (f : PlaquetteWeight (2 * M)) : translateWeight 0 f = f := funext fun p => by simp [translateWeight]
  simp only [reflectedProductMean, reflectedWeightAbout, neg_zero, htr]

private theorem reflectedCurvature_smul {m : ℕ} [NeZero m] (a₀ : ℝ) (M : ℕ)
    (k : Fin 4 → ℕ) (h : EuclideanFourSpace → ℝ) (c : ℝ) (W : TorusField m) : curvatureObservable
    (reflectedWeight a₀ M k fun x => c * h x) W = c * curvatureObservable (reflectedWeight a₀ M k h) W := by
  simp only [curvatureObservable, reflectedWeight, Finset.mul_sum, mul_assoc]

private theorem card_corners : (Finset.univ : Finset (Fin 4 → Fin 2)).card = 16 := by simp
private theorem reflectedProductMean_smul (β a₀ : ℝ) (M : ℕ) [NeZero M] (h : EuclideanFourSpace → ℝ) (c e : ℝ) :
    reflectedProductMean β a₀ M 2 0 (fun x => c * h x) (c * e) = c ^ 16 * reflectedProductMean β a₀ M 2 0 h e := by
  rw [reflectedProductMean_origin (M := M) rfl, reflectedProductMean_origin (M := M) rfl, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  simp only [reflectedCurvature_smul, ← mul_sub]; rw [Finset.prod_mul_distrib, Finset.prod_const, card_corners]
private theorem wilsonCentre_smul (β a₀ : ℝ) (M : ℕ) [NeZero M] (h : EuclideanFourSpace → ℝ) (c : ℝ) :
    wilsonCentre β a₀ M (fun x => c * h x) = c * wilsonCentre β a₀ M h := by
  simp only [wilsonCentre, reflectedCurvature_smul, integral_const_mul]
private theorem localizedSource_smul {l ρ H : ℝ} {Λ : NNReal} {h : EuclideanFourSpace → ℝ} {c : ℝ} (hc : 0 < c)
    (hs : IsLocalizedSource l ρ H Λ h) : IsLocalizedSource l ρ (c * H) (Real.toNNReal c * Λ) fun x => c * h x := by
  refine ⟨?_, fun x => ?_, ?_, fun x hx => hs.away_from_faces x (right_ne_zero_of_mul hx)⟩
  · rw [Real.toNNReal_eq_nnnorm_of_nonneg hc.le]; exact (lipschitzWith_smul (β := ℝ) c).comp hs.lipschitz
  · rw [abs_mul, abs_of_pos hc]; exact mul_le_mul_of_nonneg_left (hs.abs_le x) hc.le
  · exact match hs.exists_ball with | ⟨p, hp⟩ => ⟨p, fun x hx => hp x (right_ne_zero_of_mul hx)⟩
private theorem sourceNorm_smul {ρ H : ℝ} {Λ : NNReal} {c : ℝ} (hc : 0 < c) :
    sourceNorm ρ (c * H) ((Real.toNNReal c * Λ : NNReal) : ℝ) = c * sourceNorm ρ H Λ := by
  unfold sourceNorm; push_cast
  rw [Real.coe_toNNReal _ hc.le, mul_max_of_nonneg _ _ hc.le]; congr 1; ring
/-- Bounds on all subproducts allow us to replace the individual tower shifts by the common Wilson mean. -/
private theorem center_product {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin 16 → Ω → ℝ) (b : Fin 16 → ℝ) {c B : ℝ}
    (hX : ∀ i, Continuous (X i)) (hc : ∀ i, (∫ ω, X i ω ∂μ) = c)
    (h : ∀ (p : ℕ), 1 ≤ p → p ≤ 16 → ∀ j : Fin p → Fin 16, Function.Injective j →
      |∫ ω, ∏ i, (X (j i) ω - b (j i)) ∂μ| ≤ B ^ p) :
    |∫ ω, ∏ i, (X i ω - c) ∂μ| ≤ (2 * B) ^ 16 := by
  let Y i ω := X i ω - b i
  have hY (i) : Continuous (Y i) := (hX i).sub continuous_const
  have hI (s : Finset (Fin 16)) : Integrable (fun ω => ∏ i ∈ s, Y i ω) μ :=
    (continuous_finsetProd s fun i _ => hY i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub (s : Finset (Fin 16)) : |∫ ω, ∏ i ∈ s, Y i ω ∂μ| ≤ B ^ s.card := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have ht : s.card ≤ 16 := by simpa using Finset.card_le_univ s
    let j : Fin s.card → Fin 16 := fun i => (s.equivFin.symm i).1
    have he (ω) : (∏ i ∈ s, Y i ω) = ∏ i, Y (j i) ω := by
      rw [← Finset.prod_coe_sort s (fun i => Y i ω)]
      exact (Equiv.prod_comp s.equivFin.symm fun i : s => Y i.1 ω).symm
    simp_rw [he]
    exact h _ (Finset.card_pos.mpr hs) ht j fun _ _ heq => s.equivFin.symm.injective (Subtype.ext heq)
  have hb (i) : |b i - c| ≤ B := by
    have hi := hsub {i}
    have hXi : Integrable (X i) μ := (hX i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [abs_sub_comm]
    simpa only [Finset.prod_singleton, Y, integral_sub hXi (integrable_const _), hc, integral_const,
      probReal_univ, one_smul, Finset.card_singleton, pow_one] using hi
  have hu : ∀ ω, (∏ i, (X i ω - c)) = ∑ s ∈ (Finset.univ : Finset (Fin 16)).powerset,
      (∏ i ∈ s, Y i ω) * ∏ i ∈ Finset.univ \ s, (b i - c) := fun ω => by
    rw [← Finset.prod_add (fun i => Y i ω) (fun i => b i - c)]
    exact Finset.prod_congr rfl fun i _ => by dsimp [Y]; ring
  simp_rw [hu]; rw [integral_finsetSum _ (fun s _ => (hI s).mul_const _)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he : (2 * B) ^ 16 = ∏ _i : Fin 16, (B + B) := by simp [two_mul]
  rw [he, Finset.prod_add (fun _ => B) (fun _ => B)]; refine Finset.sum_le_sum fun s _ => ?_
  rw [integral_mul_const, abs_mul, Finset.abs_prod, Finset.prod_const]
  exact mul_le_mul (hsub s) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hb i))
    (Finset.prod_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans (hsub s))

private structure RadiusLevelInputs (T : ParameterAssignment) (Kr : ResponseParameters) (y M : ℝ) :
    Prop where
  one_le_C₀ : 1 ≤ Kr.C₀
  haar : FieldHaar.HaarInvariantUnderSymmetries
  range : ∀ x : ℝ, y ≤ x → max (2 ^ 40 + 1) (T.side * T.n₀) ≤ clusterRange x
  T_admissible : T.Admissible
  floor_ge : T.floorMin ≤ y
  one_le_M : 1 ≤ M
  marks : MarkLawMeasurable
  labels : CoarseLabelsStandard
  density : StageDensity.stageStateDensityAt T y
  map_law : MarkedChainFacts
  scored : separatedMarkedMomentsStatement
  bounds : ∀ p : ℕ, 1 ≤ p → p ≤ 16 → ∃ Cp R : ℝ, 0 ≤ Cp ∧ 1 ≤ R ∧
    separatedProductsAt T Kr y p Cp ∧ scoreMeanBoundAt T Kr y p R ∧
    (|separationErrorConstant (T.stepParameters y) Kr.C₀ Cp p| + 1) * R ≤ M

private theorem RadiusLevelInputs.large_range {T : ParameterAssignment} {Kr : ResponseParameters}
    {y M : ℝ} (F : RadiusLevelInputs T Kr y M) (x : ℝ) (hx : y ≤ x) :
    2 ^ 40 + 1 ≤ clusterRange x := (le_max_left _ _).trans (F.range x hx)

section Radius
variable {T : ParameterAssignment} {Kr : ResponseParameters} {y Ξ β M : ℝ}
  {hL : ∀ c : ChainStage (T.stepParameters y), CoarseLabelFacts c.toStepSetup} {z₀ : StageWithResponse (T.stepParameters y)}
private theorem reflectedProductMean_le_of_half
    (F : RadiusLevelInputs T Kr y M) (hfirst : CanonicalWilsonInitialStage T y β z₀) {K κ s : ℕ} {ρ H : ℝ}
    {Λ : NNReal} {h : EuclideanFourSpace → ℝ}
    (hd : IsAdmissibleFlow (T.stepParameters y) Ξ β K) (hκ : 2 ≤ κ) (hρ : 0 < ρ) (hρl : ρ ≤ cellLength T.side K κ / 4)
    (hsrc : IsLocalizedSource (cellLength T.side K κ) ρ H Λ h) (hlev : radiusLevel (T.stepParameters y) β K ρ = some s)
    (hst : StagesOnFlowUpTo T Kr y β hL z₀ K) (hN : sourceNorm ρ H Λ ≤ 1 / 2) :
    |reflectedProductMean β (levelSpacing T.side K 0) (T.side ^ κ) 2 0 h
        (wilsonCentre β (levelSpacing T.side K 0) (T.side ^ κ) h)| ≤
      (2 * ((Kr.C₀ * (81 * (ρ / levelSpacing T.side K s) ^ 4) + 1) * M)) ^ 16 := by
  have hfit := F.T_admissible.fits y F.floor_ge
  have h₂ : 2 ≤ T.side := by have := hfit.L_ge; change _ ≤ T.side at this; omega
  have hL₁ : 1 ≤ T.side := by omega
  obtain ⟨hsK, hlv, -⟩ := radiusLevel_spec hlev
  have hstand : StagesOnFlowUpTo T Kr y β hL z₀ s := fun t ht => hst t (ht.trans hsK)
  obtain ⟨Tw, S, hS, hOn, hImage, -⟩ := canonical_flow_has_scored_tower F.labels h₂ F.T_admissible F.floor_ge F.marks
    hfirst.toIsInitialStage hfirst.singleton hstand (fun j hj => F.large_range _ (hd.coupling_ge j (hj.trans hsK)))
  have hRange (t) (ht : t ≤ s) : (1 : ℝ) ≤ rangeAtLevel (T.stepParameters y) β t := by
    unfold rangeAtLevel
    exact_mod_cast (by decide : 1 ≤ 2 ^ 40 + 1).trans (F.large_range _ (hd.coupling_ge t (ht.trans hsK)))
  have hC₀ : 0 ≤ Kr.C₀ := zero_le_one.trans F.one_le_C₀
  let c := wilsonCentre β (levelSpacing T.side K 0) (T.side ^ κ) h
  have hodd : Odd T.side := hfit.L_odd
  let n := twoCellSide T.side κ s
  obtain ⟨hsκ, hb⟩ := blockSide_of_fits
    (ℓ := T.stepParameters y) (β := β) (t := s) (hRange s le_rfl)
    (by
      have h := (le_max_right _ _).trans (F.range _ (hd.coupling_ge s hsK)); unfold rangeAtLevel
      exact_mod_cast h)
    (hlv s le_rfl) hρl
  let e : Fin 16 ≃ (Fin 4 → Fin 2) := (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin 4 → Fin 2) = 16)).symm
  let w (i : Fin 16) (m : ℕ) : PlaquetteWeight m := reflectedWeight (levelSpacing T.side K 0) (T.side ^ κ)
    (fun a => ((e i) a : ℕ)) h
  let f (i : Fin 16) : FinePlaquetteFunction := reflectedTowerWeight (2 * T.side ^ κ) (levelSpacing T.side K 0)
    (T.side ^ κ) (fun a => ((e i) a : ℕ)) h
  have hw (i) {t : ℕ} (ht : t ≤ s) : fineWeight (f i) (fineSide T.side t (twoCellSide T.side κ t)) = w i _ := by
    have he := fineSide_twoCellSide T.side κ t (ht.trans hsκ)
    generalize fineSide T.side t (twoCellSide T.side κ t) = m at he ⊢
    subst m; funext p
    simp only [f, w, fineWeight, reflectedTowerWeight, reflectedWeight, reflectedPoint, doubledBarycentre_eq_floor]
  have hSitesEq (i) {t : ℕ} (ht : t ≤ s) :
      functionSites T.side (f i) t (twoCellSide T.side κ t) = weightSupportSites T.side t (twoCellSide T.side κ t) (w i _) := by
    rw [functionSites, hw i ht]
  have hSpacing (t) : 0 < levelSpacing T.side K t := Tower.meshAt_pos_of_pos hL₁ K t
  have hWide (t) (ht : t ≤ s) : 2048 * levelSpacing T.side K t ≤ ρ := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num]
    have h := le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 2 ^ 11) (hRange t ht)
    exact (mul_le_mul_of_nonneg_right h (hSpacing t).le).trans (hlv t ht)
  have hCard (t) (ht : t ≤ s) (i) : ((functionSites T.side (f i) t (twoCellSide T.side κ t)).card : ℝ) ≤
      81 * (ρ / levelSpacing T.side K t) ^ 4 := by
    rw [hSitesEq i ht]
    apply reflectedWeightSupport_holds _ hodd K t _ (T.side ^ κ) ρ h hsrc.exists_ball _ (fun a => ((e i) a : ℕ))
    linarith [hWide t ht, hSpacing t]
  have hsize (i) : weightNorm T.side s (fineWeight (f i) (fineSide T.side s n)) ≤ 1 := by
    rw [hw i le_rfl]
    have hmin : levelSpacing T.side K s ≤ min 1 ρ :=
      le_min (zpow_le_one_of_nonpos₀ (by exact_mod_cast hL₁ : (1 : ℝ) ≤ T.side)
        (by omega : (s : ℤ) - K ≤ 0)) (by linarith [hWide s le_rfl, hSpacing s])
    linarith [reflectedWeightNormBound _ K κ s ρ H Λ h hsκ hρ hsrc hmin (e i)]
  -- Three times the radius gives a tuple gap strictly inside the reflected separation.
  let r := ρ / levelSpacing T.side K s
  let D := levelGap T.side s (3 * r)
  have hr : 2048 ≤ r := (le_div_iff₀ (hSpacing s)).2 (hWide s le_rfl)
  have hRatio (t : ℕ) (ht : t ≤ s) : r * (T.side : ℝ) ^ (s - t) = ρ / levelSpacing T.side K t := by
    have he : levelSpacing T.side K s = (T.side : ℝ) ^ (s - t) * levelSpacing T.side K t :=
      Tower.meshAt_eq_pow_mul_of_le hL₁ ht
    unfold r; rw [he]
    field_simp [(hSpacing t).ne', ne_of_gt (show 0 < (T.side : ℝ) by exact_mod_cast (by omega : 0 < T.side))]
  have hGap (t) (ht : t < s) : D t = 3 / 2 * (ρ / levelSpacing T.side K (t + 1)) - 5 := by
    rw [← hRatio (t + 1) ht]; unfold D levelGap
    rw [show s - 1 - t = s - (t + 1) by omega]; ring
  have side (t) (ht : t ≤ s) (m : ℕ) (he : fineSide T.side t m = fineSide T.side s n) : m = twoCellSide T.side κ t := by
    have he' := he.trans ((fineSide_twoCellSide T.side κ s hsκ).trans
      (fineSide_twoCellSide T.side κ t (ht.trans hsκ)).symm)
    rw [fineSide_eq, fineSide_eq] at he'
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < T.side) _) he'
  have hstop : StoppedWeights T.side s (κ - s) (3 * r) f := by
    refine ⟨hsize, @fun t ht m _ he i => ?_, @fun t ht m _ he => ?_⟩
    · have hm := side t ht.le m he
      subst m; refine (hCard t ht.le i).trans ?_
      rw [← hRatio t ht.le, mul_assoc (3 : ℝ), mul_pow (40 : ℝ), mul_pow (3 : ℝ), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · have hm := side (t + 1) ht m he
      subst m; intro i j hij a ha b hb'
      change a ∈ functionSites T.side (f i) (t + 1) (twoCellSide T.side κ (t + 1)) at ha
      change b ∈ functionSites T.side (f j) (t + 1) (twoCellSide T.side κ (t + 1)) at hb'
      rw [hSitesEq i (t := t + 1) ht] at ha
      rw [hSitesEq j (t := t + 1) ht] at hb'
      have hp := reflectedSupportsSeparated_holds _ hodd K κ (t + 1) ρ H Λ h (by omega) hsrc
        (e i) (e j) (fun hh => hij (e.injective hh)) a (subset_thickening_self _ 2 ha) b (subset_thickening_self _ 2 hb')
      change D t + 4 ≤ (supDist a b : ℝ)
      linarith only [hp, hGap t ht, (le_div_iff₀ (hSpacing (t + 1))).2 (hWide (t + 1) ht)]
  have hDepth : (Tw.stage s).depth = s := (hOn.isFlowStep s le_rfl).depth_eq
  have hState := stageStates_measurable _ hfit Tw s n
  have hLive := CellWindows.ae_live_of_stage_density Tw β s n hb (hOn.isFlowStep s le_rfl).onFamily.isStep.1.2 hState
    (WeightedResponses.ChainLaw.integral_wilsonWeight_pos β (fineSide T.side s n))
    (F.density Tw β s n (hOn.towerAtCutoff le_rfl) hOn.marksMeasurable hb)
  have hFit (i) (q : StageState Tw s n)
      (hq : IsLiveState (T.stepParameters y) (Tw.stage s).coupling (Tw.stage s).labelWeight q.1 q.2.1 q.2.2) :
      |fittedResponse S (f i) s n q| ≤ Kr.C₀ * ((functionSites T.side (f i) s n).card : ℝ) * scoreMeanOver S (f i) s n q := by
    have hK : (S.setup s).responseParams = Kr := (hOn.params_eq s).trans hS
    have hC : 1 ≤ (S.setup s).responseParams.C₀ := hK.symm ▸ F.one_le_C₀
    have hNorm := (congrArg (fun t => weightNorm T.side t (fineWeight (f i) (fineSide T.side t n)))
      hDepth).trans_le (hsize i)
    have hResp := SharedProofs.abs_supportResponseTotal_le (S.setup s) (hOn.isAdmissible s le_rfl) hC hb
      (fineWeight (f i) _) hNorm q.1 q.2.1 q.2.2 hq
    unfold fittedResponse scoreMeanOver
    erw [← weightSupportSites_fineWeight T.side (f i) hDepth n, ← hK]; exact hResp
  have hFin : (∫ W, ∏ i, (curvatureObservable (fineWeight (f i) _) W - c)
      ∂(wilsonLaw β (fineSide T.side s n))) = reflectedProductMean β (levelSpacing T.side K 0) (T.side ^ κ) 2 0 h c := by
    rw [reflectedProductMean_origin (fineSide_twoCellSide T.side κ s hsκ)]
    congr 1; refine funext fun W => Fintype.prod_equiv e _ _ (fun i => ?_)
    change curvatureObservable (fineWeight (f i) (fineSide T.side s n)) W - c = curvatureObservable (w i _) W - c
    rw [hw i le_rfl]
  letI := QuaternionWilson.wilsonLaw_isProbabilityMeasure (n := fineSide T.side s n) β
  rw [← hFin]
  refine center_product _ (fun i => curvatureObservable (fineWeight (f i) (fineSide T.side s n)))
    (fun i => centering S (f i) s n) (fun _ => StateLaws.continuous_curvatureObservable _) ?_ ?_
  · intro i; rw [hw i le_rfl]
    exact reflectedCopy_mean F.haar β _ _ h (e i) (fineSide_twoCellSide T.side κ s hsκ)
  intro p hp hp16 j hj; obtain ⟨Cp, R, hCp, hR₁, hProd, hmaj, hM⟩ := F.bounds p hp hp16
  have hR := zero_le_one.trans hR₁; let g := fun i => f (j i)
  let E := |separationErrorConstant (T.stepParameters y) Kr.C₀ Cp p|
  let a := Kr.C₀ * (81 * (ρ / levelSpacing T.side K s) ^ 4); have hE : 0 ≤ E := abs_nonneg _
  have ha : 0 ≤ a := by unfold a; positivity
  have hsep : SeparatedAlongTower (T.stepParameters y) (flowCoupling (T.stepParameters y) β) D s n
      (fun i => fineWeight (g i) _) := by
    have hfitAt : 2 ^ 11 * (clusterRange (flowCoupling (T.stepParameters y) β s) : ℝ) ≤ r :=
      (le_div_iff₀ (hSpacing s)).2 (hlv s le_rfl)
    exact separatedAlongTower_of_tuple hfit hOn (hRange s le_rfl) (by linarith only [hfitAt]) hstop j hj
  have hErr : separationError (T.stepParameters y) Cp Kr.C₀ D s n (fun i => fineWeight (g i) _) ≤ E := by
    refine (separationError_of_tuple_le hfit Kr.C₀ Cp hC₀ hCp (by linarith : 1 ≤ 3 * r) hstop j).trans ?_
    have hrt := hfit.rt_pos
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have hProd' := hProd Tw S β s n D g hS hOn (fun t ht => hd.coupling_ge t (ht.trans hsK)) hb (fun i => hsize (j i)) hsep
  let G (q : StageState Tw s n) := ∏ i, scoreMeanOver S (g i) s n q
  have hPrice := (hOn.isAdmissible s le_rfl).price
  have hG₀ (q) : 0 ≤ G q := Finset.prod_nonneg fun i _ =>
    zero_le_one.trans (SharedProofs.one_le_meanSiteScore hPrice.nonneg _ _ _)
  obtain ⟨hInt, hMean⟩ := hmaj Tw S β s (κ - s) n g hS hOn hImage rfl hb.2
  have hMeas : Measurable fun W : TorusField (fineSide T.side s n) =>
      ∏ i, (curvatureObservable (fineWeight (g i) _) W - centering S (g i) s n) :=
    Finset.measurable_fun_prod _ fun i _ => ((StateLaws.continuous_curvatureObservable (fineWeight (g i) _)).measurable.sub measurable_const)
  have hMain : |∫ W, ∏ i, (curvatureObservable (fineWeight (g i) _) W - centering S (g i) s n)
      ∂(wilsonLaw β (fineSide (T.stepParameters y).side s n))| ≤ (E + a ^ p) * R := by
    obtain ⟨hProb, hSub, hMap⟩ := F.map_law _ hfit hfit.depth_lt Tw hOn.isCutoff_bottom
      hOn.marksMeasurable β S.coeffs s n
    letI : IsProbabilityMeasure (markedSampleLaw Tw β s n) := hProb
    erw [← hMap, integral_map (MarkedSample.measurable_bottomField (T.stepParameters y) s n).aemeasurable hMeas.aestronglyMeasurable,
      F.scored _ hfit Tw hOn.isCutoff_bottom hOn.marksMeasurable p s n β S.coeffs
        (fun i => centering S (g i) s n) _ D (fun i => fineWeight (g i) _) hsep,
      ← integral_condExp hSub]
    refine abs_integral_le_integral_abs.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hMean (by positivity)))
    rw [← integral_const_mul]; refine integral_mono_ae integrable_condExp.abs (hInt.const_mul _) ?_
    filter_upwards [hProd', hLive] with u hdiff hu
    let v := stageState Tw s n u; rw [add_mul]
    refine (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ (∏ i, fittedResponse S (g i) s n v))).trans
      (add_le_add (hdiff.trans (mul_le_mul_of_nonneg_right hErr (hG₀ v))) ?_)
    rw [Finset.abs_prod, show a ^ p = ∏ _ : Fin p, a by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
      (hFit (j i) v hu).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hCard s le_rfl (j i)) hC₀) (zero_le_one.trans (SharedProofs.one_le_meanSiteScore hPrice.nonneg _ _ _)))
  refine hMain.trans ?_; have ha1 : 1 ≤ (a + 1) ^ p := one_le_pow₀ (by linarith)
  have he : E + a ^ p ≤ (a + 1) ^ p * (E + 1) := by
    rw [mul_add, mul_one]; exact add_le_add (le_mul_of_one_le_left hE ha1) (pow_le_pow_left₀ ha (by linarith) p)
  change (E + a ^ p) * R ≤ ((a + 1) * M) ^ p; rw [mul_pow (a + 1) M]
  refine (mul_le_mul_of_nonneg_right he hR).trans ?_; rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM.trans (le_self_pow₀ F.one_le_M (by omega))) (by positivity)

end Radius

theorem reflectedMeanAtRadiusLevel_holds (hH : FieldHaar.HaarInvariantUnderSymmetries)
    (hProd : separatedProductsStatement) (hDen : StageDensity.stageStateDensityStatement)
    (hTwo : MarkedChainFacts) (hScores : separatedMarkedMomentsStatement)
    (hMarks : MarkLawMeasurable) (hLabels : CoarseLabelsStandard) : reflectedMeanAtRadiusLevelStatement := by
  have hDensity : ∀ᶠ T in assignmentFilter, ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → StepReturn.ExpansionReturnsAt (T.stepParameters y) →
      (∀ β : ℝ, y ≤ β → HasExpansion (T.stepParameters y) 0 β (wilsonWeight β)) → StageDensity.stageStateDensityAt T y := by
    intro a ha; obtain ⟨L₀, r, hr, h⟩ := hDen a ha
    exact ⟨L₀, r, 0, hr, fun L ho hL T ha' ht hT _ _ hrt _ => h L ho hL T ha' ht hT hrt⟩
  intro hMean; change ∀ᶠ T in assignmentFilter, _ at hMean hProd ⊢
  filter_upwards [hMean, hProd, hDensity, assignmentFilter_admissible] with T gM gProd gDen hT
  intro Kr
  obtain ⟨yF, hyF⟩ := StepFloors.eventuallyAbove T hT ((max (2 ^ 40 + 1) (T.side * T.n₀) : ℕ) : ℝ) 1
    (Nat.cast_pos.mpr (lt_max_of_lt_left (by positivity))) one_pos
  apply eventually_atTop.1
  filter_upwards [eventually_atTop.2 (gM Kr), eventually_atTop.2 (gProd Kr),
    eventually_atTop.2 gDen, eventually_ge_atTop T.floorMin, eventually_ge_atTop yF]
    with y gM gProd gDen hy0 hyFy
  intro hExpansion hfK Ξ hΞ; have hfit := hT.fits y hy0
  choose Cp hCp hPr using gProd hExpansion
  choose! R hR1 hMa using gM hExpansion
  let C (p : ℕ) := (|separationErrorConstant (T.stepParameters y) Kr.C₀ (Cp p) p| + 1) * R p
  obtain ⟨M₀, hM₀⟩ := ((Set.finite_Icc (1 : ℕ) 16).image C).bddAbove
  let M := max 1 M₀; have hM : 1 ≤ M := le_max_left _ _
  have F : RadiusLevelInputs T Kr y M :=
    { one_le_C₀ := one_le_responseConstant hfit.a_ge hfK
      haar := hH
      range := fun x hx => Nat.cast_le.mp (hyF x (hyFy.trans hx)).range_ge
      T_admissible := hT
      floor_ge := hy0
      one_le_M := hM
      marks := hMarks
      labels := hLabels
      density := gDen hExpansion.returns_at hExpansion.wilson_expansion
      map_law := hTwo
      scored := hScores
      bounds := fun p hp h16 => ⟨Cp p, R p, hCp p, hR1 p hp, hPr p, hMa p hp,
        le_trans (show C p ≤ M₀ from hM₀ ⟨p, ⟨hp, h16⟩, rfl⟩) (le_max_right _ _)⟩ }
  have hC₀ : 0 ≤ Kr.C₀ := zero_le_one.trans F.one_le_C₀
  refine ⟨4 * M * (Kr.C₀ * 81 + 1), by positivity, ?_⟩
  intro β hL z₀ hz K κ s ρ H Λ h hd hκ hρ hρl hsrc hlev hst z; rw [reflectedMeanTranslation]
  set v := 1 + (ρ / levelSpacing T.side K s) ^ 4 with hv; set N := sourceNorm ρ H Λ with hNdef
  have hN0 : 0 ≤ N := (abs_nonneg _).trans ((hsrc.abs_le 0).trans (le_max_left _ _))
  have hv1 : 1 ≤ v := le_add_of_nonneg_right (by positivity)
  refine RightLimits.le_at_endpoint (p := N) (f := fun t : ℝ =>
    (4 * M * (Kr.C₀ * 81 + 1) * v * t) ^ 16)
    ?_ (by apply Continuous.continuousWithinAt; fun_prop)
  · intro t ht; have ht0 := hN0.trans_lt ht
    set c : ℝ := (2 * t)⁻¹ with hc; have hc0 : 0 < c := by positivity
    have hcN : c * t = 1 / 2 := hc.symm ▸ (by field_simp)
    have hsrc' := localizedSource_smul hc0 hsrc
    have hN' : sourceNorm ρ (c * H) ((Real.toNNReal c * Λ : NNReal) : ℝ) ≤ 1 / 2 := by
      rw [sourceNorm_smul hc0, ← hNdef, ← hcN]; exact mul_le_mul_of_nonneg_left ht.le hc0.le
    have hhalf := reflectedProductMean_le_of_half F hz hd hκ hρ hρl hsrc' hlev hst hN'
    rw [wilsonCentre_smul, reflectedProductMean_smul, abs_mul, abs_of_nonneg (pow_nonneg hc0.le 16)] at hhalf
    apply le_of_mul_le_mul_left _ (show 0 < c ^ 16 by positivity)
    rw [← mul_pow, show c * (4 * M * (Kr.C₀ * 81 + 1) * v * t) =
        2 * ((Kr.C₀ * 81 + 1) * v * M) by linear_combination 4 * M * (Kr.C₀ * 81 + 1) * v * hcN]
    refine hhalf.trans (pow_le_pow_left₀ (by positivity) ?_ 16)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hM)) zero_le_two
    rw [add_mul, one_mul, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)) hv1


end YangMills.Construction.SmallTorusCopies
