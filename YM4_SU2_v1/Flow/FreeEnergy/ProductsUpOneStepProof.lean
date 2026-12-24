import YangMills.Flow.FreeEnergy.FiltersOnAssignments
import YangMills.Expansion.FreeEnergy.FittedResponsesAreMeansProof
import YangMills.Expansion.Observables.ManyLevelsOfSeveralSupportsProof
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace YangMills.Construction.FreeEnergies
open TorusFields TorusLumps StepSettings StepGas StepCosts WeightedResponses ResponseInTheExpansion RenormalizationStepParameters
section Core
open scoped Classical
variable {Tb₀ : RenormalizationStepParameters.ParameterAssignment} {y₀ : ℝ}
local notation "ℓ" => (Tb₀.stepParameters y₀)
variable {T : StageTower (Tb₀.stepParameters y₀)}
def stepIncrement (S : ScoredStageTower T) {k : ℕ} (f : Fin k → FinePlaquetteFunction) (t n : ℕ)
    [NeZero n] (i : Fin k) (W : TorusField (n * (ℓ).side)) (d : StepOutcome ℓ n) : ℝ := stepSourceTerm ℓ
    (T.stage t).coupling (S.coeffs t) t (fineWeight (f i) _) W d - caseMean (T.stage t).toStepSetup (n := n) ∅
    (trivialField n) (emptyCoarseState _) (supportResponseSum (S.setup t) (trivialField n) (fineWeight (f i) _))
private theorem completedCentered_succ (S : ScoredStageTower T) {k : ℕ} (f : Fin k → FinePlaquetteFunction) (t n : ℕ) [NeZero n]
    (i : Fin k) (x : MarkedSample ℓ (t + 1) n) : completedCentered S (f i) (t + 1) n x =
      completedCentered S (f i) t (n * (ℓ).side) x.1 + stepIncrement S f t n i (stageState T t (n * (ℓ).side) x.1).1 x.2 := by
  rw [_root_.YangMills.Construction.FreeEnergies.stageState_fst]
  rw [completedCentered, completedObservable, cumulativeSource, centering, ← add_assoc, add_sub_add_comm]; rfl
private theorem measurable_scoreMeanOver (S : ScoredStageTower T) (f : FinePlaquetteFunction) (s m : ℕ) [NeZero m]
    (hs : Measurable (S.setup s).score) : Measurable (scoreMeanOver S f s m) := by
  exact MeasurableFibres.measurable_prod_sigma fun Y =>
    (measurable_meanSiteScore hs (functionSites (ℓ).side f s m) Y).comp measurable_snd
private def incrementProduct (S : ScoredStageTower T) {k : ℕ} (f : Fin k → FinePlaquetteFunction) (I J : Finset (Fin k))
    (t n : ℕ) [NeZero n] (p : StageState T t (n * (ℓ).side) × StepOutcome ℓ n) : ℝ :=
  ∏ i ∈ I \ J, stepIncrement S f t n i p.1.1 p.2
private def productCaseFunction (S : ScoredStageTower T) {k : ℕ} (f : Fin k → FinePlaquetteFunction) (I : Finset (Fin k))
    (t n : ℕ) [NeZero n] (fm : Fin k → StageState T t (n * (ℓ).side) → ℝ) : TorusField n → CaseFunction (T.stage t).toStepSetup n :=
  fun V W Yt ωt bad b => ∏ i ∈ I, (fm i (W, ⟨Yt, ωt⟩) + stepIncrement S f t n i W (b, V, bad))
private def scoreCaseFunction (S : ScoredStageTower T) {k : ℕ} (f : Fin k → FinePlaquetteFunction) (J : Finset (Fin k))
    (t n : ℕ) [NeZero n] (c : ℝ) : TorusField n → CaseFunction (T.stage t).toStepSetup n :=
  fun _ _ Yt ωt _ _ => c * ∏ i ∈ J, meanSiteScore (S.setup t).score (functionSites (ℓ).side (f i) t (n * (ℓ).side)) Yt ωt
variable (hSt : ResponseInTheExpansion.StageStatesMeasurableStatement) (hB : completedObservablesBounded)
  (hT : ResponseInTheExpansion.MarkedChainFacts) (hPast : FreeEnergiesOfTheFlow.MarkovPropertyOfStageStates)
private theorem integrable_mul_step {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {μ : Measure A} {ν : Measure (A × B)} {τ : A → C}
    {g : A → ℝ} {H : C × B → ℝ} {K : ℝ} (hπ : MeasurePreserving Prod.fst ν μ)
    (hτ : Measurable τ) (hg : Integrable g μ) (hm : Measurable H) (hb : ∀ p, |H p| ≤ K) :
    Integrable (fun x : A × B => g x.1 * H (τ x.1, x.2)) ν := by
  have hp : Measurable fun x : A × B => (τ x.1, x.2) := (hτ.comp measurable_fst).prodMk measurable_snd
  exact (hπ.integrable_comp_of_integrable hg).mul_bdd (hm.comp hp).aestronglyMeasurable
    (.of_forall fun x => hb (τ x.1, x.2))
private theorem abs_product_le {ι : Type} (s : Finset ι) {v b : ι → ℝ} (h : ∀ i, |v i| ≤ b i) :
    |∏ i ∈ s, v i| ≤ ∏ i ∈ s, b i := by
  rw [Finset.abs_prod]; exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => h i

-- Expand the product once. On each summand the stage Markov property
-- replaces just the product of old observables by its conditional mean.
private theorem conditional_product_of_sums {A B C ι : Type} [DecidableEq ι]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure (A × B)) [IsProbabilityMeasure μ]
    (m : MeasurableSpace A × MeasurableSpace (A × B)) (τ : A → C)
    (hπ : MeasurePreserving Prod.fst ν μ) (hτ : Measurable τ) (hstep : ∀ (f : A → ℝ) (g : C × B → ℝ) (K : ℝ),
      Measurable f → Measurable g → (∀ a, |f a| ≤ K) → (∀ p, |g p| ≤ K) →
      ν[fun x => f x.1 * g (τ x.1, x.2) | m.2] =ᵐ[ν]
        ν[fun x => (μ[f | m.1]) x.1 * g (τ x.1, x.2) | m.2])
    (I : Finset ι) (Y : ι → A → ℝ) (R : ι → C × B → ℝ) (k l : ι → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hR : ∀ i, Measurable (R i)) (hk : ∀ i a, |Y i a| ≤ k i) (hl : ∀ i p, |R i p| ≤ l i) :
    let F (J : Finset ι) (a) := ∏ i ∈ J, Y i a
    let H (J : Finset ι) (p) := ∏ i ∈ I \ J, R i p
    let P (x : A × B) := ∏ i ∈ I, (Y i x.1 + R i (τ x.1, x.2))
    let D := ∑ J ∈ I.powerset, fun x : A × B => (μ[F J | m.1]) x.1 * H J (τ x.1, x.2)
    Integrable D ν ∧ (∃ K : ℝ, ∀ᵐ x ∂ν, |D x| ≤ K) ∧ ν[P | m.2] =ᵐ[ν] ν[D | m.2] := by
  intro F H P D; let K (J : Finset ι) := ∏ i ∈ J, k i
  let L (J : Finset ι) := ∏ i ∈ I \ J, l i; let s := I.powerset
  have hF (J) : Measurable (F J) := Finset.measurable_prod _ fun i _ => hY i
  have hH (J) : Measurable (H J) := Finset.measurable_prod _ fun i _ => hR i
  have hK (J a) : |F J a| ≤ K J := abs_product_le _ (fun i => hk i a)
  have hL (J p) : |H J p| ≤ L J := abs_product_le _ (fun i => hl i p)
  let U (i : Finset ι) (x : A × B) := F i x.1 * H i (τ x.1, x.2)
  let V (i : Finset ι) (x : A × B) := (μ[F i | m.1]) x.1 * H i (τ x.1, x.2)
  have hp : P = ∑ J ∈ s, U J := funext fun x => by
    rw [Finset.sum_apply]; exact Finset.prod_add (fun i => Y i x.1) (fun i => R i (τ x.1, x.2)) I
  have hU (i) : Integrable (U i) ν := integrable_mul_step hπ hτ
    (Integrable.of_bound (hF i).aestronglyMeasurable _ (.of_forall (hK i))) (hH i) (hL i)
  have hV (i) : Integrable (V i) ν := integrable_mul_step hπ hτ
    (g := μ[F i | m.1]) integrable_condExp (hH i) (hL i)
  have hEq (i) : ν[U i | m.2] =ᵐ[ν] ν[V i | m.2] :=
    hstep (F i) (H i) (max (K i) (L i)) (hF i) (hH i)
      (fun a => (hK i a).trans (le_max_left _ _)) (fun p => (hL i p).trans (le_max_right _ _))
  refine ⟨integrable_finsetSum' _ fun i _ => hV i, ⟨∑ i ∈ s, K i * L i, ?_⟩, ?_⟩
  · have hb (i) : ∀ᵐ a ∂μ, |(μ[F i | m.1]) a| ≤ K i :=
      ae_bdd_abs_condExp_of_ae_bdd_abs (μ := μ) (m := m.1) (.of_forall (hK i))
    filter_upwards [(Finset.eventually_all s).2 fun i _ => hπ.quasiMeasurePreserving.ae (hb i)] with x hx
    simp only [D, Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul]; exact mul_le_mul (hx i hi) (hL i _) (abs_nonneg _) ((abs_nonneg _).trans (hx i hi))
  · have h₁ := condExp_finsetSum (μ := ν) (s := s) (fun i _ => hU i) m.2
    have h₂ := condExp_finsetSum (μ := ν) (s := s) (fun i _ => hV i) m.2
    exact hp.symm ▸ h₁.trans ((eventuallyEq_sum fun i _ => hEq i).trans h₂.symm)
include hSt hB hT hPast in
theorem conditionalProduct_step {S : ScoredStageTower T} {β : ℝ} {t n : ℕ} [NeZero n] {k : ℕ}
    {tp : ℕ} {f : Fin k → FinePlaquetteFunction} {cap : Fin k → ℝ}
    (hF : StageFacts S β tp) (htStep : t < tp) (hbs : IsBlockTorusSide ℓ n)
    (hprev : ∀ i, FittedIsConditionalMean S β (f i) t (n * (ℓ).side)) (hcap : ∀ i, 0 ≤ cap i)
    (hterm : ∀ i (W : TorusField (n * (ℓ).side)) (d : StepOutcome ℓ n), |stepIncrement S f t n i W d| ≤ cap i)
    (I : Finset (Fin k)) (e m : ℝ) (Err : Finset (Fin k) → ℝ)
    (hsplit : ∀ G : GasGround (T.stage t).toStepSetup n, G.IsCanonicalGround →
      CaseIntegrable (T.stage t).toStepSetup G.cut G.coarse G.state (fun W Yt ωt bad b =>
        ∏ i ∈ I, centeredSupportResponse (S.setup t) G.coarse (fineWeight (f i) _) W Yt ωt bad b) ∧
      |caseMean (T.stage t).toStepSetup G.cut G.coarse G.state (fun W Yt ωt bad b =>
          ∏ i ∈ I, centeredSupportResponse (S.setup t) G.coarse (fineWeight (f i) _) W Yt ωt bad b) -
        ∏ i ∈ I, caseMean (T.stage t).toStepSetup G.cut G.coarse G.state
          (centeredSupportResponse (S.setup t) G.coarse (fineWeight (f i) _))| ≤
      e * ∏ i ∈ I, meanSiteScore (coarseLabelScore S.params.s₁ (S.setup t).score) (functionSites (ℓ).side (f i) (t + 1) n)
        G.state.1 G.state.2)
    (hmaj : (∀ J, Err J = 0) ∨ ∀ J ⊆ I, ∀ G : GasGround (T.stage t).toStepSetup n, G.IsCanonicalGround →
      CaseIntegrable (T.stage t).toStepSetup G.cut G.coarse G.state (fun _ Yt ωt _ _ =>
        ∏ i ∈ J, meanSiteScore (S.setup t).score (functionSites (ℓ).side (f i) t (n * (ℓ).side)) Yt ωt) ∧
      caseMean (T.stage t).toStepSetup G.cut G.coarse G.state (fun _ Yt ωt _ _ =>
        ∏ i ∈ J, meanSiteScore (S.setup t).score (functionSites (ℓ).side (f i) t (n * (ℓ).side)) Yt ωt) ≤
      m * ∏ i ∈ I, meanSiteScore (coarseLabelScore S.params.s₁ (S.setup t).score) (functionSites (ℓ).side (f i) (t + 1) n)
        G.state.1 G.state.2)
    (herr : ∀ J ⊆ I, 0 ≤ Err J ∧ ∀ᵐ a ∂(markedSampleLaw T β t (n * (ℓ).side)),
      |conditionalProduct S β f J t (n * (ℓ).side) a - ∏ i ∈ J, fittedResponse S (f i) t (n * (ℓ).side) (stageState T t _ a)| ≤
        Err J * ∏ i ∈ J, scoreMeanOver S (f i) t (n * (ℓ).side) (stageState T t _ a)) :
    ∀ᵐ x ∂(markedSampleLaw T β (t + 1) n),
      |conditionalProduct S β f I (t + 1) n x - ∏ i ∈ I, fittedResponse S (f i) (t + 1) n (stageState T (t + 1) n x)| ≤
        (e + m * ∑ J ∈ I.powerset, Err J * ∏ i ∈ I \ J, cap i) *
          ∏ i ∈ I, scoreMeanOver S (f i) (t + 1) n (stageState T (t + 1) n x) := by
  have hf := hF.fit; have hfl := hf.depth_lt
  obtain ⟨hπ, hbold⟩ := hPast ℓ hf hfl T hF.flow.isCutoff_bottom hF.flow.marksMeasurable β t n
  have hgood := (hF.grounds t htStep n hbs).mono fun _ hx => hx.1
  choose fm hfm hlive hae using fun i => (hprev i).1
  have hsm (i) : Measurable fun p : StageState T t (n * (ℓ).side) × StepOutcome ℓ n =>
      stepIncrement S f t n i p.1.1 p.2 := by
    have hm := ((hB ℓ hf T S.coeffs t n).2 (T.stage t).coupling (S.coeffs t) (fineWeight (f i) _)).1
    exact (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub_const _
  have hgb (J) (p) : |incrementProduct S f I J t n p| ≤ ∏ i ∈ I \ J, cap i := abs_product_le _ (fun i => hterm i _ _)
  have hgb0 : ∀ J, 0 ≤ ∏ i ∈ I \ J, cap i := fun J => Finset.prod_nonneg fun i _ => hcap i
  let μ := markedSampleLaw T β (t + 1) n
  let B (J : Finset (Fin k)) (x : MarkedSample ℓ (t + 1) n) := conditionalProduct S β f J t (n * (ℓ).side) x.1 *
      incrementProduct S f I J t n (stageState T t (n * (ℓ).side) x.1, x.2)
  let F (J : Finset (Fin k)) (x : MarkedSample ℓ (t + 1) n) := (∏ i ∈ J, fm i (stageState T t (n * (ℓ).side) x.1)) *
      incrementProduct S f I J t n (stageState T t (n * (ℓ).side) x.1, x.2)
  have e2 : caseLift T t n (productCaseFunction S f I t n fm) = ∑ J ∈ I.powerset, F J := funext fun x => by
    rw [Finset.sum_apply]; unfold caseLift productCaseFunction
    rw [← WeightedResponses.MarkedSample.stageState_fst T t _ x.1, Finset.prod_add]; rfl
  have hLm : Measurable (caseOnState T t n (productCaseFunction S f I t n fm)) :=
    Finset.measurable_prod _ fun i _ => ((hfm i).comp measurable_fst).add (hsm i)
  have hcases : ∀ (V : TorusField n) (q : CoarseState (T.stage t).toStepSetup n),
      (hotCaseGround (T.stage t).toStepSetup V q).IsCanonicalGround →
      CaseIntegrable (T.stage t).toStepSetup (hotCoreSites (T.stage t).toStepSetup V) V q (productCaseFunction S f I t n fm V) ∧
      caseMean (T.stage t).toStepSetup (hotCoreSites (T.stage t).toStepSetup V) V q (productCaseFunction S f I t n fm V) =
        caseMean (T.stage t).toStepSetup (hotCoreSites (T.stage t).toStepSetup V) V q (fun W Yt ωt bad b =>
          ∏ i ∈ I, centeredSupportResponse (S.setup t) V (fineWeight (f i) _) W Yt ωt bad b) := fun V q hGr => by
    refine caseMean_congr_live (hF.flow.isFlowStep t htStep.le).onFamily.isStep.1 (GasGround.canonical_side_le hGr) (hsplit _ hGr).1 ?_
    refine @fun W Yt ωt bad b hl => Finset.prod_congr rfl fun i _ => ?_
    have ht := T.stage_depth_of_zero hF.flow.startsAtWilson.depth_eq t
    rw [hlive i W Yt ωt hl, stepIncrement, stepSourceTerm_eq S (f i) ht, ← add_sub_assoc]; unfold fittedResponse
    rw [← weightSupportSites_fineWeight (ℓ).side (f i) ht (n * (ℓ).side)]; rfl
  have hIX : ∀ᵐ x ∂(markedSampleLaw T β (t + 1) n), CaseIntegrableAtSample T t n (productCaseFunction S f I t n fm) x :=
    hgood.mono fun x hx => (hcases x.2.2.1 (stageState T (t + 1) n x).2 hx).1
  let c (J : Finset (Fin k)) := Err J * ∏ i ∈ I \ J, cap i
  have hc (J) (hJ : J ∈ I.powerset) : 0 ≤ c J := mul_nonneg (herr J (Finset.mem_powerset.mp hJ)).1 (hgb0 J)
  let φ (V : TorusField n) : CaseFunction (T.stage t).toStepSetup n := fun W Yt ωt bad b =>
    ∑ J ∈ I.powerset, scoreCaseFunction S f J t n (c J) V W Yt ωt bad b
  have hmφ : Measurable (caseOnState T t n φ) := Finset.measurable_sum _ fun J _ =>
    (Finset.measurable_prod _ fun i _ => (measurable_scoreMeanOver S (f i) t _
      (hF.flow.isAdmissible t htStep.le).price.borel).comp measurable_fst).const_mul _
  have hpack (V : TorusField n) (q : CoarseState (T.stage t).toStepSetup n)
    (hGr : (hotCaseGround (T.stage t).toStepSetup V q).IsCanonicalGround) : CaseIntegrable
    (T.stage t).toStepSetup (hotCoreSites (T.stage t).toStepSetup V) V q (φ V) ∧ caseMean (T.stage t).toStepSetup
    (hotCoreSites (T.stage t).toStepSetup V) V q (φ V) ≤ (m * ∑ J ∈ I.powerset, c J) * ∏ i ∈ I, meanSiteScore
    (coarseLabelScore S.params.s₁ (S.setup t).score) (functionSites (ℓ).side (f i) (t + 1) n) q.1 q.2 := by
    rcases hmaj with hzero | hmaj
    · simp only [φ, scoreCaseFunction, c, hzero, zero_mul, Finset.sum_const_zero,
        mul_zero, caseMean_zero_fn, le_refl, and_true]
      exact caseIntegrable_zero
    have hs (J) (hJ : J ∈ I.powerset) := hmaj J (Finset.mem_powerset.mp hJ) _ hGr
    have hi (J) (hJ : J ∈ I.powerset) :
        CaseIntegrable (T.stage t).toStepSetup (hotCoreSites (T.stage t).toStepSetup V) V q
          (scoreCaseFunction S f J t n (c J) V) := caseIntegrable_const_mul (c J) (hs J hJ).1
    obtain ⟨hφ, hsum⟩ := MultiScaleMoments.cases_sum I.powerset hi; refine ⟨hφ, ?_⟩
    unfold φ; rw [hsum]; simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun J hJ => (caseMean_const_mul_fn (c J) (hs J hJ).1).trans_le ?_
    calc _ ≤ c J * (m * _) := mul_le_mul_of_nonneg_left (hs J hJ).2 (hc J hJ)
      _ = _ := by rw [show (hotCaseGround (T.stage t).toStepSetup V q).state = q from rfl]; ring
  let D := ∑ J ∈ I.powerset, B J
  have hμ : IsProbabilityMeasure (markedSampleLaw T β t (n * (ℓ).side)) :=
    (hT ℓ hf hfl T hF.flow.isCutoff_bottom hF.flow.marksMeasurable β (fun _ => 0) t (n * (ℓ).side)).1
  have hYb (i) : ∃ K : ℝ, Measurable (completedCentered S (f i) t (n * (ℓ).side)) ∧
      ∀ a, |completedCentered S (f i) t (n * (ℓ).side) a| ≤ K := by
    obtain ⟨hm, K, hK⟩ := (hB ℓ hf T S.coeffs t (n * (ℓ).side)).1 (fineWeight (f i) _)
    exact ⟨|K| + |centering S (f i) t (n * (ℓ).side)|, hm.sub_const _, fun a =>
      (abs_sub _ _).trans (add_le_add ((hK a).trans (le_abs_self K)) le_rfl)⟩
  choose KY hYm hKY using hYb
  obtain ⟨hDi, ⟨K, hDK⟩, hsum⟩ := conditional_product_of_sums (A := MarkedSample ℓ t (n * (ℓ).side))
    (B := StepOutcome ℓ n) (markedSampleLaw T β t (n * (ℓ).side)) μ (stageSigma T t (n * (ℓ).side), stageSigma T
    (t + 1) n) (stageState T t (n * (ℓ).side)) hπ (hSt ℓ hf T t (n * (ℓ).side)) hbold I (fun i => completedCentered S
    (f i) t (n * (ℓ).side)) (fun i p => stepIncrement S f t n i p.1.1 p.2) KY cap hYm hsm hKY (fun i p => hterm i _ _)
  have hstep : conditionalProduct S β f I (t + 1) n =ᵐ[μ] μ[D | (stageSigma T (t + 1) n)] := by
    simpa only [conditionalProduct, completedCentered_succ] using! hsum
  have hDle : ∀ᵐ x ∂μ, |D x - caseLift T t n (productCaseFunction S f I t n fm) x| ≤ caseLift T t n φ x := by
    have hIH := (Finset.eventually_all I.powerset).2 fun J hJ =>
      hπ.quasiMeasurePreserving.ae (herr J (Finset.mem_powerset.mp hJ)).2
    filter_upwards [hIH, hπ.quasiMeasurePreserving.ae (ae_all_iff.2 hae)] with x h2 h3
    simp only [D, e2, Finset.sum_apply, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J hJ => ?_); simp only [B, F]
    rw [← sub_mul, abs_mul]; simp only [h3]
    refine (mul_le_mul (h2 J hJ) (hgb J _) (abs_nonneg _) ((abs_nonneg _).trans (h2 J hJ))).trans_eq ?_
    dsimp [c, scoreCaseFunction, scoreMeanOver, caseLift]; ring
  have hIφ : ∀ᵐ x ∂μ, CaseIntegrableAtSample T t n φ x := hgood.mono fun x hx =>
    (hpack x.2.2.1 (stageState T (t + 1) n x).2 hx).1
  have hDb := hF.read t htStep n hbs _ φ hLm hmφ hIX hIφ D K hDi hDK hDle
  filter_upwards [hstep, hDb, hgood] with x hproduct h5 h8
  let G := hotCaseGround (T.stage t).toStepSetup x.2.2.1 (stageState T (t + 1) n x).2
  have hsame : ∏ i ∈ I, meanSiteScore (coarseLabelScore S.params.s₁ (S.setup t).score) (functionSites (ℓ).side
    (f i) (t + 1) n) G.state.1 G.state.2 = ∏ i ∈ I, scoreMeanOver S (f i) (t + 1) n (stageState T (t + 1) n x) := by
    refine Finset.prod_congr rfl fun i _ => ?_; unfold scoreMeanOver
    rw [hF.flow.score_succ t htStep]; rfl
  have hup' : ∏ i ∈ I, fittedResponse S (f i) (t + 1) n (stageState T (t + 1) n x) =
      ∏ i ∈ I, caseMean _ G.cut G.coarse G.state (centeredSupportResponse (S.setup t) G.coarse (fineWeight (f i) _)) :=
    Finset.prod_congr rfl fun i _ => (caseMean_eq_fittedResponse_of_ground hF (f i) htStep n G.coarse G.state h8).symm
  rw [hproduct, hup']; have hsplit' := (hsplit G h8).2
  have hgap := h5.trans (hpack G.coarse G.state h8).2
  erw [caseMeanAtSample, (hcases G.coarse G.state h8).2] at hgap; rw [hsame] at hsplit' hgap
  exact (abs_sub_le _ _ _).trans ((add_le_add hgap hsplit').trans_eq (by
    rw [add_comm, ← add_mul]))
include hSt hB hT hPast in
private theorem fittedIsConditionalMean_succ {S : ScoredStageTower T} {β : ℝ} {tp : ℕ} (hF : StageFacts S β tp)
    (f : FinePlaquetteFunction) {s : ℕ} (hs : s < tp) (n : ℕ) [NeZero n] (hbs : IsBlockTorusSide ℓ n)
    (ih : FittedIsConditionalMean S β f s (n * (ℓ).side)) : FittedIsConditionalMean S β f (s + 1) n := by
  have hgr := hF.grounds s hs n hbs
  refine ⟨⟨liveFittedResponse S f (s + 1) n, ?_, ?_, ?_⟩, ?_⟩
  · refine MeasurableFibres.measurable_prod_sigma fun Y => ?_
    exact Finset.measurable_sum _ fun z _ => ((hF.flow.isAdmissible (s + 1) hs).bounds.hull_borel n hbs z Y _).sub_const _
  · exact fun W Y ω hl => liveFittedResponse_of_live S f hl
  · exact hgr.mono fun x hx => liveFittedResponse_of_live S f hx.2
  · -- One factor gives the exact conditional mean: both error terms vanish.
    let g : Fin 1 → FinePlaquetteFunction := fun _ => f
    let v := caseMean (T.stage s).toStepSetup (n := n) ∅ (trivialField n) (emptyCoarseState _)
      (supportResponseSum (S.setup s) (trivialField n) (fineWeight f _))
    obtain ⟨K, hK⟩ := ((hB ℓ hF.fit T S.coeffs s n).2 (T.stage s).coupling (S.coeffs s) (fineWeight f _)).2
    have hstep := conditionalProduct_step (f := g) (cap := fun _ => |K| + |v|)
      hSt hB hT hPast hF hs hbs (fun _ => ih) (fun _ => by positivity)
      (fun _ W d => (abs_sub _ _).trans (add_le_add ((hK W d).trans (le_abs_self K)) le_rfl)) {0} 0 0 (fun _ => 0)
      (fun G hG => by
        simp only [Finset.prod_singleton, sub_self, abs_zero, zero_mul, le_refl, and_true]
        exact ((hF.variable_mean s hs n (fineWeight f _)).1 G hG).1)
      (Or.inl fun _ => rfl) (fun J hJ => by
        refine ⟨le_rfl, ?_⟩; rcases Finset.subset_singleton_iff.mp hJ with rfl | rfl
        · obtain ⟨hp, hm, -⟩ := hT ℓ hF.fit hF.fit.depth_lt T hF.flow.isCutoff_bottom
            hF.flow.marksMeasurable β (fun _ => 0) s (n * (ℓ).side)
          have hone := condExp_const (μ := markedSampleLaw T β s (n * (ℓ).side)) hm (1 : ℝ)
          exact Filter.Eventually.of_forall fun a => by
            simp only [conditionalProduct, Finset.prod_empty, hone, sub_self, abs_zero, zero_mul, le_refl]
        · filter_upwards [ih.2] with a ha
          simp only [conditionalProduct, Finset.prod_singleton, g, ha, sub_self, abs_zero, zero_mul, le_refl])
    filter_upwards [hstep] with a ha
    symm
    simpa only [conditionalProduct, Finset.prod_singleton, g, zero_mul, add_zero, abs_nonpos_iff, sub_eq_zero] using ha
end Core
open Filter RenormalizationStepParameters in
theorem fittedResponseIsConditionalMean (hSt : StageStatesMeasurableStatement) (hB : completedObservablesBounded)
    (hT : MarkedChainFacts) (hPast : FreeEnergiesOfTheFlow.MarkovPropertyOfStageStates)
    (hRead : conditionalMeanReadsCasesStatement) (hMV : supportResponseMeanStatement)
    (hGr : flowStatesAreGroundsStatement) : fittedResponseIsConditionalMeanStatement := by
  change ∀ᶠ T in assignmentFilter, _ at hGr ⊢
  have joint := assignmentFilterWith.and_side_radius hGr hRead
  refine assignmentFilterWith.mono_admissible (assignmentFilterWith.and_radius joint hMV) ?_
  rintro Tb hD ⟨⟨H₁, y₄, Y₄⟩, H₂⟩ K; obtain ⟨y₁, Y₁⟩ := H₁ K; obtain ⟨y₂, Y₂⟩ := H₂ K
  refine ⟨max (max y₁ y₄) (max y₂ Tb.floorMin), fun y hy hRS => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨hy₁, hy₄⟩, hy₂, hy₀⟩ := hy
  intro β T S tp hSK hOR hRR
  have hAT (u) (hu : u < tp) : ControlledStep Tb y (S.setup u) := (hOR.stageOnFlow u hu.le).onFamily
  have hK (u) : (S.setup u).responseParams = K := (hOR.params_eq u).trans hSK
  obtain ⟨hstep, hlive⟩ := Y₁ y hy₁ hRS β T S tp hSK hOR hRR
  have hF : StageFacts S β tp :=
    { fit := hD.fits y hy₀
      flow := hOR
      variable_mean := fun u hu n _ f => Y₂ y hy₂ _ _ (hK u) (hAT u hu) n f
      read := fun u hu n _ hbs => Y₄ y hy₄ hRS.returns_at hRS.wilson_expansion T β u n (hOR.towerAtCutoff hu.le)
        hOR.isCutoff_bottom hOR.marksMeasurable (hstep u hu)
        hbs.mul_side hbs.1
      grounds := fun u hu n _ hbs =>
        ((hlive n hbs).2 u hu).and ((hlive n hbs).1 (u + 1) hu) }
  refine ⟨hF, fun f s => ?_⟩
  -- The zero-error singleton case supplies the next level’s conditional mean.
  induction s with
  | zero => exact fun _ n _ _ => fittedIsConditionalMean_zero hT hF f n
  | succ s ih =>
    exact fun hs n _ hbs => fittedIsConditionalMean_succ hSt hB hT hPast hF f hs n hbs (ih (by omega) _ hbs.mul_side)
-- Top
theorem weightNorm_depth_congr (L : ℕ) (f : FinePlaquetteFunction) {t s : ℕ} (ht : t = s) (n : ℕ) (g : ℕ → ℕ) :
    weightNorm L (g t) (fineWeight f (fineSide L (t + 1) n)) = weightNorm L (g s) (fineWeight f (fineSide L (s + 1) n)) := by
  subst ht; rfl
end YangMills.Construction.FreeEnergies
end
