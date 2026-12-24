import YangMills.Response.Contours.MovesAlongLinearDirections
import YangMills.Response.Frames.FramesAreLocalProof
import YangMills.Polymers.Contours.FramesAlongUnitsProof
import YangMills.Polymers.Contours.ZonesOfAFamily
namespace YangMills.Construction.ClusterExpansionOfAStep
open scoped Quaternion
open BlockAverages LumpContours ColdStepAtMirrorFrames TopLevelSites TorusFields TorusLumps TorusChain StepCosts
  RenormalizationStepParameters
/-- The reflected and full torus charts use the same regularity argument.
Only the field on the box is needed when the reflected chart is used. -/
theorem frameCoord_analyticAt_and_mixedDeriv (ℓ : TorusLumps.StepParameters) {δ lam ρA σA cg s : ℝ} {N : ℕ → ℝ}
    (hLodd : Odd ℓ.side) (hch : ColdChain.ColdChainConstants ℓ.coupling δ ℓ.side lam ρA σA cg N)
    (hs0 : 0 < s) (hsA : s ≤ σA) (t : ℕ) {m n : ℕ} [NeZero n] (hm16 : 16 ≤ m) (hn64 : 64 ≤ n)
    (V : TorusField n) (b : TorusBond (n * ℓ.side)) (hb : b ∈ chartBonds ℓ.side n)
    {r : ℕ} (hmr : m ≤ r) (hsmall : ¬ 4 * m + 5 < n → n / 2 ≤ r)
    (hcold : StepFrames.ColdNearSite s r (parentBlock ℓ.side b.1) V)
    (j : ℕ) (c : Fin j → TorusBond n) (X : Fin j → imaginaryQuaternions) :
    AnalyticAt ℝ (fun τ : Fin j → ℝ => frameCoord ℓ ρA t m (perturb c X τ V) b) 0 ∧ (1 ≤ j → AreUnitVectors X →
        ‖mixedDeriv (fun V' : TorusField n => frameCoord ℓ ρA t m V' b) V c X‖ ≤ 16 ^ j * N j) := by
  obtain ⟨δpos, _, _, _, ρle, _, _, Npos, hbody⟩ := hch
  set F := torusFrame ℓ.side t n with hF
  have hn : ∀ i, F.extent i = n := fun _ => rfl
  have hodd : Odd F.blockSide := hLodd
  have hs2 : ∀ i, 2 ≤ F.extent i := fun i => by rw [hn]; omega
  have hper : ∀ i, NeZero (F.period F.top i) := fun i => ⟨by rw [period_top_of_extent hn]; omega⟩
  have hp : ∀ i, F.period F.top i = n := period_top_of_extent hn
  have hamb : IsAdmissibleAmbient F := Or.inr fun i => by rw [hn]; omega
  have hnt := not_tree_of_chartBond t hLodd ((by decide : 2 ≤ 64).trans hn64) hb
  set c₁ : Fin j → F.Cell × Fin 4 := fun l => (torusSiteInFrame F F.top (c l).1, (c l).2) with hc₁
  by_cases hbig : 4 * m + 5 < n
  · have hsides : ∀ i, 4 * m + 5 < F.extent i := fun i => by rw [hn]; exact hbig
    set Y₁ := torusSiteInFrame F F.top (parentBlock ℓ.side b.1) with hY₁
    set M := reflectedFrame F m with hM
    set G : M.GaugeField M.top → imaginaryQuaternions := minimizingBondCoordinate ℓ.coupling ρA (finiteCells M)
      (reflectedBond (F := F) m (torusSiteInFrame F F.depth b.1, b.2)) with hG
    have hframe (V' : TorusField n) : frameCoord ℓ ρA t m V' b =
        G (reflectedField m Y₁ (readAtLevel F F.top V')) := frameCoord_on_reflected_box ℓ ρA t hbig V' b
    set V₁ := readAtLevel F F.top V with hV₁; set U := reflectedField m Y₁ V₁ with hU
    set Yd : Fin j → M.Cell → Fin 4 → imaginaryQuaternions :=
      fun l => reflectedDirection m Y₁ V₁ (c₁ l) (X l) with hYd
    have hs : ∀ i, 2 * m + 2 < F.extent i := fun i => by have := hsides i; omega
    have hJ := fun l => reflectedImagesOfBond F m Y₁ (c₁ l) (by omega) hs
    choose J hJcard hJ0 hJnorm _ _ using hJ
    have hs' (i) : 2 ≤ M.extent i := show 2 ≤ 4 * m by
      omega
    have hamb' : IsAdmissibleAmbient M := Or.inr fun i => show 64 ≤ 4 * m by
      omega
    have hreg' := isOrthantRegular_finiteCells (F := M) (fun i => by have := hs' i; omega) 1024
    have hcoldU : IsCold (finiteCells M) M.top s U := by
      refine isCold_reflectedField (F := F) hn (m := m) (by omega) hs0 V (parentBlock ℓ.side b.1)
        fun a μ ν hlt ho => hcold _ μ ν hlt fun z hz => ?_
      obtain ⟨d, hd, rfl⟩ := (mem_plaquetteVertices_iff_offset _ _ _ _).mp hz
      rw [add_assoc, ← TorusFields.siteOfInt_add]; refine (supDist_add_siteOfInt_le _ _ m fun i => ?_).trans hmr
      have := abs_le.mp (ho d hd i); omega
    have hcoord := (hbody M 1024 _ rfl hamb' le_rfl hreg' _ U hs0 hsA hcoldU).2.2.2.1
    obtain ⟨han, hder⟩ := hcoord _ (chord_in_full_frame (F := M) hodd hs'
      (reflectedBond (F := F) m (torusSiteInFrame F F.depth b.1, b.2)) fun ht =>
        hnt ((isAxialTreeBond_reflected_iff hodd hs2 (m := m) (by omega) (torusSiteInFrame F F.depth b.1) b.2).mp ht))
    obtain ⟨hAn, hExp⟩ := derivThroughReflection F m Y₁ V₁ imaginaryQuaternions G (by omega) hs han
    have hfun : (fun τ : Fin j → ℝ => frameCoord ℓ ρA t m (perturb c X τ V) b) =
        fun τ => G (reflectedField m Y₁ (rotatedField (BlockAverages.bondSpread c₁ X τ) V₁)) := funext fun τ => by
      rw [hframe, readAtLevel_perturb hp]
    refine ⟨hfun.symm ▸ hAn j c₁ X, fun hj1 hX => ?_⟩; rw [mixedDeriv, hfun]
    have hd := hExp j c₁ X J (fun l z i h => hJ0 l V₁ (X l) z i h)
    change ‖bondDeriv (fun W => G (reflectedField m Y₁ W)) V₁ c₁ X‖ ≤ _; rw [hd]
    have hterm (r) (hr : r ∈ Fintype.piFinset J) :
        ‖mixedBondDerivative G U r (fun l => Yd l (r l).1 (r l).2)‖ ≤ N j := by
      have hu : AreUnitVectors (fun l => Yd l (r l).1 (r l).2) := fun l => by
        exact (hJnorm l V₁ (X l) (r l) ((Fintype.mem_piFinset.mp hr) l)).trans (hX l)
      refine (hder j r _ hj1 hu).trans ?_
      exact mul_le_of_le_one_right (Npos j).le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))
    exact (ReflectedFrame.norm_sum_le_card_mul _ _ _ hterm).trans
      (mul_le_mul_of_nonneg_right (ReflectedFrame.card_piFinset_le J hJcard) (Npos j).le)
  · set G : F.GaugeField F.top → imaginaryQuaternions :=
      minimizingBondCoordinate ℓ.coupling ρA (finiteCells F) (torusSiteInFrame F F.depth b.1, b.2) with hG
    have hframe (V' : TorusField n) : frameCoord ℓ ρA t m V' b =
        G (readAtLevel F F.top V') := frameCoord_of_small V' b hbig
    have hreg := isOrthantRegular_finiteCells (F := F) (fun i => by have := hs2 i; omega) 1024
    have hcoldV : IsCold (finiteCells F) F.top s (readAtLevel F F.top V) :=
      isCold_readAtLevel hn fun x μ ν hlt => hcold x μ ν hlt fun z _ =>
        ((TorusFields.supDist_le_iff _ z _).mpr fun i => ZMod.natAbs_valMinAbs_le _).trans (hsmall hbig)
    have hcoord := (hbody F 1024 _ rfl hamb le_rfl hreg _ _ hs0 hsA hcoldV).2.2.2.1
    obtain ⟨han, hder⟩ := hcoord _ (chord_in_full_frame hodd hs2 _ hnt)
    have hfun : (fun τ : Fin j → ℝ => frameCoord ℓ ρA t m (perturb c X τ V) b) =
        fun τ => G (rotatedField (BlockAverages.bondSpread c₁ X τ) (readAtLevel F F.top V)) := funext fun τ => by
      rw [hframe, readAtLevel_perturb hp]
    refine ⟨hfun.symm ▸ han j c₁ X, fun hj1 hX => ?_⟩
    unfold mixedDeriv; rw [hfun]; refine (hder j c₁ X hj1 hX).trans ?_
    refine (mul_le_of_le_one_right (Npos j).le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))).trans ?_
    exact le_mul_of_one_le_left (Npos j).le (one_le_pow₀ (by norm_num))
end YangMills.Construction.ClusterExpansionOfAStep

namespace YangMills.Construction.MovedTopMarks
open scoped Quaternion
open Filter
open BlockAverages ColdStepAtMirrorFrames BondMoves TorusFields RenormalizationStepParameters TorusLumps MovedTopMarks StepCosts
open UnitFamilies in
theorem frameAlongMoveBounds_holds : FrameAlongMoveBounds := fun T hT => by
  obtain ⟨_, _, _, _, _, _, _, hKpos, _⟩ := hT.chain
  have hρ : 0 ≤ T.ρA := hT.chain.2.2.2.1.le
  refine ⟨fun j => 16 ^ j * T.N j, (2 : ℝ) ^ 1600, fun j => by positivity [hKpos j], ?_⟩
  intro x y hxy t n _ hn V hV k c X hu b hb
  have hn64 : 64 ≤ n := le_trans (by norm_num) (hT.n₀_ge.trans hn); have hσ := hT.σ_pos
  have hframe := ClusterExpansionOfAStep.frameCoord_analyticAt_and_mixedDeriv
    (T.stepParameters y) hT.L_odd hT.chain (s := 5 / 4 * T.threshold) (by positivity)
    (by linarith [hT.σ_le]) t (LinearDirections.sixteen_le_boxRadius hxy) hn64 V b hb
    (r := boxRadius x + n) (by omega) (fun _ => by omega) (fun x μ ν hμν _ => hV x μ ν hμν)
  let G : TorusField n → imaginaryQuaternions := fun V' =>
    StepCosts.frameCoord (T.stepParameters y) T.ρA t (boxRadius x) V' b
  have hana : ContDiffAt ℝ 40 (fun u : Fin k → ℝ => G (perturb c X u V)) 0 := (hframe k c X).1.contDiffAt
  have hjet {j i : ℕ} (c' : Fin j → TorusBond n) (X' : Fin j → imaginaryQuaternions) (V' : TorusField n)
      (p : Fin i → Fin j) (hat : ContDiffAt ℝ i (fun u : Fin j → ℝ => G (perturb c' X' u V')) 0) :
      iteratedFDeriv ℝ i (frameAlongMove (T.stepParameters y) T.ρA t (boxRadius x) V' c' X' b) 0
        (fun s => Pi.single (p s) 1) = ((mixedDeriv G V' (c' ∘ p) (X' ∘ p) : imaginaryQuaternions) : ℍ[ℝ]) := by
    change iteratedFDeriv ℝ i (imaginaryQuaternions.subtypeL ∘ fun u : Fin j → ℝ => G (perturb c' X' u V')) 0 _ = _
    rw [imaginaryQuaternions.subtypeL.iteratedFDeriv_comp_left hat le_rfl, mixedDeriv_comp G V' c' X' p hat]; rfl
  refine ⟨?_, fun u => norm_frameAlongMove_le _ hρ _ _ _ _ _ _ _, @fun i hi1 hi2 => ?_, ?_⟩
  · exact imaginaryQuaternions.subtypeL.contDiff.contDiffAt.comp 0 hana
  · refine opNorm_le_of_basis _ (by positivity [hKpos i]) fun p => ?_
    rw [hjet c X V p (hana.of_le (by exact_mod_cast hi2))]
    exact (hframe i (c ∘ p) (X ∘ p)).2 hi1 (fun l => hu (p l))
  · intro hside hoff
    -- Outside the box every perturbation leaves the reflected field unchanged.
    refine Filter.Eventually.of_forall fun u => ?_; unfold frameAlongMove
    have hm : 0 < boxRadius x := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 16) (LinearDirections.sixteen_le_boxRadius hxy)
    have e := FrameLocality.frameCoordLocal_of_odd (T.stepParameters y) T.ρA t (boxRadius x) n n
      (perturb c X u V) (perturb c X 0 V) b b hT.L_odd hm hside hside rfl rfl
    have hagree : FieldsAgreeNear (perturb c X u V) (perturb c X 0 V) (parentBlock T.side b.1)
      (parentBlock T.side b.1) (boxRadius x) := fun h hh => (TorusFields.perturb_apply_of_ne c X u V _
      (fun l => hoff l h hh)).trans (TorusFields.perturb_apply_of_ne c X 0 V _ (fun l => hoff l h hh)).symm
    rw [e hagree]
end YangMills.Construction.MovedTopMarks
open scoped Quaternion
namespace YangMills.Construction.StepFrames
open BlockAverages LumpContours GaugeFixing ColdStepAtMirrorFrames TopLevelSites TorusFields TorusLumps StepCosts
theorem continuousOn_frameCoord_of_cold_holds : continuousOn_frameCoord_of_cold := by
  intro ℓ δ lam ρA σA cg N hfit hch hσ t m n _ hm hn64 b hb r hmr hsmall V hcold
  have hcont : ContinuousAt (fun W => frameCoord ℓ ρA t m W b) V :=
    FiniteBondPerturbations.continuousAt_of_perturbations (ι := TorusSite n) fun j c X =>
      (ClusterExpansionOfAStep.frameCoord_analyticAt_and_mixedDeriv ℓ hfit.L_odd
        hch hfit.σ_pos hσ t hm hn64 V b hb hmr hsmall hcold j c X).1.continuousAt
  exact (continuous_subtype_val.continuousAt.comp hcont).continuousWithinAt
end YangMills.Construction.StepFrames

open MeasureTheory
namespace YangMills.Construction
open BlockAverages LumpContours TopLevelSites TorusFields TorusLumps StepCosts HoledShares
  StateMeasurability
open ShareMeasurability in
theorem ShareMeasurability.levelShareOffHotMeasurable
    (hc : ComplementOfThickenedLumpsRegular) : LevelShareOffHotMeasurable := by
  intro ℓ δ lam ρA σA cg N hadm hch hσ t n _ hB Y
  classical
  obtain ⟨_, _, _, _, _, _, _, _, hbody⟩ := hch
  have hLn : ℓ.side ∣ n := hB.1
  have hLpos : 0 < ℓ.side := hadm.L_odd.pos; have hσpos := hadm.σ_pos
  have hn64 : 64 ≤ n := by
    have h1 : ℓ.side * ℓ.n₀ ≤ n := hB.2; have h2 : 4096 ≤ ℓ.n₀ := hadm.n₀_ge
    have h3 : ℓ.n₀ ≤ ℓ.side * ℓ.n₀ := Nat.le_mul_of_pos_left _ hLpos; omega
  have hn : ∀ i, (torusFrame ℓ.side t n).extent i = n := fun _ => rfl
  have hamb : IsAdmissibleAmbient (torusFrame ℓ.side t n) := Or.inr fun i => by rw [hn]; omega
  have hpos : ∀ i, 0 < (torusFrame ℓ.side t n).extent i := fun i => by rw [hn]; omega
  have : Finite (torusFrame ℓ.side t n).Cell := finite_cell hpos
  refine measurable_of_countable_cover (ι := Finset (Finset (TorusSite n)))
    (fun H => {V | torusHotLumps ℓ V = H})
    (fun H => measurableSet_torusHotLumps_eq hadm hLn H) (fun V => ⟨torusHotLumps ℓ V, rfl⟩)
    fun H => ?_
  rcases isEmpty_or_nonempty {V : TorusField n | torusHotLumps ℓ V = H} with he | ⟨⟨V₀, h₀⟩⟩
  · exact measurable_of_empty _
  let S : Finset (torusFrame ℓ.side t n).Cell := cellsOfSites (torusFrame ℓ.side t n) (coldRegion ℓ V₀)
  let G : (torusFrame ℓ.side t n).GaugeField (torusFrame ℓ.side t n).top → ℝ :=
    minimalCellShare ℓ.coupling S (torusSiteInFrame (torusFrame ℓ.side t n) (t + 1) Y)
  have hcold' (x : {V : TorusField n | torusHotLumps ℓ V = H}) : coldRegion ℓ x.1 = coldRegion ℓ V₀ := by
    simp only [coldRegion, torusHotSites, (x.2.trans h₀.symm : torusHotLumps ℓ x.1 = torusHotLumps ℓ V₀)]
  show Measurable fun x : {V : TorusField n | torusHotLumps ℓ V = H} =>
    levelShare ℓ.coupling ℓ.side (t + 1) (coldRegion ℓ x.1) Y x.1
  simp only [hcold']; refine Continuous.measurable (continuous_iff_continuousAt.mpr fun x => ?_)
  have hS : S = cellsOfSites (torusFrame ℓ.side t n) (Finset.univ \ thickening lumpRange (torusHotSites ℓ x.1)) :=
    congrArg (cellsOfSites (torusFrame ℓ.side t n)) (hcold' x).symm
  have hreg : IsOrthantRegular S 2047 := hS.symm ▸ isOrthantRegular_cellsOfSites_compl_thickening hc hadm hLn hn x.1
  have hcold : IsCold S (torusFrame ℓ.side t n).top ℓ.threshold (readAtLevel (torusFrame ℓ.side t n)
    (torusFrame ℓ.side t n).top x.1) := hS.symm ▸ isCold_cellsOfSites_compl_thickening hadm hLn hn x.1
  obtain ⟨_, _, hsh, _⟩ := hbody (torusFrame ℓ.side t n) 2047 S rfl hamb (by norm_num) hreg ℓ.threshold _ hσpos hσ hcold
  have hG : ContinuousAt G (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top x.1) :=
    FiniteBondPerturbations.continuousAt_of_perturbations (ι := (torusFrame ℓ.side t n).Cell) fun k c X =>
    (hsh.2.1 (torusSiteInFrame (torusFrame ℓ.side t n) (t + 1) Y) k c X).continuousAt
  have hr : Continuous fun x : {V : TorusField n | torusHotLumps ℓ V = H} =>
      readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top x.1 :=
    (_root_.YangMills.Construction.StepCosts.continuous_readAtLevel _).comp continuous_subtype_val
  exact ContinuousAt.comp (f := fun x : {V : TorusField n | torusHotLumps ℓ V = H} =>
    readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top x.1) hG hr.continuousAt
end YangMills.Construction
namespace YangMills.Construction.ClusterExpansionOfAStep
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Set
open BlockAverages ColdStepAtMirrorFrames StepSettings StepGas TorusLumps TorusFields StepCosts StateMeasurability
namespace CaseIntegrandMeasurability
variable {R : StepSetup} {n : ℕ} [NeZero n]
variable {G : GasGround R n}
-- Pieces
variable (hK : BondKernelBorel) (hC : ChartCoordMeasurable)
  (hrow : R.HasExpansions) (hp : IsCutoff R.ballRadius R.barrierFn)
  (hside : IsBlockTorusSide R.params (n * R.params.side))
include hK hC hrow hp hside
open Classical in
theorem measurable_restIntegrand (F : CaseFunctional R n) (hF : IsCaseFunctional F)
    (bad free : Finset (TorusBond (n * R.params.side))) (Yt : Finset (TorusSite (n * R.params.side)))
    (b : BaseChoice R.params.side n) : Measurable fun p : TorusField (n * R.params.side) ×
    (G.state.unlabelled Yt → R.labels.Ω) => G.restIntegrand F bad Yt b free p.2 p.1 := by
  have : StandardBorelSpace (CoarseLabel R.labels.Ω R.params.side) := standardBorelSpace_coarseLabel
  have hl : Measurable fun p : TorusField (n * R.params.side) × (G.state.unlabelled Yt → R.labels.Ω) =>
      G.state.fillLabels Yt p.2 := (measurable_fillLabels G.state Yt).comp measurable_snd
  have hstate := CoarseMeasurability.measurableSet_coarseStateOf_eq G.cut bad b Yt G.state.1
    (ω := fun _ => G.state.2) measurable_const (W := Prod.fst) measurable_fst hl
  have hM := ChartMarkMeasurability.measurable_product_marks hp hC G.coarse (markedBonds R G.cut \ free) bad
  have hw := CoarseMeasurability.measurable_stepWeight_on_hull hK hrow hside Yt b
    (v := fun _ => G.coarse) measurable_const (W := Prod.fst) measurable_fst hl (hM.comp measurable_fst)
  have hf := (hF.measurable Yt bad b).comp (measurable_fst.prodMk hl)
  convert (hf.mul hw.ennreal_ofReal).indicator hstate using 1
  funext p
  by_cases h : IsHullState R.params R.range p.1 Yt <;>
    simp [GasGround.restIntegrand, GasGround.remainingMarks, Set.indicator, Function.comp_apply, h]
theorem measurable_caseIntegrand (F : CaseFunctional R n) (hF : IsCaseFunctional F)
    (bad : Finset (TorusBond (n * R.params.side))) (Yt : Finset (TorusSite (n * R.params.side)))
    (b : BaseChoice R.params.side n) : Measurable fun p : TorusField (n * R.params.side) ×
    (G.state.unlabelled Yt → R.labels.Ω) => G.caseIntegrand F bad Yt b p.1 p.2 := by
  have hW : Measurable fun p : TorusField (n * R.params.side) × (G.state.unlabelled Yt → R.labels.Ω) =>
      G.state.fieldWithStoredLinks p.1 :=
    (measurable_fieldWithStoredLinks (R := R) G.state.1).comp
      ((measurable_const (a := G.state.2)).prodMk measurable_fst)
  simpa only [Function.comp_def, GasGround.caseIntegrand, GasGround.restIntegrand, stepWeight,
    markProduct, GasGround.remainingMarks, Finset.sdiff_empty] using
    (measurable_restIntegrand (G := G) hK hC hrow hp hside F hF bad ∅ Yt b).comp (hW.prodMk measurable_snd)
end CaseIntegrandMeasurability
open CaseIntegrandMeasurability in
theorem caseIntegrandMeasurable_of (hK : BondKernelBorel) (hC : ChartCoordMeasurable)
    (hA : AllowedStatesMeasurable) (hFc : ActivityIsMeasurable) : CaseIntegrandMeasurable := by
  classical
  intro R hfit hrow hcut n _ G hG
  have hside : IsBlockTorusSide R.params (n * R.params.side) :=
    IsBlockTorusSide.of_coarse_floor (GasGround.canonical_side_le hG)
  have hrest := measurable_restIntegrand (G := G) hK hC hrow hcut hside
  refine ⟨fun F hF bad Yt b => measurable_caseIntegrand (G := G) hK hC hrow hcut hside F hF bad Yt b,
    fun F hF bad free Yt b ν => ?_, fun i => ⟨hA R hfit hrow hcut n G i hG, hFc R hfit hrow hcut n G i hG⟩⟩
  simpa only [Function.comp_def] using (hrest F hF bad free Yt b).comp (measurable_prodMk_right (y := ν))
end YangMills.Construction.ClusterExpansionOfAStep
open scoped Classical
namespace YangMills.Construction
open BlockAverages LumpContours ColdStepAtMirrorFrames TopLevelSites TorusFields TorusLumps StepSettings StepCosts
  StateMeasurability StepFrames RenormalizationStepParameters StepGas ColdChain
namespace CoarseFactorMeasurability
open ClusterExpansionOfAStep.BlockActivityMeasurability (measurable_readAtLevel)
section
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem isAdmissibleOn_of_shapeEquivalent {p p' : CoarseState R n} (h : ShapeEquivalent p p') {C X : Finset
    (TorusSite n)} (hhot : frameHotLumps R.params (sitesInBlocks R.params.side p.markedZone) p.storedField =
    frameHotLumps R.params (sitesInBlocks R.params.side p'.markedZone) p'.storedField)
    (ha : p.IsAdmissibleCoarseState C X) : p'.IsAdmissibleCoarseState C X := by
  have hz := markedZone_eq h; have hb := storedBadBonds_eq h
  have hf := storedFieldBonds_eq h; have hl := labelSet_eq h
  have hc : frameHotLumpSites R.params (sitesInBlocks R.params.side p'.markedZone) p'.storedField =
      frameHotLumpSites R.params (sitesInBlocks R.params.side p.markedZone) p.storedField := by
    unfold frameHotLumpSites; rw [hhot]
  refine ⟨hz ▸ ha.eq_thickening, ?_, hz ▸ ha.subset_dataZone, hb ▸ ha.badBonds_subset, ?_, ?_, ?_, ?_, ?_⟩
  · intro y s hs; rcases markAt_shape h y with ⟨h1, h2⟩ | ⟨s₀, s₁, h1, h2, h3, _⟩
    · rw [h2] at hs; exact absurd hs (by simp)
    · rw [h2] at hs; obtain rfl := Option.some.inj hs; exact h3 ▸ ha.isCore_eq y s₀ h1
  · rw [← hf, ← hz]; exact ha.fieldBonds_eq
  · rw [← hb, ← hl]; exact ha.attached_eq
  · rw [← hb, ← hl, ← hz]; exact ha.storedBlocks_eq
  · rw [hc, ← hl]; exact ha.hotHull_subset
  · rw [hc, ← hl]; exact ha.component_meets
theorem mem_hotNeighbourhoodOn (hfit : R.params.Admissible) (hLn : R.params.side ∣ n) {X : Finset (TorusSite n)}
    {V : TorusField n} {x : TorusSite n} {μ ν : Fin 4}
    (hlt : μ < ν) (hs : R.params.threshold ≤ curvature V x μ ν) (hc : ∀ z ∈ plaquetteVertices x μ ν, z ∈ X)
    {y : TorusSite n} (hy : supDist y x ≤ 2 * R.nextRange) : y ∈ hotNeighbourhoodOn R X V := by
  refine (mem_thickening _ _ _).mpr ⟨x, ?_, hy⟩
  refine Finset.mem_biUnion.mpr ⟨torusLumpOf R.params x, ?_, mem_torusLumpOf_self x⟩
  exact (mem_hotLumpsOn_iff _ hfit hLn X V _).mpr ⟨x, μ, ν, hlt, hs, hc, x, base_mem_plaquetteVertices x μ ν, rfl⟩
alias labelAt_eq_inr_labeling := _root_.YangMills.Construction.ClusterExpansionOfAStep.labelAt_eq_inr_labeling
theorem prod_chainComponents_congr {Ω : Type} {m : ℕ} [NeZero m]
    (Φ : TorusField m → (Y : Finset (TorusSite m)) → (Y → Ω) → Finset (TorusSite m) → ℝ) (r : ℕ)
    (W : TorusField m) {B A : Finset (TorusSite m)} (hB : B = A) (l : B → Ω) :
    ∏ Xc ∈ chainComponents r B, Φ W B l Xc = ∏ Xc ∈ chainComponents r A, Φ W A (fun z => l ⟨z, hB ▸ z.2⟩) Xc := by
  subst hB; rfl
end
theorem measurableSet_hotNeighbourhoodOn_eq {R : StepSetup} {n : ℕ} [NeZero n]
    (X : Finset (TorusSite n)) {β : Type} [MeasurableSpace β] {f : β → TorusField n} (hf : Measurable f)
    (C : Finset (TorusSite n)) : MeasurableSet {b | hotNeighbourhoodOn R X (f b) = C} := by
  let F := stepBlockFrame R.params.side (n / R.params.side)
  exact ((measurable_readAtLevel (F := F) 0).comp hf) (measurableSet_lumpPredicate R.params.grid R.params.threshold
    (X.image (torusSiteInFrame F 0)) fun H =>
      thickening (2 * R.nextRange) ((H.image fun l => l.image (toTorusSite n)).biUnion id) = C)
noncomputable def storedBaseWeight {R : StepSetup} {n : ℕ} [NeZero n] (p : CoarseState R n) : ℝ :=
  ∏ y ∈ p.markedZone, match p.markAt y with
    | some s => blockBaseWeight R.params
        (frameHotLumps R.params (sitesInBlocks R.params.side p.markedZone) p.storedField)
        (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y)
        (torusSiteInFrame (stepBlockFrame R.params.side n) 0 (blockSite y s.basePoint))
    | none => 1
theorem storedBaseWeight_congr {R : StepSetup} {n : ℕ} [NeZero n] {p p' : CoarseState R n} (h : ShapeEquivalent p p')
    (hhot : frameHotLumps R.params (sitesInBlocks R.params.side p.markedZone) p.storedField = frameHotLumps R.params
    (sitesInBlocks R.params.side p'.markedZone) p'.storedField) : storedBaseWeight p = storedBaseWeight p' := by
  unfold storedBaseWeight; rw [hhot, markedZone_eq h]
  refine Finset.prod_congr rfl fun y _ => ?_
  rcases markAt_shape h y with ⟨h1, h2⟩ | ⟨s, s', h1, h2, _, _, _, h3, _⟩
  · rw [h1, h2]
  · simp only [h1, h2, h3]
end CoarseFactorMeasurability
open CoarseFactorMeasurability in
theorem CoarseFactorMeasurability.coarseFactorExpansionMeasurable_holds (hFC : continuousOn_frameCoord_of_cold)
    (hCC : ChartCoordMeasurable) : CoarseFactorExpansionMeasurable := fun T hT => by
  refine ⟨0, fun y _ R htab hform n _ hB Y X => ?_⟩
  have hfit := hform.admissible; have hLn : R.params.side ∣ n := hB.1
  haveI hnz : NeZero (n * R.params.side) := ⟨mul_ne_zero (NeZero.ne n) hfit.L_odd.pos.ne'⟩
  haveI hnd : NeZero (n / R.params.side) := neZero_div_side hLn
  obtain ⟨hch, hσ⟩ := ClusterExpansionOfAStep.stepColdBounds hT htab
  obtain ⟨hm, hn64, hm2, hsm⟩ := ClusterExpansionOfAStep.stepFrameBounds hform hB
  have hcut := hform.isCutoff
  have hrow := hform.hasExpansions.2; have hblock := hB.mul_side
  let Z : Finset (TorusSite n) := Y ∩ X
  let rs : (Y → CoarseLabel R.labels.Ω R.params.side) → (Z → CoarseLabel R.labels.Ω R.params.side) :=
    fun ω y => ω ⟨y, (Finset.mem_inter.mp y.2).1⟩
  have hrs : Measurable rs := measurable_pi_iff.mpr fun y => measurable_pi_apply _
  let Q : (Y → CoarseLabel R.labels.Ω R.params.side) → CoarseState R n := fun ω => ⟨Z, rs ω⟩
  let τ : (Y → CoarseLabel R.labels.Ω R.params.side) → Z → Option (BlockShape R.params.side) :=
    fun ω y => labelShape (rs ω y)
  let Hv : (Y → CoarseLabel R.labels.Ω R.params.side) → Finset (Finset ((stepBlockFrame R.params.side n).Site 0)) :=
    fun ω => frameHotLumps R.params (sitesInBlocks R.params.side (Q ω).markedZone) (Q ω).storedField
  have hsame : ∀ ω ω', τ ω = τ ω' → ShapeEquivalent (Q ω) (Q ω') := fun ω ω' e =>
    ClusterExpansionOfAStep.BlockActivityMeasurability.shapeEquivalent_of fun y => congrFun e y
  have hτ (t) : MeasurableSet {ω | τ ω = t} := by
    simp only [τ, funext_iff, Set.ofPred_forall]
    exact MeasurableSet.iInter fun z => ((measurable_pi_apply z).comp hrs) (measurableSet_configShape (t z))
  have hstored : Measurable fun ω => (Q ω).storedField := (measurable_storedField Z).comp hrs
  have hH (H) : MeasurableSet {ω | Hv ω = H} := by
    -- Once the labels have fixed shape, only the field varies in the lump test.
    refine measurableSet_setOfPred.mpr (MeasurableFibres.measurable_of_eqOn_fibres τ hτ fun ω₀ => ?_)
    refine ⟨fun ω => frameHotLumps R.params (sitesInBlocks R.params.side (Q ω₀).markedZone)
      (Q ω).storedField = H, measurableSet_setOfPred.mp ?_, ?_⟩
    · have hr := (ClusterExpansionOfAStep.BlockActivityMeasurability.measurable_readAtLevel (F := stepBlockFrame R.params.side n) 0).comp hstored
      exact hr (measurableSet_lumpPredicate R.params.grid R.params.threshold
        ((sitesInBlocks R.params.side (Q ω₀).markedZone).image (torusSiteInFrame (stepBlockFrame R.params.side n) 0))
        fun A => A = H)
    · intro ω he; unfold Hv; rw [markedZone_eq (hsame ω ω₀ he)]
  have hC (C) : MeasurableSet
      {p : TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side) | hotNeighbourhoodOn R X p.1 = C} :=
    measurableSet_hotNeighbourhoodOn_eq X measurable_fst C
  let S : ((Z → Option (BlockShape R.params.side)) × Finset (TorusSite n) ×
      Finset (Finset ((stepBlockFrame R.params.side n).Site 0))) →
      Set (TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side)) := fun i =>
    (Prod.snd ⁻¹' ({ω | τ ω = i.1} ∩ {ω | Hv ω = i.2.2})) ∩ {p | hotNeighbourhoodOn R X p.1 = i.2.1}
  refine measurable_of_countable_cover S (fun i => (measurable_snd ((hτ _).inter (hH _))).inter (hC _))
    (fun p => ⟨(τ p.2, hotNeighbourhoodOn R X p.1, Hv p.2), ⟨rfl, rfl⟩, rfl⟩) ?_
  rintro ⟨t, C, H⟩; rcases isEmpty_or_nonempty (S (t, C, H)) with he | ⟨⟨p₀, ⟨h₁, h₂⟩, h₃⟩⟩
  · exact measurable_of_empty _
  have hsh (x : S (t, C, H)) : ShapeEquivalent (Q p₀.2) (Q x.1.2) := hsame _ _ (h₁.trans x.2.1.1.symm)
  have hHx (x : S (t, C, H)) : Hv p₀.2 = Hv x.1.2 := h₂.trans x.2.1.2.symm
  have hCx (x : S (t, C, H)) : hotNeighbourhoodOn R X x.1.1 = C := x.2.2
  have hsh' (x : S (t, C, H)) : ShapeEquivalent (Q x.1.2) (Q p₀.2) := hsame _ _ (x.2.1.1.trans h₁.symm)
  have hval (x : S (t, C, H)) : coarseFactorExpansion R n x.1.1 Y x.1.2 X =
      coarseFactor x.1.1 (⟨Y, x.1.2⟩ : CoarseState R n) X := dif_neg (NeZero.ne n)
  have hx1 : Measurable fun x : S (t, C, H) => x.1.1 := measurable_fst.comp measurable_subtype_coe
  have hx2 : Measurable fun x : S (t, C, H) => x.1.2 := measurable_snd.comp measurable_subtype_coe
  by_cases adm : (Q p₀.2).IsAdmissibleCoarseState C X
  swap
  · convert (measurable_const : Measurable fun _ : S (t, C, H) => (0 : ℝ)) using 2 with x
    rw [hval]
    have hna : ¬ (Q x.1.2).IsAdmissibleCoarseState C X := fun h =>
      adm (isAdmissibleOn_of_shapeEquivalent (hsh' x) (hHx x).symm h)
    have ht : admissibilityIndicator x.1.1 (⟨Y, x.1.2⟩ : CoarseState R n) X = 0 := by
      show (if (Q x.1.2).IsAdmissibleCoarseState (hotNeighbourhoodOn R X x.1.1) X then (1 : ℝ) else 0) = 0
      rw [hCx x, if_neg hna]
    simp only [coarseFactor, ht, zero_mul]
  have hadm (x : S (t, C, H)) : (Q x.1.2).IsAdmissibleCoarseState C X :=
    isAdmissibleOn_of_shapeEquivalent (hsh x) (hHx x) adm
  let A : Finset (TorusSite (n * R.params.side)) := (Q p₀.2).labelSet
  have hA (x : S (t, C, H)) : (Q x.1.2).labelSet = A := labelSet_eq (hsh' x)
  let g : S (t, C, H) → A → R.labels.Ω := fun x z => (Q x.1.2).labeling ⟨z, (hA x).ge z.2⟩
  have hgm : Measurable g := measurable_pi_iff.mpr fun z => by
    refine (inrEmbedding (β := Unit)).measurable_comp_iff.mp ?_
    convert ((measurable_labelAt (R := R) Z z.1).comp hrs).comp hx2 using 1
    exact funext fun x => (labelAt_eq_inr_labeling (Q x.1.2) ⟨z, (hA x).ge z.2⟩).symm
  have hst : Measurable fun x : S (t, C, H) => (Q x.1.2).storedField := hstored.comp hx2
  have hlev : Measurable fun x : S (t, C, H) =>
      ∏ Xc ∈ chainComponents R.range A, R.clusterFactor (n * R.params.side) (Q x.1.2).storedField A (g x) Xc := by
    refine Finset.measurable_fun_prod _ fun Xc _ => ?_
    exact ((hrow.borel (n * R.params.side) hblock A).2.1 Xc).comp (hst.prodMk hgm)
  have hlev' (x : S (t, C, H)) : clusterFactorProduct (⟨Y, x.1.2⟩ : CoarseState R n) X = ∏ Xc ∈
    chainComponents R.range A, R.clusterFactor (n * R.params.side) (Q x.1.2).storedField A (g x) Xc :=
    prod_chainComponents_congr (fun W B l Xc => R.clusterFactor (n * R.params.side) W B l Xc) R.range _ (hA x) _
  let Mb : Finset (TorusBond (n * R.params.side)) := markedBonds R C ∩ bondsOverBlocks R.params.side (Q p₀.2).markedZone
  let Bd : Finset (TorusBond (n * R.params.side)) := (Q p₀.2).storedBadBonds
  have hmk (b) (hb : b ∈ Mb) : Measurable fun x : S (t, C, H) => bondMark R x.1.1 (Q x.1.2).storedField b := by
    obtain ⟨hb1, hb2⟩ := Finset.mem_inter.mp hb
    have hbc : b ∈ chartBonds R.params.side n := (Finset.mem_filter.mp hb1).1
    have hbC : parentBlock R.params.side b.1 ∉ C := (Finset.mem_filter.mp hb1).2
    have hbz : parentBlock R.params.side b.1 ∈ (Q p₀.2).markedZone := (Finset.mem_filter.mp hb2).2.1
    refine ChartMarkMeasurability.measurable_bondMark hcut hCC hx1 hst b
      (CoarseMeasurability.measurableQuaternion_of_continuousOn
        (hFC R.params _ _ _ _ _ _ hfit hch hσ R.depth R.frameReach n hm hn64 b hbc _ hm2 hsm) hx1 ?_)
    intro x z μ ν hlt hbox; by_contra! hs
    apply hbC; rw [← hCx x]
    refine mem_hotNeighbourhoodOn hfit hLn hlt hs (fun w hw => ?_)
      ((hbox _ (base_mem_plaquetteVertices _ μ ν)).trans (by omega))
    rw [(hadm x).eq_thickening, markedZone_eq (hsh' x)]; refine (mem_thickening _ _ _).mpr ⟨_, hbz, ?_⟩
    rw [TorusFields.supDist_comm]; exact hbox w hw
  have hmark := ChartMarkMeasurability.measurable_product_of_marks Mb Bd
    (fun x : S (t, C, H) => bondMark R x.1.1 (Q x.1.2).storedField) hmk
  have hmark' (x : S (t, C, H)) : markFactorProduct x.1.1 (⟨Y, x.1.2⟩ : CoarseState R n) X = ∏ b ∈ Mb,
      if b ∈ Bd then 1 - bondMark R x.1.1 (Q x.1.2).storedField b
      else bondMark R x.1.1 (Q x.1.2).storedField b := by
    show (∏ b ∈ markedBonds R (hotNeighbourhoodOn R X x.1.1) ∩ bondsOverBlocks R.params.side (Q x.1.2).markedZone,
      if b ∈ (Q x.1.2).storedBadBonds then 1 - bondMark R x.1.1 (Q x.1.2).storedField b
      else bondMark R x.1.1 (Q x.1.2).storedField b) = _
    rw [hCx x, markedZone_eq (hsh' x), storedBadBonds_eq (hsh' x)]
  have hbase (x : S (t, C, H)) : baseFactorProduct (⟨Y, x.1.2⟩ : CoarseState R n) X =
    baseFactorProduct (⟨Y, p₀.2⟩ : CoarseState R n) X := storedBaseWeight_congr (hsh' x) (hHx x).symm
  convert (hlev.mul hmark).mul (measurable_const (a := baseFactorProduct (⟨Y, p₀.2⟩ : CoarseState R n) X))
    using 2 with x
  have ht : admissibilityIndicator x.1.1 (⟨Y, x.1.2⟩ : CoarseState R n) X = 1 := by
    show (if (Q x.1.2).IsAdmissibleCoarseState (hotNeighbourhoodOn R X x.1.1) X then (1 : ℝ) else 0) = 1
    rw [hCx x, if_pos (hadm x)]
  rw [hval, coarseFactor, ht, one_mul, hlev' x, hmark' x, hbase x]; rfl
end YangMills.Construction
