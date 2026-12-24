import YangMills.Polymers.Contours.WeightOfTheGasIsBorelProof
import YangMills.Polymers.Contours.AdmissionReadsVOnItsHullProof
open scoped Classical
noncomputable section
namespace YangMills.Construction
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Quaternion ENNReal
open MeasureTheory
open BlockAverages LumpContours ColdStepAtMirrorFrames Dobrushin StepSettings StepGas StepCosts TorusFields
  TorusLumps MarkedIntegrals RenormalizationStepParameters
namespace ClusterExpansionOfAStep
namespace ColdGasIdentity
variable {R : StepSetup} {n : ℕ} [NeZero n]
-- Cold
variable (R)
theorem unlabelled_empty (Yt : Finset (TorusSite (n * R.params.side))) :
    (emptyCoarseState R (n := n)).unlabelled Yt = Yt := by
  simp [CoarseState.unlabelled, labelAt_empty]
theorem fillLabels_empty {Yt : Finset (TorusSite (n * R.params.side))}
    (ν : (emptyCoarseState R (n := n)).unlabelled Yt → R.labels.Ω) (z : Yt) :
    (emptyCoarseState R (n := n)).fillLabels Yt ν z = ν ⟨z.1, (unlabelled_empty R Yt).symm ▸ z.2⟩ := by
  exact fillLabels_of_mem_unlabelled (emptyCoarseState R) Yt ν z z.2 ((unlabelled_empty R Yt).symm ▸ z.2)
def unitFunctional (n : ℕ) : CaseFunctional R n := fun _ _ _ _ _ => 1
theorem caseIntegrand_functional (V : TorusField n) (F : CaseFunctional R n) (bad : Finset
    (TorusBond (n * R.params.side))) (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n)
    (W : TorusField (n * R.params.side)) (ν : (coldCaseGround R V).state.unlabelled Yt → R.labels.Ω) :
    (coldCaseGround R V).caseIntegrand F bad Yt b W ν = (fun ωt : Yt → R.labels.Ω =>
    F W Yt ωt bad b * configurationWeight R ∅ V bad Yt b W ωt) ((emptyCoarseState R).fillLabels Yt ν) := by
  simp only [GasGround.caseIntegrand, coldCaseGround, fieldWithStoredLinks_empty, coarseStateOf_empty,
    eq_self, and_true, configurationWeight, mul_ite, mul_zero]
theorem caseIntegral_functional (V : TorusField n) (F : CaseFunctional R n) (bad : Finset
    (TorusBond (n * R.params.side))) (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n) :
    (coldCaseGround R V).caseIntegral F bad Yt b = ∫⁻ W, ∫⁻ ωt : Yt → R.labels.Ω, F W Yt ωt bad b *
    configurationWeight R ∅ V bad Yt b W ωt ∂(Measure.pi fun _ => R.labels.μ) ∂(fieldHaar (n * R.params.side)) := by
  refine lintegral_congr fun W => ?_; simp only [caseIntegrand_functional]
  refine lintegral_pi_congr_finset R.labels.μ (unlabelled_empty R Yt) _ _ fun ν ω h => ?_
  have he : (emptyCoarseState R).fillLabels Yt ν = ω :=
    funext fun z => (fillLabels_empty R ν z).trans (h z.1 ((unlabelled_empty R Yt).symm ▸ z.2) z.2)
  rw [he]
theorem caseAvoids_coldCase_iff (V : TorusField n) (A : Finset (TorusSite n))
    (bad : Finset (TorusBond (n * R.params.side))) (Yt : Finset (TorusSite (n * R.params.side))) :
    (coldCaseGround R V).CaseAvoids A bad Yt ↔
      (∀ c ∈ bad, parentBlock R.params.side c.1 ∉ A) ∧ Disjoint Yt (sitesInBlocks R.params.side A) := by
  unfold GasGround.CaseAvoids
  simp only [recordedBad_coldCase, recordedSites_coldCase, Finset.notMem_empty, not_false_eq_true, forall_const]
  refine and_congr Iff.rfl ?_; rw [Finset.disjoint_left]
  refine forall₂_congr fun z _ => ?_; unfold sitesInBlocks; simp
theorem averagedKernel_eq_sum (W : TorusField (n * R.params.side)) (V : TorusField n) :
    averagedKernel R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 W)
    (readAtLevel (stepBlockFrame R.params.side n) 1 V) = ∑ b : BaseChoice R.params.side n, baseLaw
    (R := R) W b * ∏ c : (stepBlockFrame R.params.side n).Cell × Fin 4, bondKernel R.params R.coupling
    (readAtLevel (stepBlockFrame R.params.side n) 0 W) (readAtLevel (stepBlockFrame R.params.side n) 1 V) b c := by
  simp only [averagedKernel, baseLaw, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
variable {R}
theorem markedBonds_empty : markedBonds R (∅ : Finset (TorusSite n)) = chartBonds R.params.side n := by
  unfold markedBonds; simp
end ColdGasIdentity

open ColdGasIdentity
namespace GasAtStep
variable {R : StepSetup} {n : ℕ} [NeZero n]
structure CutoffData (R : StepSetup) : Prop where
  isCutoff : IsCutoff R.ballRadius R.barrierFn
  hasExpansions : R.HasExpansions
theorem bondMark_mem (hR : CutoffData R) (V : TorusField n) (W : TorusField (n * R.params.side))
    (b : TorusBond (n * R.params.side)) : 0 ≤ bondMark R V W b ∧ bondMark R V W b ≤ 1 :=
  hR.isCutoff.cutoffFactor_nonneg_le_one (norm_nonneg _)
theorem weightedKernel_nonneg (W : TorusField (n * R.params.side)) (V : TorusField n)
    (b : BaseChoice R.params.side n) : 0 ≤ baseLaw (R := R) W b * ∏ c : (stepBlockFrame R.params.side n).Cell × Fin 4,
    bondKernel R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 W)
    (readAtLevel (stepBlockFrame R.params.side n) 1 V) b c := mul_nonneg (SmoothOffHull.baseLaw_nonneg_of_field
    (R := R) W b) (Finset.prod_nonneg fun c _ => (bondKernel_pos_log R.params R.coupling n _ _ b c).1.le)
theorem averagedKernel_nonneg (W : TorusField (n * R.params.side)) (V : TorusField n) :
    0 ≤ averagedKernel R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 W)
      (readAtLevel (stepBlockFrame R.params.side n) 1 V) := by
  rw [averagedKernel_eq_sum R]; exact Finset.sum_nonneg fun b _ => weightedKernel_nonneg (R := R) W V b
def avoidingHullSum (R : StepSetup) (A : Finset (TorusSite n)) (W : TorusField (n * R.params.side)) :
    ℝ≥0∞ := ∑ Y ∈ Finset.univ.filter (fun Y : Finset (TorusSite (n * R.params.side)) =>
    IsHullState R.params R.range W Y ∧ Disjoint Y (sitesInBlocks R.params.side A)),
    ∫⁻ ω, ENNReal.ofReal (R.labelWeight (n * R.params.side) W Y ω) ∂(Measure.pi fun _ : Y => R.labels.μ)
/- Sum over all fine configurations avoiding a fixed set of blocks. Taking the set
empty gives the full kernel image, and taking the core empty gives the marked integral. -/
theorem sum_configurationWeights_avoiding (hR : CutoffData R)
    (hside : IsBlockTorusSide R.params (n * R.params.side)) (C A : Finset (TorusSite n)) (V : TorusField n)
    (W : TorusField (n * R.params.side)) :
    ∑ bad ∈ (markedBonds R C).powerset.filter (fun bad => ∀ c ∈ bad, parentBlock R.params.side c.1 ∉ A),
      ∑ Y ∈ Finset.univ.filter (fun Y => Disjoint Y (sitesInBlocks R.params.side A)), ∑ b : BaseChoice R.params.side n,
      ∫⁻ ω : Y → R.labels.Ω, configurationWeight R C V bad Y b W ω ∂(Measure.pi fun _ => R.labels.μ) =
    avoidingHullSum R A W * ENNReal.ofReal (averagedKernel R.params R.coupling
        (readAtLevel (stepBlockFrame R.params.side n) 0 W) (readAtLevel (stepBlockFrame R.params.side n) 1 V)) *
      ENNReal.ofReal (∏ b ∈ (markedBonds R C).filter (fun b => parentBlock R.params.side b.1 ∈ A), bondMark R V W b) := by
  set S := Finset.univ.filter (fun Y => Disjoint Y (sitesInBlocks R.params.side A))
  have hmark : ∑ bad ∈ (markedBonds R C).powerset.filter (fun bad => ∀ c ∈ bad, parentBlock R.params.side c.1 ∉ A),
      ENNReal.ofReal (markProduct R C V W bad) =
      ENNReal.ofReal (∏ b ∈ (markedBonds R C).filter (fun b => parentBlock R.params.side b.1 ∈ A), bondMark R V W b) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun bad _ => R.markProduct_nonneg_of_cutoff hR.isCutoff C V W bad,
      Finset.sum_filter]
    apply congrArg ENNReal.ofReal
    refine Eq.trans ?_ (sum_powerset_avoiding_eq_prod (markedBonds R C)
      (fun b => parentBlock R.params.side b.1 ∈ A) (bondMark R V W))
    refine Finset.sum_congr rfl fun bad _ => ?_
    split <;> rfl
  have hK (b : BaseChoice R.params.side n) (_ : b ∈ Finset.univ) := weightedKernel_nonneg (R := R) W V b
  have hs : S.filter (IsHullState R.params R.range W) = Finset.univ.filter
      (fun Y => IsHullState R.params R.range W Y ∧ Disjoint Y (sitesInBlocks R.params.side A)) := by
    ext Y; simp [S, and_comm]
  -- Expand the three factors in the same order as the configuration sum.
  rw [← hmark, Finset.mul_sum]; refine Finset.sum_congr rfl fun bad _ => ?_
  conv_rhs =>
    unfold avoidingHullSum; rw [← hs, Finset.sum_filter, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Yt _ => ?_
  rw [averagedKernel_eq_sum R, ENNReal.ofReal_sum_of_nonneg hK, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_; by_cases hh : IsHullState R.params R.range W Yt
  · simp only [configurationWeight, if_pos hh]
    have hnn (ωt) : 0 ≤ R.labelWeight (n * R.params.side) W Yt ωt := hR.hasExpansions.2.nonneg _ hside W Yt ωt hh
    have hκ := weightedKernel_nonneg (R := R) W V b
    rw [mul_assoc, ← ENNReal.ofReal_mul hκ, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ωt => ?_
    rw [← ENNReal.ofReal_mul (hnn ωt)]; simp only [stepWeight, mul_assoc]
  · simp only [configurationWeight, if_neg hh, lintegral_zero, zero_mul]
theorem configurationWeights_avoiding (hKb : BondKernelBorel) (hR : CutoffData R)
    (hside : IsBlockTorusSide R.params (n * R.params.side)) (C A : Finset (TorusSite n)) (V : TorusField n) :
    ∑ bad ∈ (markedBonds R C).powerset.filter (fun bad => ∀ c ∈ bad, parentBlock R.params.side c.1 ∉ A),
      ∑ Y ∈ Finset.univ.filter (fun Y => Disjoint Y (sitesInBlocks R.params.side A)), ∑ b : BaseChoice R.params.side n,
      ∫⁻ W, ∫⁻ ω : Y → R.labels.Ω, configurationWeight R C V bad Y b W ω ∂(Measure.pi fun _ => R.labels.μ)
        ∂(fieldHaar (n * R.params.side)) =
    ∫⁻ W, avoidingHullSum R A W * ENNReal.ofReal (averagedKernel R.params R.coupling
        (readAtLevel (stepBlockFrame R.params.side n) 0 W) (readAtLevel (stepBlockFrame R.params.side n) 1 V)) *
      ENNReal.ofReal (∏ b ∈ (markedBonds R C).filter (fun b => parentBlock R.params.side b.1 ∈ A), bondMark R V W b)
        ∂fieldHaar (n * R.params.side) := by
  have hw := configurationWeight_measurable_of_cutoff hKb hR.hasExpansions hR.isCutoff hside C V
  have hm (bad Y b) := (hw bad Y b).lintegral_prod_right' (ν := Measure.pi fun _ : Y => R.labels.μ)
  set S := Finset.univ.filter (fun Y => Disjoint Y (sitesInBlocks R.params.side A))
  have h3 := fun bad Y =>
    (lintegral_finsetSum (μ := fieldHaar (n * R.params.side)) Finset.univ fun b _ => hm bad Y b).symm
  have h2 := fun bad =>
    (lintegral_finsetSum (μ := fieldHaar (n * R.params.side)) S fun Y _ =>
      Finset.measurable_sum Finset.univ fun b _ => hm bad Y b).symm
  simp_rw [h3, h2]
  rw [← lintegral_finsetSum _ fun bad _ =>
    Finset.measurable_sum S fun Y _ => Finset.measurable_sum _ fun b _ => hm bad Y b]
  exact lintegral_congr fun W => sum_configurationWeights_avoiding hR hside C A V W
theorem avoidingHullSum_ne_top (hR : CutoffData R) (hside : IsBlockTorusSide R.params (n * R.params.side))
    (A : Finset (TorusSite n)) (W : TorusField (n * R.params.side)) : avoidingHullSum R A W ≠ ⊤ := by
  have hle : avoidingHullSum R A W ≤ ENNReal.ofReal (R.functional (n * R.params.side) W) := by
    rw [← hR.hasExpansions.2.sum (n * R.params.side) hside W]
    refine Finset.sum_le_sum_of_subset fun Y hY => ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hY).2.1⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
theorem measurable_avoidingHullSum (hR : CutoffData R) (hside : IsBlockTorusSide R.params (n * R.params.side))
    (A : Finset (TorusSite n)) : Measurable (avoidingHullSum R A) := by
  have e : avoidingHullSum R A = fun W =>
      ∑ Y ∈ Finset.univ.filter (fun Y => Disjoint Y (sitesInBlocks R.params.side A)),
        ∫⁻ ω, ENNReal.ofReal (if IsHullState R.params R.range W Y then
          R.labelWeight (n * R.params.side) W Y ω else 0) ∂(Measure.pi fun _ : Y => R.labels.μ) := by
    funext W; simp only [avoidingHullSum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases h : IsHullState R.params R.range W Y <;> simp [h]
  rw [e]; exact Finset.measurable_sum _ fun Y _ => (ENNReal.measurable_ofReal.comp
    ((hR.hasExpansions.2.borel (n * R.params.side) hside Y).1)).lintegral_prod_right'
theorem markedIntegral_eq_caseMass (hKb : BondKernelBorel) (hR : CutoffData R)
    (hside : IsBlockTorusSide R.params (n * R.params.side)) (A : Finset (TorusSite n)) (V : TorusField n) :
    R.markedIntegral A V = ((coldCaseGround R V).caseMass A (unitFunctional R n)).toReal := by
  have hsum := configurationWeights_avoiding hKb hR hside ∅ A V; simp only [Finset.sum_filter] at hsum
  simp only [GasGround.caseMass, caseIntegral_functional, unitFunctional, one_mul, caseAvoids_coldCase_iff, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [show (coldCaseGround R V).cut = ∅ from rfl, hsum, markedBonds_empty]
  unfold StepSetup.markedIntegral; rw [integral_eq_lintegral_of_nonneg_ae]
  · congr 1; refine lintegral_congr fun W => ?_
    have he : R.avoidingPart A W = (avoidingHullSum R A W).toReal := rfl
    unfold chartBondsInBlocks StepSetup.bondMark
    rw [he, ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (averagedKernel_nonneg W V)),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (avoidingHullSum_ne_top hR hside A W)] <;> rfl
  · exact Filter.Eventually.of_forall fun W =>
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (averagedKernel_nonneg W V))
        (Finset.prod_nonneg fun b _ => (bondMark_mem hR V W b).1)
  · refine Measurable.aestronglyMeasurable (Measurable.mul ?_ ?_)
    · refine (measurable_avoidingHullSum hR hside A).ennreal_toReal.mul ?_
      simpa only [Function.comp_def, fineLevelField, coarseLevelField] using! (hKb.average R.params R.coupling n).comp
        (measurable_prodMk_right : Measurable fun W : TorusField (n * R.params.side) => (W, V))
    · exact Finset.measurable_prod _ fun b _ => ChartMarkMeasurability.measurable_bondMark_fixed hR.isCutoff
        StepCosts.chartCoordMeasurable_holds V b
end GasAtStep
open GasAtStep in
theorem markedIntegral_eq_partition (hM : GroundGasPartition)
    (hC : GasColumnsSmall) (hKb : BondKernelBorel) : MarkedIntegralEqPartitionOfCouplingLe := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hC hM) ?_
  rintro T hT ⟨⟨y₂, hC⟩, ⟨y₁, hM⟩⟩; refine ⟨max y₁ y₂, fun y hy R hR hx1 n _ hn V hV => ?_⟩
  obtain ⟨b₁, b₂⟩ := max_le_iff.mp hy
  have hbase : CutoffData R := ⟨hR.cutoff_at_ball hT, hR.isStep.1⟩
  have hn' : R.params.n₀ ≤ n := hR.n₀_eq ▸ hn
  have hV' : IsCold (9 / 8 * R.params.threshold) V := hR.threshold_eq ▸ hV
  have hside : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn'
  have hG : (coldCaseGround R V).IsCanonicalGround := Or.inl ⟨hn', hV', rfl, rfl, rfl⟩
  obtain ⟨-, hcold, -, -, hpart⟩ := hM y b₁ R hR hx1 n _ hG
  have hpos (A) : (coldCaseGround R V).partitionFunction A ≠ 0 ∧ (coldCaseGround R V).partitionFunction A ≠ ⊤ := by
    obtain ⟨hw', hs⟩ := hC y b₂ R hR hx1 n (coldCaseGround R V) hG (fun j => j.1.Touches A)
    exact partitionFunction_ne_zero_ne_top _ A hs.isProbabilityMeasure
  have hD := hR.functional_trivial_pos hT hside.coarse_floor
  have hZ (A) : R.markedIntegral A V = R.functional (n * R.params.side) (trivialField (n * R.params.side)) *
        ((coldCaseGround R V).partitionFunction A).toReal := by
    rw [markedIntegral_eq_caseMass hKb hbase hside A V]; unfold unitFunctional; rw [hpart A]
    have e1 : ∏ X ∈ chainComponents R.nextRange (coldCaseGround R V).state.1,
        coarseFactor (coldCaseGround R V).coarse (coldCaseGround R V).state X = 1 := by
      simp [coldCaseGround, emptyCoarseState, chainComponents]
    rw [e1, ENNReal.ofReal_one, mul_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le]
  refine ⟨hZ, fun Y => ?_⟩
  have hP (A) : 0 < ((coldCaseGround R V).partitionFunction A).toReal := ENNReal.toReal_pos (hpos A).1 (hpos A).2
  show _ = R.blockDensity n Y V; rw [StepSetup.blockDensity, dif_neg (NeZero.ne n)]
  unfold GasGround.blockDensity StepSetup.blockDensityAt
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  show Real.log ((coldCaseGround R V).xi _) - Real.log ((coldCaseGround R V).xi _) =
    Real.log (R.markedIntegral _ V) - Real.log (R.markedIntegral _ V)
  unfold GasGround.xi
  rw [hZ, hZ, Real.log_div (hP _).ne' hcold.ne', Real.log_div (hP _).ne' hcold.ne',
    Real.log_mul hD.ne' (hP _).ne', Real.log_mul hD.ne' (hP _).ne']
  ring

theorem configurationWeightsSum_holds (himg : KernelImageIsDensity)
    (hKb : BondKernelBorel) : ConfigurationWeightsSum := by
  intro R hR n _ hn C V
  have hside : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn
  have harr := himg R.params hR.admissible R.depth R.coupling R.functional hR.coupling_pos
    hR.range_ge_base (expansion_of_wellPosed hR) n hn
  have hD := (hR.functional_spec (n * R.params.side) hside.coarse_floor).2.1
  have hsum := GasAtStep.configurationWeights_avoiding hKb ⟨hR.isCutoff, hR.hasExpansions⟩ hside C ∅ V
  simp [sitesInBlocks] at hsum
  rw [hsum, kernelImage, dif_neg (NeZero.ne n), ofReal_integral_eq_lintegral_ofReal (harr.1 V)
    (Filter.Eventually.of_forall fun W => mul_nonneg (hD W) (GasAtStep.averagedKernel_nonneg W V))]
  refine lintegral_congr fun W => ?_; rw [ENNReal.ofReal_mul (hD W), ← hR.hasExpansions.2.sum _ hside W]
  simp [GasAtStep.avoidingHullSum, sitesInBlocks, StepSetup.range]
end ClusterExpansionOfAStep
end YangMills.Construction
end
