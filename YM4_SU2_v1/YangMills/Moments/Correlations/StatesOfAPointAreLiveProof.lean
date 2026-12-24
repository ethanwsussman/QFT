import YangMills.Moments.Correlations.CompletedFormAcrossAStepProof
import YangMills.Moments.Correlations.CoordinatesOfTheGaussianChainProof
set_option linter.unusedSectionVars false
open MeasureTheory
namespace YangMills.Construction.MomentLaw
theorem liveStatesStatement_holds (hDen : StageDensity.stageStateDensityStatement)
    (hLaw : WeightedResponses.ChainIsProbabilityLaw) : liveStatesStatement := by
  unfold liveStatesStatement ForAllPoints
  refine ForAllParameters.mono_on
    (ForAllParameters.of_admissible (P := StageDensity.stageStateDensityAt) hDen) fun Λ cond HD => ?_
  have hFit : Λ.stepParams.Admissible := cond.table.fits _ cond.floor
  refine ⟨fun _ => 0, 1, Λ.floor, one_pos, le_rfl, fun S u hu n _ hb => ?_⟩
  have hOnParameters := S.towerAtCutoffOfPoint hu
  have hZ := (hLaw Λ.stepParams hFit hFit.depth_lt S.β (fun _ => 0) u n).1
  exact CellWindows.ae_live_of_stage_density S.tower S.β u n hb (hOnParameters.onFamily u le_rfl).isStep.1.2
    (ResponseInTheExpansion.stageStates_measurable Λ.stepParams hFit S.tower u n) hZ
    (fun G hG => HD S.tower S.β u n hOnParameters S.marksMeasurable hb G hG)

open ProbabilityTheory
attribute [local instance] TreeGaugeSubspace.levelBondFintype
section
open CompletedForms TorusFields TorusPaths WeightedResponses LevelTestFunctions TorusLumps TestFunctions
open ChainDownward (levelPair_truncateTop levelPair_extendChain chainDefect_extendChain truncateTop_self measurable_truncateTop measurable_extendChain)
namespace LevelCumulantProof
section
variable {L : ℕ} [NeZero L]
-- Measurability
private theorem measurable_cumulativeScores (a : ℝ) (τ l : ℕ) (w : ∀ m : ℕ, PlaquetteWeight m) :
    ∀ (j n : ℕ) [NeZero n], Measurable (cumulativeScores (L := L) a τ l w j n)
  | 0, _, _ => measurable_const
  | j + 1, n, _ => by
    show Measurable fun Z => cumulativeScores (L := L) a τ l w j (n * L) (chainLower Z) + _
    refine ((measurable_cumulativeScores a τ l w j (n * L)).comp (measurable_chainLower j n)).add ?_
    split_ifs
    · refine (Finset.measurable_fun_sum _ fun c _ => ?_).const_mul _
      refine Measurable.const_mul (((Finset.measurable_fun_sum _ fun e _ => ?_).const_mul _).sub_const _) _
      exact (TreeGaugeSubspace.chainDefectLinear j n e c).continuous_of_finiteDimensional.measurable.pow_const 2
    · exact measurable_const
-- Scores
private theorem cumulativeScores_descend (a : ℝ) (τ : ℕ) (w : ∀ m : ℕ, PlaquetteWeight m) : ∀ (d n : ℕ) [NeZero n] (X : LevelChain L (τ + d) n),
    cumulativeScores a τ 0 w (τ + d) n X = cumulativeScores a τ 0 w τ (fineSide L d n) (chainDescend τ d n X) := fun d => by
  induction d with
  | zero => intro n _ X; rfl
  | succ d ih =>
    intro n _ X; have h : ¬ 0 + (τ + d) + 1 ≤ τ := by omega
    show cumulativeScores a τ 0 w ((τ + d) + 1) n X = _
    simpa only [cumulativeScores, if_neg h, add_zero] using! ih (n * L) (chainLower X)
end
section AtAPoint
variable {Λ : MomentParameters} (S : MomentPoint Λ)
private theorem add_add_of {a b c d x y : ℝ} (h : a + b = c + d) (hx : x = y) : a + (b + x) = (c + y) + d := by
  rw [← add_assoc, h, hx, add_right_comm]
private theorem completedForm_extendChain (l : ℕ) (hl : l + 1 ≤ S.lastSeparated) (i : Fin Λ.k) :
    ∀ (j n : ℕ) [NeZero n] (Z : LevelChain Λ.stepParams.side j n)
    (η : StepFluctuation Λ.stepParams.side l (fineSide Λ.stepParams.side j n)),
    S.completedForm l (j + 1) n i (extendChain Λ.stepParams.coupling Λ.table.ρA l j n Z η) =
      cumulativeScores Λ.stepParams.coupling S.lastSeparated (l + 1) (S.weight i) j n Z +
        S.levelStepValue l (fineSide Λ.stepParams.side j n) i (chainBottom j n Z) (descendForm Λ l _ (chainBottom j n Z) η) := fun j => by
  induction j with
  | zero =>
    intro n _ Z η; have h : l + 0 + 1 ≤ S.lastSeparated := hl
    simp only [MomentPoint.completedForm, cumulativeScores, if_pos h, zero_add]; rfl
  | succ j ih =>
    intro n _ Z η; have hidx : l + (j + 1) + 1 = l + 1 + j + 1 := by omega
    have h := ih (n * Λ.stepParams.side) (chainLower Z) η; simp only [MomentPoint.completedForm] at h ⊢
    conv_lhs => rw [cumulativeScores]
    conv_rhs => rw [cumulativeScores]
    refine add_add_of h ?_; simp only [chainDefect_extendChain]; rw [hidx]
end AtAPoint
section StepAtAPoint
variable {Λ : MomentParameters} (S : MomentPoint Λ)
private theorem measurable_completedForm (l j n : ℕ) [NeZero n] (i : Fin Λ.k) : Measurable (S.completedForm l j n i) :=
  ((colourEval_measurable _ (measurable_chainBottom j n) (measurable_chainBottom j n)).const_mul _).add
    (measurable_cumulativeScores _ _ _ _ _ _)
private theorem measurable_levelStepGradient {Ω : Type} [MeasurableSpace Ω] (l m : ℕ) [NeZero m] (i : Fin Λ.k)
    {F : Ω → ColourForm m} {G : Ω → ColourForm (m * Λ.stepParams.side)} (hF : Measurable F) (hG : Measurable G)
    (b : Fin 3 × ChartBondIndex Λ.stepParams.side l m) :
    Measurable fun ω => S.levelStepGradient l m i (F ω) (G ω) b := by
  refine Measurable.sub (((colourEval_measurable _ hG measurable_const).add (colourEval_measurable _ measurable_const hG)).const_mul _) ?_
  refine (Finset.measurable_fun_sum _ fun c _ => (Finset.measurable_fun_sum _ fun e _ => ?_).const_mul _).const_mul _
  refine Measurable.mul_const (((measurable_pi_apply c).comp ((measurable_pi_apply e).comp hF)).sub ?_) _
  exact (contourLin (L := Λ.stepParams.side) c).continuous_of_finiteDimensional.measurable.comp
    ((measurable_pi_apply e).comp hG)
open FiniteProductMoments
private theorem cumulant_step_bound (hk : 2 ≤ Λ.k)
    (s n : ℕ) [NeZero n] (μ : Measure (LevelChain Λ.stepParams.side s n)) [IsProbabilityMeasure μ]
    (j l : ℕ) (hj : j + 1 ≤ s) (hlt : l < S.lastSeparated)
    (hPSD : (fluctuationCov Λ.stepParams.coupling Λ.stepParams.side 1 (l) (fineSide Λ.stepParams.side j n)).PosSemidef)
    (hbuilt : μ.map (truncateTop (j + 1) s n hj) = ((μ.map (truncateTop j s n (Nat.le_of_succ_le hj))).prod
          (fluctuationGaussian Λ.stepParams.coupling Λ.stepParams.side 1 (l) (fineSide Λ.stepParams.side j n))).map
          fun w => extendChain Λ.stepParams.coupling Λ.table.ρA (l) j n w.1 w.2)
    (hX2 : IsQuadraticStep S l (fineSide Λ.stepParams.side j n)) (A ε : ℝ) (hA : 1 ≤ A)
    (hM₁ : ∀ i : Fin Λ.k, HasLpBound μ Λ.k (fun X => S.completedForm l (j + 1) n i (truncateTop (j + 1) s n hj X)) A)
    (w : Fin Λ.k → Fin 3 × ChartBondIndex Λ.stepParams.side l (fineSide Λ.stepParams.side j n) → ℝ)
    (hv : ∀ i b, HasLpBound μ Λ.k (fun X => S.levelStepGradient l (fineSide Λ.stepParams.side j n) i
      (levelPair j s n hj X).1 (levelPair j s n hj X).2 b) (w i b))
    (hε : ∀ i i', i ≠ i' → ∑ b, ∑ b', w i b *
            |fluctuationCov Λ.stepParams.coupling Λ.stepParams.side 1 (l) (fineSide Λ.stepParams.side j n) b b'| * w i' b' ≤ ε) :
    |jointCumulant (μ.map (truncateTop (j + 1) s n hj)) (fun i => S.completedForm (l) (j + 1) n i) -
      jointCumulant (μ.map (truncateTop j s n (Nat.le_of_succ_le hj))) (fun i => S.completedForm (l + 1) j n i)| ≤
      GaussianStepCumulant.gaussianStepConstant Λ.k * A ^ Λ.k * ε := by
  have hmt1 := measurable_truncateTop (L := Λ.stepParams.side) (j + 1) s n hj
  unfold IsQuadraticStep at hX2; choose Sm lin c₀ hsym hval using hX2
  set ρ := μ.map (truncateTop j s n (Nat.le_of_succ_le hj))
  unfold fluctuationGaussian at hbuilt
  have hgm := measurable_extendChain (L := Λ.stepParams.side) Λ.stepParams.coupling Λ.table.ρA l j n
  have hlt' : l + 1 ≤ S.lastSeparated := hlt
  have hΦ : ∀ i (x : LevelChain Λ.stepParams.side j n × StepFluctuation Λ.stepParams.side l (fineSide Λ.stepParams.side j n)),
      S.completedForm l (j + 1) n i (extendChain Λ.stepParams.coupling Λ.table.ρA l j n x.1 x.2) =
        gaussianStepQuadratic (Sm i) (S.completedForm (l + 1) j n i) (fun Z b => lin i (chainBottom j n Z) b) (c₀ i) x := fun i x => by
    rw [completedForm_extendChain S l hlt' i j n x.1 x.2, (hval i (chainBottom j n x.1) x.2).1]
    simp only [gaussianStepQuadratic, MomentPoint.completedForm]; ring
  have tr (f : LevelChain Λ.stepParams.side (j + 1) n → ℝ) (hf : Measurable f) {B : ℝ}
      (hm : HasLpBound μ Λ.k (fun X => f (truncateTop (j + 1) s n hj X)) B) : HasLpBound (ρ.prod (multivariateGaussian 0
        (fluctuationCov Λ.stepParams.coupling Λ.stepParams.side 1 l (fineSide Λ.stepParams.side j n)))) Λ.k
        (fun x => f (extendChain Λ.stepParams.coupling Λ.table.ρA l j n x.1 x.2)) B := by
    refine (HasLpBound.map_iff (g := f) hf.aestronglyMeasurable hgm.aemeasurable).mp ?_
    rw [← hbuilt]; exact (HasLpBound.map_iff (g := f) hf.aestronglyMeasurable hmt1.aemeasurable).mpr hm
  rw [hbuilt, SharedProofs.jointCumulant_map hgm (fun i => measurable_completedForm S _ _ _ i)]; simp only [hΦ]
  refine GaussianStepCumulant.abs_jointCumulant_sub_le hk ρ
    (fluctuationCov Λ.stepParams.coupling Λ.stepParams.side 1 l (fineSide Λ.stepParams.side j n)) Sm
    (fun i => S.completedForm (l + 1) j n i) (fun i Z b => lin i (chainBottom j n Z) b)
    c₀ w A ε hPSD hsym hA (fun i b => (hv i b).1) ?_ ?_ hε
  · intro i; simpa only [hΦ] using! tr _ (measurable_completedForm S l (j + 1) n i) (hM₁ i)
  · intro i b; have hp := measurable_levelPair (L := Λ.stepParams.side) j (j + 1) n le_rfl
    have hm := measurable_levelStepGradient S l (fineSide Λ.stepParams.side j n) i
      (measurable_fst.comp hp) (measurable_snd.comp hp) b
    have h := tr _ hm (B := w i b)
    simp only [Function.comp_apply, levelPair_truncateTop, levelPair_extendChain] at h
    exact (h (hv i b)).congr_le (fun z => ((hval i (chainBottom j n z.1) z.2).2 b).symm) le_rfl
end StepAtAPoint
end LevelCumulantProof
open LevelCumulantProof in
theorem levelCumulantApprox (h₂ : chainBuiltDownwardStatement) (h₃ : CompletedForms.completedFormAcrossStepStatement)
    (h₅ : completedFormEstimatesStatement) : levelCumulantApproxStatement := by
  unfold levelCumulantApproxStatement ForAllPoints
  refine forAllParameters_iff.mpr ?_
  filter_upwards [eventually_momentConditions, forAllParameters_iff.mp (forAllParameters_of_holdsOnParameters h₂),
    ForAllPoints.eventually h₃, ForAllPoints.eventually h₅] with Λ cond fB ⟨_, _, _, _, _, f₃⟩
    ⟨C₅, c₅, _, hc₅, _, f₅⟩
  have hk := cond.min_order; have hCs0 := GaussianStepCumulant.gaussianStepConstant_nonneg Λ.k
  have hf : Λ.stepParams.Admissible := cond.table.fits _ cond.floor
  have hLpos : 0 < Λ.stepParams.side := lt_of_lt_of_le (by norm_num) hf.L_ge
  have hLr1 : (1 : ℝ) ≤ (Λ.stepParams.side : ℝ) := by exact_mod_cast hLpos
  let D := GaussianStepCumulant.gaussianStepConstant Λ.k * (1 + |C₅ 1|) ^ Λ.k * |C₅ 0|
  have hD0 : 0 ≤ D := by unfold D; positivity
  obtain ⟨C₆, hS⟩ := sum_to_lastSeparated cond hc₅ hD0 (5 * Λ.k + 8)
  refine ⟨fun _ => C₆, c₅ / 2, Λ.floor, by positivity, le_rfl, fun S _ d' hd' μ hμ hdown => ?_⟩
  have hn₀ : Λ.stepParams.n₀ ≤ S.data.period Λ.stepParams.side := S.n₀_le_period
  have h64 : 64 ≤ S.data.period Λ.stepParams.side := le_trans (by have := hf.n₀_ge; omega) hn₀
  have hside := le_fineSide_of_pos hLpos (le_refl (S.data.period Λ.stepParams.side))
  have fb := (f₃ S).1; have hPSD := fB.1
  have := hμ.isProbabilityMeasure
  have hobey := LevelChainFirstOrder.levelChainFirstOrder S hf.L_odd (zero_lt_one.trans_le hf.a_ge) d' hd' μ hμ
  -- Telescope in the separation level. At level l we keep the top s - l layers.
  let F (l : ℕ) := jointCumulant (μ.map (truncateTop (S.lastSeparated + d' - l) _ _ (Nat.sub_le _ _)))
    (fun i => S.completedForm l (S.lastSeparated + d' - l) (S.data.period Λ.stepParams.side) i)
  have hF (l j : ℕ) (hj : j ≤ S.lastSeparated + d') (he : S.lastSeparated + d' - l = j) : F l = jointCumulant
    (μ.map (truncateTop j _ _ hj)) (fun i => S.completedForm l j (S.data.period Λ.stepParams.side) i) := by
    subst j; rfl
  have hFd : F S.lastSeparated = jointCumulant μ (fun i => S.halfForm d' (S.data.period Λ.stepParams.side) i) := by
    rw [hF _ d' (Nat.le_add_left _ _) (Nat.add_sub_cancel_left _ _),
      SharedProofs.jointCumulant_map (measurable_truncateTop _ _ _ _) fun i => measurable_completedForm S _ _ _ i]
    simp only [MomentPoint.completedForm, cumulativeScores_self, add_zero, chainBottom_truncateTop]; rfl
  have hFK : F 0 = jointCumulant μ (fun i => S.completedAt d' (S.data.period Λ.stepParams.side) i) := by
    rw [hF _ _ le_rfl (Nat.sub_zero _),
      SharedProofs.jointCumulant_map (measurable_truncateTop _ _ _ _) fun i => measurable_completedForm S _ _ _ i]
    congr 1; funext i X
    rw [truncateTop_self]; unfold MomentPoint.completedForm MomentPoint.completedAt
    rw [fb _ (hn₀.trans (hside _)) i (chainBottom _ _ X), cumulativeScores_descend]
    exact congrArg₂ (· + ·) (LevelChainFirstOrder.baseObservable_descend (S.weight i) S.lastSeparated d' _ X) rfl
  rw [abs_sub_comm, ← hobey, ← hFK, ← hFd]; refine le_trans ?_ (hS S)
  refine ConditionalMomentBounds.abs_sub_le_step_sum F _ _ fun l hl => ?_
  set j := S.lastSeparated + d' - (l + 1) with hjdef; have hj : j + 1 ≤ S.lastSeparated + d' := by omega
  have he : S.lastSeparated + d' - j - 1 = l := by omega
  have hside2 : fineSide Λ.stepParams.side j (S.data.period Λ.stepParams.side) =
      S.levelSide (l + 1) := S.fineSide_period (by omega)
  obtain ⟨hM, hCov⟩ := f₅ S _ hd' μ hμ; have hM₁ := hM (j + 1) hj (by omega)
  have hpair := hCov j hj (by omega); have hb := hdown j hj
  rw [show S.lastSeparated + d' - (j + 1) = l by omega] at hM₁
  rw [he] at hpair hb; obtain ⟨w, hv, hε⟩ := hpair
  have hA : 1 ≤ (1 + |C₅ 1|) * ((Λ.stepParams.side : ℝ) ^ (S.data.scaleLevel - l)) ^ 5 :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (abs_nonneg _)) (one_le_pow₀ (one_le_pow₀ hLr1))
  rw [hF l _ hj (by omega), hF (l + 1) j (Nat.le_of_succ_le hj) rfl]
  refine (cumulant_step_bound S hk _ _ μ j l hj hl
    (hPSD _ _ (h64.trans (hside j))) hb ((f₃ S).2 _ hl _ hside2) _ _ hA hM₁ w hv hε).trans_eq ?_
  unfold D; rw [mul_pow]; ring
end

open TorusFields TorusLumps TorusContours TorusBlocks TorusCounting TorusPaths WeightedResponses ResponseInTheExpansion
  TopLevelSites StepCosts CompletedForms LevelTestFunctions TestFunctions BlockAverages FiniteProductMoments
namespace StepGradients
open scoped Classical
section Chains
variable {L : ℕ} [NeZero L]
/-- Read the field and the defect from the same pair of adjacent levels.
Both estimates descend by the monotonicity of the chain energy. -/
private theorem levelPair_estimates {a cK : ℝ} {n₀ : ℕ} (F : ChainMinimum.ScaleFlowBounds a cK L n₀) :
    ∀ (d s n : ℕ) [NeZero n], n₀ ≤ n → ∀ h : d + 1 ≤ s, ∃ (π : LevelChain L s n →ₗ[ℝ] ColourForm (fineSide L d n * L))
        (D : LevelChain L s n →ₗ[ℝ] ColourForm (fineSide L d n)),
        (∀ X, π X = (levelPair d s n h X).2) ∧
        (∀ X p, curlNorm (π X) (p : OrientedPlaquette (fineSide L d n * L)).1 ^ 2 ≤ (2 * cK)⁻¹ * levelEnergy a s n X) ∧
        (∀ X e c, D X e c = (levelPair d s n h X).1 e c - MomentLaw.contourAverage L ((levelPair d s n h X).2 e) c) ∧
        ∀ X e c, a * D X e c ^ 2 ≤ levelEnergy a s n X
  | _, 0, _, _, _, h => absurd h (by omega)
  | 0, s + 1, n, _, hn, _ => by
    refine ⟨(chainTopLinear s (n * L)).comp (chainLowerLinear s n), LinearMap.pi fun e => LinearMap.pi fun c =>
      TreeGaugeSubspace.chainDefectLinear s n e c, fun _ => rfl, fun X p => ?_, fun _ _ _ => rfl, fun X e c => ?_⟩
    · exact (GaussianChainCoordinates.coordinates_of_hyps F s 1 n hn X p)
    refine le_trans ?_ (le_add_of_nonneg_left (GaussianEnergy.levelEnergy_nonneg F.a_pos.le s (n * L) (chainLower X)))
    apply mul_le_mul_of_nonneg_left _ F.a_pos.le
    refine le_trans ?_ (Finset.single_le_sum (f := fun c => ∑ e : Fin 3, chainDefect X e c ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ c))
    exact Finset.single_le_sum (f := fun e => chainDefect X e c ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ e)
  | d + 1, s + 1, n, _, hn, h => by
    obtain ⟨π, D, hπ, hc, he, hb⟩ := levelPair_estimates F d s (n * L) (F.le_mul_side hn) (Nat.le_of_succ_le_succ h)
    have hlo (X : LevelChain L (s + 1) n) : levelEnergy a s (n * L) (chainLower X) ≤ levelEnergy a (s + 1) n X :=
      le_add_of_nonneg_right (mul_nonneg F.a_pos.le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    refine ⟨π.comp (chainLowerLinear s n), D.comp (chainLowerLinear s n), fun X => hπ (chainLower X),
      fun X p => ?_, fun X => he (chainLower X), fun X e c => (hb (chainLower X) e c).trans (hlo X)⟩
    exact (hc (chainLower X) p).trans (mul_le_mul_of_nonneg_left (hlo X)
      (inv_nonneg.mpr (mul_nonneg (by norm_num) F.cK_pos.le)))
end Chains
section Forms
variable {m : ℕ} [NeZero m]
private theorem abs_curl_le_of_local {A : TorusBond m → ℝ} {x : TorusSite m} (h₁ : ∀ c, |A c| ≤ 1)
    (h₂ : ∀ c, A c ≠ 0 → c.1 = x) (p : TorusPlaquette m) :
    |curl A p| ≤ if TorusFields.supDist p.1 x ≤ 1 then 4 else 0 := by
  split_ifs with h
  · unfold curl
    have pair (b c : TorusBond m) : |A b + A c| ≤ 1 + 1 := (abs_add_le _ _).trans (add_le_add (h₁ b) (h₁ c))
    rw [← sub_add_eq_sub_sub, show (4 : ℝ) = 1 + 1 + (1 + 1) by norm_num]
    exact (abs_sub _ _).trans (add_le_add (pair _ _) (pair _ _))
  · have z (c : TorusBond m) (hc : TorusFields.supDist p.1 c.1 ≤ 1) : A c = 0 := Decidable.byContradiction fun hA => h (h₂ c hA ▸ hc)
    have h0 : TorusFields.supDist p.1 p.1 ≤ 1 := by simp [TorusFields.supDist_self]
    unfold curl
    rw [z (p.1, p.2.1) h0, z (p.1 + TorusFields.unitStep m p.2.1, p.2.2) (TorusFields.supDist_add_unitStep_le _ _),
      z (p.1 + TorusFields.unitStep m p.2.2, p.2.1) (TorusFields.supDist_add_unitStep_le _ _), z (p.1, p.2.2) h0]
    simp
private theorem abs_term_le {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : 0 ≤ R) (k a b : ℝ) (D dp dq dx : ℕ) (ha : |a| ≤ R)
    (hb : |b| ≤ if D ≤ 1 then 4 else 0) (hD : dx ≤ D + dq) :
    |k * a * b| ≤ |k| * Real.exp (ρ * ((dp : ℝ) + (dq : ℝ))) * (4 * R * Real.exp ρ * Real.exp (-(ρ * (dx : ℝ)))) := by
  rw [abs_mul, abs_mul]; split_ifs at hb with h
  · have hexp : 1 ≤ Real.exp (ρ * ((dp : ℝ) + (dq : ℝ))) * (Real.exp ρ * Real.exp (-(ρ * (dx : ℝ)))) := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.one_le_exp ?_
      suffices h1 : (dx : ℝ) ≤ 1 + dq by nlinarith
      · exact_mod_cast (show dx ≤ 1 + dq by omega)
    refine le_trans (b := |k| * R * 4) (by gcongr) ?_
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ |k| * R * 4) hexp).trans_eq (by ring)
  · simp only [(abs_nonpos_iff.1 hb : b = 0), abs_zero, mul_zero]; positivity
private theorem abs_formPart_le (s : Finset (TorusSite m)) (q : TorusSite m → BondBilinear m) {x : TorusSite m}
    {ρ Cz R : ℝ} (hρ : 0 ≤ ρ) (hR : 0 ≤ R) (hκ : ∀ y ∈ s, HasCurvatureKernel (q y) y ρ Cz)
    {Y B : ColourForm m} (hY : ∀ e, ∀ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite m)), |curl (Y e) p| ≤ R)
    (hB₁ : ∀ e c, |B e c| ≤ 1) (hB₂ : ∀ e c, B e c ≠ 0 → c.1 = x) :
    |(1 / 2) * (colourEval (fun b b' => ∑ y ∈ s, q y b b') Y B + colourEval (fun b b' => ∑ y ∈ s, q y b b') B Y)| ≤
      12 * R * Cz * Real.exp ρ * ∑ y ∈ s, Real.exp (-(ρ * (TorusFields.supDist x y : ℝ))) := by
  rw [colourEval_sum, colourEval_sum]; simp only [colourEval, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
  obtain ⟨κ, hq, hs⟩ := hκ y hy
  let T := 4 * R * Real.exp ρ * Real.exp (-(ρ * (TorusFields.supDist x y : ℝ)))
  have hT : 0 ≤ T := by unfold T; positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (Cz * T) fun e _ => ?_).trans ?_
  · simp only [hq, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hs hT))
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq' => ?_)
    have hb := abs_curl_le_of_local (hB₁ e) (hB₂ e)
    have first := abs_term_le hρ hR (κ p q) _ _ _ (TorusFields.supDist p.1 y) _ _
      (hY e p hp) (hb q) (TorusFields.supDist_triangle_left x q.1 y)
    have second := abs_term_le hρ hR (κ p q) _ _ _ (TorusFields.supDist q.1 y) _ _
      (hY e q hq') (hb p) (TorusFields.supDist_triangle_left x p.1 y)
    rw [mul_right_comm, add_comm (TorusFields.supDist q.1 y : ℝ)] at second
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]; unfold T
    linarith only [first, second, abs_add_le (κ p q * curl (Y e) p * curl (B e) q)
      (κ p q * curl (B e) p * curl (Y e) q)]
  · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, T]
    push_cast; exact le_of_eq (by ring)
end Forms
section Lift
variable {L : ℕ} [NeZero L] {u n : ℕ} [NeZero n]
open ResponseInTheExpansion.MaxwellStepProof (frameBond torusBond frameBond_torusBond toTorus_frameBond)
private noncomputable def chartBond (β : ChartBondIndex L u n) : TorusBond (n * L) := torusBond L u n β
private theorem chartBond_injective : Function.Injective (chartBond (L := L) (u := u) (n := n)) := fun ⦃β⦄ ⦃β'⦄ h => by
  have h1 := congrArg (frameBond L u (n := n)) h
  simp only [chartBond, frameBond_torusBond] at h1; exact Subtype.ext h1
private theorem unitExtension_bounds (b : Fin 3 × ChartBondIndex L u n) (e : Fin 3) (c : TorusBond (n * L)) :
    |unitExtension b e c| ≤ 1 ∧ (unitExtension b e c ≠ 0 → c.1 = (chartBond b.2).1) := by
  unfold unitExtension extendFluctuation
  rcases extendChart_read_cases (u := u) c with h | ⟨β, hb, h⟩
  · simp [h]
  rw [h]; by_cases he : (e, β) = b
  · subst b
    have hc : c = chartBond β := (toTorus_frameBond L u n c).symm.trans
      (congrArg (fun q => (toTorusSite (n * L) q.1, q.2)) hb)
    exact ⟨by simp, fun _ => congrArg Prod.fst hc⟩
  · simp [he, Ne.symm he]
end Lift
section Contours
variable {L : ℕ} [NeZero L] {n : ℕ} [NeZero n]
private theorem abs_sumAlongWord_le {m : ℕ} {A : TorusBond m → ℝ} (h : ∀ c, |A c| ≤ 1) (w : BondWord m) :
    |sumAlongWord A w| ≤ w.length := by
  induction w with
  | nil => simp [sumAlongWord]
  | cons x r ih =>
    simp only [sumAlongWord, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    push_cast; rw [add_comm (_ : ℝ) 1]; refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split_ifs <;> simpa using h x.1
private theorem contourAverage_local (hL : Odd L) {A : TorusBond (n * L) → ℝ} {x : TorusSite (n * L)}
    (h₁ : ∀ c, |A c| ≤ 1) (h₂ : ∀ c, A c ≠ 0 → c.1 = x) (c : TorusBond n) :
    |_root_.YangMills.Construction.MomentLaw.contourAverage L A c| ≤ 5 * L ∧
      (_root_.YangMills.Construction.MomentLaw.contourAverage L A c ≠ 0 → TorusFields.supDist (blockCentreSite L c.1) x ≤ 5 * L) := by
  refine ⟨?_, fun hne => ?_⟩
  · unfold _root_.YangMills.Construction.MomentLaw.contourAverage
    rw [abs_mul, abs_of_nonneg (contourWeight_nonneg L), ← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (InfiniteLattice.norm_sum_le_card_bound
      (fun e => sumAlongWord A (contourWord L c.1 c.2 e)) (contourIndex L) (M := 5 * (L : ℝ)) ?_)
      (contourWeight_nonneg L)).trans_eq ?_
    · intro e he; rw [Real.norm_eq_abs]
      exact (abs_sumAlongWord_le h₁ _).trans (by exact_mod_cast length_contourWord_le hL c.1 c.2 he)
    · rw [← mul_assoc, contourWeight_mul_card hL, one_mul]
  · by_contra hfar; refine hne ?_
    unfold _root_.YangMills.Construction.MomentLaw.contourAverage
    rw [Finset.sum_eq_zero, mul_zero]; intro e he; refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    suffices h : A b.1 = 0 by simp [h]
    by_contra hA
    have h3 := _root_.YangMills.Construction.TorusContours.supDist_le_length_of_mem_pathToWord _ _ hb
    exact hfar ((h₂ _ hA) ▸ h3.trans (TorusContours.length_bondContour_le hL (Finset.mem_product.mp he).1 _ _))
/-- Charge each half of the bond weight to its incident site. -/
private theorem incidence_bound (hL : Odd L) (hw : WeightsCloseToBlockMeans)
    {t : ℕ} (h : PlaquetteWeight (fineSide L t n)) (hs : weightSup h ≤ 1) (v : TorusBond n → ℝ) (φ : TorusSite n → ℝ)
    (hφ : ∀ c Y, Y ∈ weightSupportSites L t n h → Y = c.1 ∨ Y = c.1 + TorusFields.unitStep n c.2 → |v c| ≤ φ Y) :
    ∑ c : TorusBond n, |bondBlockMean L t n h c * v c| ≤ 4 * ∑ Y ∈ weightSupportSites L t n h, φ Y := by
  let a (Y) := if Y ∈ weightSupportSites L t n h then φ Y else 0
  have hv (c : TorusBond n) (Y) (hc : Y = c.1 ∨ Y = c.1 + TorusFields.unitStep n c.2) :
      |blockMean L t n Y h * v c| ≤ a Y := by
    unfold a; split_ifs with hy
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (((hw L hL t n Y).1 h).trans hs)).trans (hφ c Y hy hc)
    · suffices hz : blockMean L t n Y h = 0 by rw [hz, zero_mul, abs_zero]
      by_contra hn; obtain ⟨p, hp, hp'⟩ := WeightedResponses.exists_plaquette_of_blockMean_ne_zero t n Y h hn
      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, hp'⟩)
  have hb (c : TorusBond n) : |bondBlockMean L t n h c * v c| ≤ (a c.1 + a (c.1 + TorusFields.unitStep n c.2)) / 2 := by
    rw [bondBlockMean, div_mul_eq_mul_div, add_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add (hv c _ (Or.inl rfl)) (hv c _ (Or.inr rfl)))) (by norm_num)
  refine (Finset.sum_le_sum fun c _ => hb c).trans_eq ?_; rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h2 (i : Fin 4) : ∑ x : TorusSite n, (a x + a (x + TorusFields.unitStep n i)) / 2 = ∑ y, a y := by
    have ht : ∑ x : TorusSite n, a (x + TorusFields.unitStep n i) = ∑ y, a y :=
      Equiv.sum_comp (Equiv.addRight (TorusFields.unitStep n i)) a
    rw [← Finset.sum_div, Finset.sum_add_distrib, ht]; ring
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; unfold a
  rw [Finset.sum_ite_mem, Finset.univ_inter]; norm_num

private theorem abs_fluctuationPart_le (hL : Odd L) (hw : WeightsCloseToBlockMeans)
    {t : ℕ} (h : PlaquetteWeight (fineSide L (t + 1) n)) (hs : weightSup h ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {x : TorusSite (n * L)} {B : ColourForm (n * L)} (hB₁ : ∀ e c, |B e c| ≤ 1) (hB₂ : ∀ e c, B e c ≠ 0 → c.1 = x)
    (ν : ColourForm n) {V : ℝ} (hν : ∀ e c, |ν e c| ≤ V) :
    |∑ c : TorusBond n, bondBlockMean L (t + 1) n h c * ∑ e : Fin 3, ν e c * MomentLaw.contourAverage L (B e) c| ≤
      V * (4 * (15 * L * Real.exp (7 * L * ρ))) *
        ∑ y ∈ weightSupportSites L t (n * L) h, Real.exp (-(ρ * (TorusFields.supDist x y : ℝ))) := by
  have hV : 0 ≤ V := (abs_nonneg _).trans (hν 0 0)
  let s := weightSupportSites L t (n * L) h
  let w (y) := Real.exp (-(ρ * (TorusFields.supDist x y : ℝ)))
  let φ (Y) := V * (15 * L * Real.exp (7 * L * ρ)) * ∑ y ∈ s with parentBlock L y = Y, w y
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((incidence_bound hL hw h hs _ φ ?_).trans_eq ?_)
  · intro c Y hY hc; rw [← image_weightSupportSites h] at hY
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hY
    by_cases hz : ∑ e : Fin 3, ν e c * MomentLaw.contourAverage L (B e) c = 0
    · rw [hz, abs_zero]; unfold φ w; positivity
    obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have hnear := (contourAverage_local hL (hB₁ e) (hB₂ e) c).2 (right_ne_zero_of_mul he)
    have hd : TorusFields.supDist c.1 (parentBlock L y) ≤ 1 := by
      rcases hc with heq | heq
      · rw [heq, TorusFields.supDist_self]; exact Nat.zero_le _
      · rw [heq]; exact TorusFields.supDist_add_unitStep_le _ _
    have hxy : TorusFields.supDist x y ≤ 7 * L := by
      have hb := TorusBlocks.supDist_le_mul_supDist_parentBlock_add_one hL (blockCentreSite L c.1) y
      rw [parentBlock_blockCentreSite hL] at hb
      have hb' := hb.trans (Nat.mul_le_mul_left L (Nat.add_le_add_right hd 1))
      exact (TorusFields.supDist_triangle_left x (blockCentreSite L c.1) y).trans
        ((Nat.add_le_add hnear hb').trans (by omega))
    have hG : 1 ≤ Real.exp (7 * L * ρ) * ∑ z ∈ s with parentBlock L z = parentBlock L y, w z := by
      have hmem : y ∈ s.filter (fun z => parentBlock L z = parentBlock L y) := Finset.mem_filter.mpr ⟨hy, rfl⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := w)
        (fun _ _ => (Real.exp_pos _).le) hmem) (Real.exp_pos _).le)
      unfold w; rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [show (TorusFields.supDist x y : ℝ) ≤ 7 * L by exact_mod_cast hxy])
    have hS : |∑ e : Fin 3, ν e c * _root_.YangMills.Construction.MomentLaw.contourAverage L (B e) c| ≤ V * (15 * L) := by
      rw [← Real.norm_eq_abs]
      refine (InfiniteLattice.norm_sum_le_card_bound
        (fun e => ν e c * MomentLaw.contourAverage L (B e) c) Finset.univ (M := V * (5 * L)) ?_).trans_eq ?_
      · intro e _; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hν e c) (contourAverage_local hL (hB₁ e) (hB₂ e) c).1 (abs_nonneg _) hV
      · rw [Finset.card_univ, Fintype.card_fin]; push_cast; ring
    exact hS.trans ((le_mul_of_one_le_right (by positivity : 0 ≤ V * (15 * L)) hG).trans_eq (by ring))
  · have hmap : ∀ y ∈ s, parentBlock L y ∈ weightSupportSites L (t + 1) n h := by
      rw [← image_weightSupportSites h]; exact fun y hy => Finset.mem_image_of_mem _ hy
    unfold φ; rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmap w]
    unfold s w; ring
end Contours
variable {L : ℕ} [NeZero L] {u n : ℕ} [NeZero n]
private theorem sum_chartBond_le (f : TorusSite (n * L) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ β : ChartBondIndex L u n, f (chartBond β).1 ≤ 4 * ∑ x : TorusSite (n * L), f x := by
  refine (ColdStepAtMirrorFrames.BlockComparison.sum_comp_le_sum_of_injective
    (chartBond (L := L) (u := u) (n := n)) chartBond_injective (fun b => f b.1) (fun b => hf b.1)).trans ?_
  simp [Fintype.sum_prod_type, Finset.mul_sum]
private theorem sum_weights_kernel_le {ι : Type} [Fintype ι] {N : ℕ} [NeZero N] (pos : ι → TorusSite N)
    (hsum : ∀ f : TorusSite N → ℝ, (∀ x, 0 ≤ f x) → ∑ β, f (pos β) ≤ 12 * ∑ x, f x)
    {g : ι → ι → ℝ} {H c₂ ρ δ Dm K : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) (h1 : 2 * δ ≤ ρ) (h2 : δ ≤ c₂) (hH : 0 ≤ H)
    (hg : ∀ β β', g β β' ≤ H * Real.exp (-(2 * c₂ * (TorusFields.supDist (pos β) (pos β') : ℝ))))
    (A A' : Finset (TorusSite N)) (hD : ∀ y ∈ A, ∀ y' ∈ A', Dm ≤ TorusFields.supDist y y') :
    ∑ β, ∑ β', (K * ∑ y ∈ A, Real.exp (-(ρ * (TorusFields.supDist (pos β) y : ℝ)))) * g β β' *
        (K * ∑ y' ∈ A', Real.exp (-(ρ * (TorusFields.supDist (pos β') y' : ℝ)))) ≤
      (A.card : ℝ) * A'.card * (K ^ 2 * H * (12 * expSumOnInt (δ / 4) ^ 4) ^ 2 * Real.exp (-(δ * Dm))) := by
  let w (S : Finset (TorusSite N)) (b : ι) := ∑ y ∈ S, Real.exp (-(δ * (TorusFields.supDist (pos b) y : ℝ)))
  let M := K ^ 2 * H * Real.exp (-(δ * Dm))
  have hM : 0 ≤ M := by unfold M; positivity
  have hw (S : Finset (TorusSite N)) : ∑ b, w S b ≤ S.card * (12 * expSumOnInt (δ / 4) ^ 4) := by
    unfold w; rw [Finset.sum_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun y _ =>
      (hsum (fun x => Real.exp (-(δ * (TorusFields.supDist x y : ℝ)))) fun _ => (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left (sum_exp_neg_supDist_le hδ y) (by norm_num))
  -- Pay for the separation once, leaving a summable envelope at each end.
  refine le_trans (b := M * ((∑ b, w A b) * ∑ b', w A' b')) ?_ ?_
  · rw [Finset.sum_mul_sum, Finset.mul_sum _ _ M]
    refine Finset.sum_le_sum fun b _ => ?_; rw [Finset.mul_sum _ _ M]
    refine Finset.sum_le_sum fun b' _ => ?_; unfold w
    rw [Finset.mul_sum _ _ K, Finset.mul_sum _ _ K, Finset.sum_mul, Finset.sum_mul_sum,
      Finset.sum_mul_sum, Finset.mul_sum _ _ M]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [Finset.mul_sum _ _ M]; refine Finset.sum_le_sum fun z hz => ?_
    have ht : (TorusFields.supDist y z : ℝ) ≤ (TorusFields.supDist (pos b) y : ℝ) +
        (TorusFields.supDist (pos b) (pos b') : ℝ) + (TorusFields.supDist (pos b') z : ℝ) := by
      have h := (TorusFields.supDist_triangle_left y (pos b) z).trans
        (Nat.add_le_add_left (TorusFields.supDist_triangle (pos b) (pos b') z) _)
      rw [← add_assoc] at h; exact_mod_cast h
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg b b') (by positivity)) (by positivity)).trans ?_
    unfold M
    rw [show ∀ x y z : ℝ, (K * x) * (H * y) * (K * z) = K ^ 2 * H * (x * y * z) from fun _ _ _ => by ring,
      mul_assoc (K ^ 2 * H), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left ((hD y hy z hz).trans ht) hδ.le,
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (TorusFields.supDist (pos b) y)),
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (TorusFields.supDist (pos b') z)),
      mul_le_mul_of_nonneg_right (show δ ≤ 2 * c₂ by linarith)
        (Nat.cast_nonneg (α := ℝ) (TorusFields.supDist (pos b) (pos b')))]
  · have hn : 0 ≤ ∑ b, w A' b := by unfold w; positivity
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (hw A) (hw A') hn (by positivity)) hM).trans_eq ?_
    unfold M; ring
end StepGradients
-- All three moment arguments start from the same normalized site kernel.
-- Keep its exponential weight here, since the gradient needs the full decay.
theorem classicalSiteKernels (hK : classicalFormsAnnihilateClosedStatement) (hT : classicalFormsApproxStatement)
    (hW : weightsSitesBelowScaleStatement) :
    ForAllPoints fun Λ C _ _ S => ∀ u ≤ S.data.scaleLevel, ∀ (n : ℕ) [NeZero n], n = S.levelSide u →
      ∀ (i : Fin Λ.k) (y : TorusSite n),
        HasCurvatureKernel (classicalQuadratic S.tower S.resp u n (S.weight i _) y) y (Λ.stepParams.weightRate / 8) |C 0| := by
  unfold ForAllPoints
  refine forAllParameters_iff.mpr ?_
  filter_upwards [ForAllPoints.eventually formsReadCurvature_proof, ForAllPoints.eventually hK,
    ForAllPoints.eventually hT, ForAllPoints.eventually hW] with
    Λ ⟨CF, _, _, _, _, fF⟩ ⟨_, _, _, _, _, fK⟩ ⟨CT, _, _, _, _, fT⟩ ⟨_, _, _, _, _, fW⟩
  let sz := |CT 1| + 1
  have hsz : 0 < sz := by unfold sz; positivity
  refine ⟨fun _ => CF 0 * sz, 1, Λ.floor, one_pos, le_rfl, fun S u hu n _ hn i y => ?_⟩
  have ht := hu.trans S.supAdmissible.scaleLevel_le
  have hn₀ := (S.n₀_le_levelSide u).trans_eq hn.symm
  have hsize : weightNorm Λ.stepParams.side (S.tower.stage u).depth
      (S.weight i (fineSide Λ.stepParams.side (S.tower.stage u).depth n)) ≤ 1 := by
    subst hn; rw [S.stage_depth u]; exact (fW S u hu i).1
  have hq : IsDecayingAbout Λ.stepParams sz y
      (classicalQuadratic S.tower S.resp u n (S.weight i _) y) := fun b b' => by
    refine ((fT S u ht n hn₀ y (S.weight i _)).2 b b').1.trans ?_
    refine div_le_div_of_nonneg_right ?_ ?_
    · exact ((mul_le_mul (le_abs_self (CT 1)) hsize (weightNorm_nonneg _ _ _) (abs_nonneg _)).trans
        ((mul_one _).le.trans (le_add_of_nonneg_right zero_le_one)))
    exact mul_nonneg (le_max_of_le_left zero_le_one) (Real.exp_pos _).le
  obtain ⟨κ, hid, hb⟩ := (fF S u ht n hn y sz _ hsz hq).1 (fK S u ht n hn₀ y (S.weight i _)).2.1
  exact ⟨κ, hid, hb.trans (le_abs_self _)⟩
namespace CompletedFormMoments
open YangMills.Construction.FiniteProductMoments
section LpBounds
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {k : ℕ}
private noncomputable def stdGaussianSqNorm (k : ℕ) : ℝ := StepGradients.stdGaussianNorm (2 * k) ^ 2
private theorem stdGaussianSqNorm_nonneg (k : ℕ) : 0 ≤ stdGaussianSqNorm k := sq_nonneg _
private theorem hasLpBound_sq_of_gaussian {G : Ω → ℝ} {v : NNReal} {V : ℝ} (hv : (v : ℝ) ≤ V)
    (hlaw : HasLaw G (gaussianReal 0 v) μ) : HasLpBound μ k (fun ω => G ω ^ 2) (V * stdGaussianSqNorm k) := by
  have h := HasLpBound.pow (k := k) (p := 2) (by decide) (StepGradients.gaussianLp (2 * k) hlaw)
  refine h.congr_le (fun _ => rfl) ?_
  rw [mul_pow, Real.sq_sqrt v.coe_nonneg]; exact mul_le_mul_of_nonneg_right hv (stdGaussianSqNorm_nonneg k)
end LpBounds
section Chains
variable {L : ℕ} [NeZero L]
private theorem chainLower_truncateTop {j s n : ℕ} (h : j + 1 ≤ s + 1) (X : LevelChain L (s + 1) n) : chainLower
    (truncateTop (j + 1) (s + 1) n h X) = truncateTop j s (n * L) (Nat.le_of_succ_le_succ h) (chainLower X) := rfl
private theorem chainDefect_truncateTop {j s n : ℕ} [NeZero n] (h : j + 1 ≤ s + 1) (X : LevelChain L (s + 1) n) :
    chainDefect (truncateTop (j + 1) (s + 1) n h X) = chainDefect X := funext fun e => funext fun c => by
  unfold chainDefect; rw [chainLower_truncateTop, chainTop_truncateTop, chainTop_truncateTop]
variable {k : ℕ}
private theorem hasLpBound_bondScore (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) {s n : ℕ} [NeZero n]
    {μ : Measure (LevelChain L (s + 1) n)} (h : IsCanonicalGaussian (levelEnergy a (s + 1) n) μ) (c : TorusBond n) :
    HasLpBound μ k (fun ω => (1 / 2) * ∑ e : Fin 3, chainDefect ω e c ^ 2 - 3 / (2 * a))
      (3 / 2 * a⁻¹ * (stdGaussianSqNorm k + 1)) := by
  have := h.isProbabilityMeasure
  have hv : (((a⁻¹).toNNReal : NNReal) : ℝ) ≤ a⁻¹ := (Real.coe_toNNReal _ (inv_pos.mpr ha).le).le
  have hs (e : Fin 3) : HasLpBound μ k (fun ω => chainDefect ω e c ^ 2) (a⁻¹ * stdGaussianSqNorm k) := by
    exact hasLpBound_sq_of_gaussian (G := fun ω => chainDefect ω e c) hv
      ⟨(TreeGaugeSubspace.chainDefectLinear (L := L) s n e c).continuous_of_finiteDimensional.measurable.aemeasurable,
        LevelChainFirstOrder.map_defect ha h e c⟩
  have h2 := ((HasLpBound.sum hk Finset.univ fun e _ => hs e).const_mul (1 / 2)).add hk
    (HasLpBound.const (μ := μ) (k := k) (by omega) (-(3 / (2 * a))))
  refine h2.congr_le (fun ω => (sub_eq_add_neg _ _).symm) (le_of_eq ?_)
  have e1 : 3 / (2 * a) = 3 / 2 * a⁻¹ := by field_simp
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_neg, abs_of_pos (by positivity : 0 < 3 / (2 * a)), e1]
  push_cast; ring
private theorem hasLpBound_cumulativeScores (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) (τ l K : ℕ)
    (w : ∀ m : ℕ, PlaquetteWeight m) (sd : ℕ → ℕ) (hsd : ∀ T, T + 1 ≤ K → sd (T + 1) * L = sd T) {H : ℝ} (hH : 0 ≤ H)
    (hmean : ∀ (T n : ℕ) [NeZero n], l < T → T ≤ τ → n = sd T → ∑ c : TorusBond n, |bondBlockMean L T n (w _) c| ≤ H) :
    ∀ (j s n : ℕ) [NeZero n] (hj : j ≤ s) (μ : Measure (LevelChain L s n)),
      l + j ≤ K → n = sd (l + j) → IsCanonicalGaussian (levelEnergy a s n) μ →
      HasLpBound μ k (fun ω => cumulativeScores a τ l w j n (truncateTop j s n hj ω))
        ((min j (τ - l) : ℕ) * (a * H * (3 / 2 * a⁻¹ * (stdGaussianSqNorm k + 1)))) := by
  have hE : 0 ≤ 3 / 2 * a⁻¹ * (stdGaussianSqNorm k + 1) := by positivity [stdGaussianSqNorm_nonneg k]
  intro j
  induction j with
  | zero =>
    intro s n _ hj μ _ _ _; simpa [cumulativeScores] using HasLpBound.zero (μ := μ) (k := k)
  | succ j ih =>
    intro s n _ hj μ hK hn hN; obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have h := ih s (n * L) (Nat.le_of_succ_le_succ hj) (μ.map chainLower) (by omega)
      (by rw [hn]; exact hsd (l + j) (by omega)) (LevelChainFirstOrder.canonicalGaussian_lower ha.le hN)
    have IH := (HasLpBound.map_iff h.2.1.aestronglyMeasurable (measurable_chainLower s n).aemeasurable).mp h
    by_cases hc : l + j + 1 ≤ τ
    · have hterm : HasLpBound μ k (fun ω => a * ∑ c : TorusBond n, bondBlockMean L (l + j + 1) n (w _) c *
          ((1 / 2) * ∑ e : Fin 3, chainDefect ω e c ^ 2 - 3 / (2 * a)))
          (a * H * (3 / 2 * a⁻¹ * (stdGaussianSqNorm k + 1))) := by
        refine ((HasLpBound.sum hk Finset.univ fun c _ =>
          (hasLpBound_bondScore hk ha hN c).const_mul _).const_mul a).congr_le (fun ω => rfl) ?_
        rw [abs_of_pos ha, ← Finset.sum_mul, mul_assoc a H]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hmean _ n (by omega) hc (by rw [hn]; rfl)) hE) ha.le
      refine (IH.add hk hterm).congr_le (fun ω => ?_) ?_
      · rw [cumulativeScores, chainLower_truncateTop, chainDefect_truncateTop, if_pos hc, Function.comp_apply]
      · rw [min_eq_left (by omega : j ≤ τ - l), min_eq_left (by omega : j + 1 ≤ τ - l),
          Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    · refine IH.congr_le (fun ω => ?_) ?_
      · rw [cumulativeScores, chainLower_truncateTop, if_neg hc, add_zero, Function.comp_apply]
      · rw [show min j (τ - l) = min (j + 1) (τ - l) by omega]
end Chains
end CompletedFormMoments
open StepGradients CompletedFormMoments in
theorem completedFormEstimates (h₂ : gaussianChainFluctuationsStatement)
    (h₄ : classicalFormsAnnihilateClosedStatement) (h₅ : classicalFormsApproxStatement)
    (h₆ : weightsSitesBelowScaleStatement) (h₈ : WeightsCloseToBlockMeans) : completedFormEstimatesStatement := by
  unfold completedFormEstimatesStatement ForAllPoints
  refine forAllParameters_iff.mpr ?_
  filter_upwards [eventually_momentConditions, forAllParameters_iff.mp gaussianChainCoordinates, ForAllPoints.eventually h₂,
    ForAllPoints.eventually (classicalSiteKernels h₄ h₅ h₆), ForAllPoints.eventually h₆] with
    Λ cond f₁ ⟨_, c₂, _, hc₂, _, f₂⟩ ⟨C₃, _, _, _, _, f₃⟩ ⟨C₆, _, _, _, _, f₆⟩
  have hk := cond.min_order; have hf : Λ.stepParams.Admissible := cond.table.fits _ cond.floor
  have hodd : Odd Λ.stepParams.side := hf.L_odd
  have ha : 1 ≤ Λ.stepParams.coupling := hf.a_ge
  have hLpos : 0 < Λ.stepParams.side := hodd.pos
  have hrate : 0 < Λ.stepParams.weightRate := div_pos hf.rt_pos (by positivity)
  let ρ := Λ.stepParams.weightRate / 8; have hρ : 0 < ρ := div_pos hrate (by norm_num)
  let δ := min (ρ / 2) c₂; have hδ : 0 < δ := lt_min (by positivity) hc₂
  have hδ1 : 2 * δ ≤ ρ := by linarith [show δ ≤ ρ / 2 from min_le_left _ _]
  have hδ2 : δ ≤ c₂ := min_le_right _ _; let C₁ := (2 * Λ.table.coercivity)⁻¹
  let Cz := |C₃ 0|
  have hCz : 0 ≤ Cz := abs_nonneg _; let P₁ := 12 * Cz * Real.exp ρ
  let P₂ : ℝ := 4 * (15 * Λ.stepParams.side * Real.exp (7 * Λ.stepParams.side * ρ))
  have ha0 := zero_lt_one.trans_le ha
  let Cw := stdGaussianNorm Λ.k * (P₁ * (1 + |C₁|) + Λ.stepParams.coupling * P₂)
  have hCw0 : 0 ≤ Cw := by unfold Cw; positivity [stdGaussianNorm_nonneg Λ.k]
  let Hc := |2 / Λ.table.lam|
  have hHc0 : 0 ≤ Hc := abs_nonneg _
  let Kc := C₆ 0 ^ 2 * (Cw ^ 2 * Hc * (12 * expSumOnInt (δ / 4) ^ 4) ^ 2 * Real.exp δ)
  have hKc : 0 ≤ Kc := by unfold Kc; positivity
  have hk1 : 1 ≤ Λ.k := by omega
  have hL16 : 2 ^ 16 ≤ Λ.stepParams.side := hf.L_ge
  have hL1 : (1 : ℝ) ≤ (Λ.stepParams.side : ℝ) := by exact_mod_cast hLpos
  let M := stdGaussianSqNorm Λ.k; have hM0 : 0 ≤ M := stdGaussianSqNorm_nonneg _
  let V := |C₁|
  let C5 := |C₆ 0|
  let Es := 3 / 2 * Λ.stepParams.coupling⁻¹ * (M + 1)
  let G := 3 * (Real.sqrt V * StepGradients.stdGaussianNorm (2 * Λ.k))
  have hG : 0 ≤ G := by unfold G; positivity [StepGradients.stdGaussianNorm_nonneg (2 * Λ.k)]
  let D₁ := 1 / 2 * (C5 * (Cz * G * G)); let D₂ := Λ.stepParams.coupling * (4 * C5) * Es
  refine ⟨fun i => if i = 0 then Kc else D₁ + D₂, δ * Λ.d / 2, Λ.floor,
    div_pos (mul_pos hδ cond.d_pos) (by norm_num), le_rfl, fun S s hs μ hμ => ?_⟩
  have hts := S.lastSeparated_le_scaleLevel
  have hcard (u : ℕ) (hus : u ≤ S.data.scaleLevel) : ∀ (N' : ℕ) [NeZero N'], N' = S.levelSide u → ∀ i : Fin Λ.k,
      ((S.supportAt u N' i).card : ℝ) ≤ C₆ 0 * (Λ.stepParams.side : ℝ) ^ (4 * (S.data.scaleLevel - u)) := by
    intro N' _ hN' i; subst hN'; exact (f₆ S u hus i).2
  constructor
  · intro j hj hl i; simp only [one_ne_zero, if_false]
    obtain ⟨l, rfl⟩ : ∃ l, s = l + j := ⟨s - j, by omega⟩
    simp only [Nat.add_sub_cancel] at hl ⊢
    have := hμ.isProbabilityMeasure; have hls : l ≤ S.data.scaleLevel := hl.trans hts
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (Λ.stepParams.side : ℝ) ^ (4 * (S.data.scaleLevel - l)) := ⟨_, rfl⟩
    have hP0 : 0 ≤ P := by rw [hP]; positivity
    have hc := GaussianChainCoordinates.coordinates_of_hyps f₁ l j _ S.n₀_le_period
    let Y := levelFieldLinear (L := Λ.stepParams.side) l j (S.data.period Λ.stepParams.side)
    have hY : Measurable Y := (measurable_chainTop (L := Λ.stepParams.side) l _).comp
        (measurable_chainDescend (L := Λ.stepParams.side) l j _)
    have hnorm := curvNorm_of_field μ Y hY (fun _ => 1) (fun _ => le_rfl)
      (abs_nonneg (C₁)) (le_abs_self _) hc hμ (by omega : 1 ≤ 2 * Λ.k)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hnorm
    have hjn := S.fineSide_period hs
    let Q := classicalQuadratic S.tower S.resp l
      (fineSide Λ.stepParams.side j (S.data.period Λ.stepParams.side)) (S.weight i _)
    have hsite (y) : HasLpBound μ Λ.k (fun X => colourEval (Q y) (Y X) (Y X)) (Cz * G * G) := by
      obtain ⟨κ, hid, hκ⟩ := f₃ S l hls _ hjn i y
      have h := eLpNorm_colourEval_le_of_kernel (Q y) κ (fun _ => 1) (fun _ => one_pos) Cz hid
        (by
          simp only [inv_one, mul_one]
          refine le_trans (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ => ?_) hκ
          exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity)))
        μ Y Y (by exact_mod_cast hk1 : (1 : ENNReal) ≤ Λ.k) hY hY
      have hbound := h.trans (mul_le_mul' (mul_le_mul' le_rfl hnorm) hnorm)
      change _ ≤ ENNReal.ofReal Cz * ENNReal.ofReal G * ENNReal.ofReal G at hbound
      rw [← ENNReal.ofReal_mul hCz, ← ENNReal.ofReal_mul (mul_nonneg hCz hG)] at hbound
      exact ⟨by positivity, memLp_iff_eLpNorm_of_isFiniteMeasure.mpr (hbound.trans_lt ENNReal.ofReal_lt_top), hbound⟩
    have hQ := (HasLpBound.sum hk1 (S.supportAt l _ i) fun y _ => hsite y).const_mul (1 / 2)
    rw [Finset.sum_const, nsmul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hQ
    have hcard0 : ((S.supportAt l (fineSide Λ.stepParams.side j (S.data.period Λ.stepParams.side)) i).card : ℝ) ≤ C5 * P := by
      rw [hP]; exact (hcard l hls _ hjn i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hmean : ∀ (T n : ℕ) [NeZero n], l < T → T ≤ S.lastSeparated → n = S.levelSide T →
        ∑ c : TorusBond n, |bondBlockMean Λ.stepParams.side T n (S.weight i _) c| ≤ 4 * C5 * P := by
      intro T n _ hlT hTt hn; subst hn
      obtain ⟨hw, hcd⟩ := f₆ S T (hTt.trans hts : T ≤ S.data.scaleLevel) i
      have hinc := incidence_bound hodd h₈ (t := T) (n := S.levelSide T)
        (S.weight i _) ((le_max_left _ _).trans hw) (fun _ => 1) (fun _ => 1) (fun _ _ _ _ => by simp)
      simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hinc
      refine hinc.trans ?_; rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine hcd.trans ?_; rw [hP]
      exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ hL1 (by omega)) (by positivity) (abs_nonneg _)
    have hsl : S.data.period Λ.stepParams.side = S.levelSide (l + j) := S.fineSide_period (d := 0) hs
    have hSt := hasLpBound_cumulativeScores (k := Λ.k) hk1 (zero_lt_one.trans_le ha) S.lastSeparated l S.data.windowLevel (S.weight i)
      S.levelSide (S.data.sideAt_succ_mul_side Λ.stepParams.side) (H := 4 * C5 * P) (by unfold C5; positivity) hmean
      j (l + j) (S.data.period Λ.stepParams.side) hj μ hs.le hsl hμ
    let x := S.data.scaleLevel - l
    have hxL : (x : ℝ) ≤ (Λ.stepParams.side : ℝ) ^ x := by
      exact_mod_cast ((Nat.lt_pow_self (by omega : 1 < Λ.stepParams.side)).le : x ≤ Λ.stepParams.side ^ x)
    have hmin : ((min j (S.lastSeparated - l) : ℕ) : ℝ) ≤ (Λ.stepParams.side : ℝ) ^ x := by
      refine le_trans ?_ hxL
      exact_mod_cast ((min_le_right _ _).trans (Nat.sub_le_sub_right hts l) : min j (S.lastSeparated - l) ≤ x)
    refine (hQ.add hk1 hSt).congr_le (fun X => ?_) ?_
    · simp only [MomentPoint.completedForm, chainBottom_truncateTop]
      rw [← colourEval_sum]; rfl
    have hpow : ((Λ.stepParams.side : ℝ) ^ x) ^ 5 = P * (Λ.stepParams.side : ℝ) ^ x := by
      rw [hP, ← pow_mul, ← pow_add]; congr 1
      unfold x; omega
    rw [hpow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_abs_self (D₁ + D₂)).trans
      (le_add_of_nonneg_left zero_le_one)) (by positivity))
    rw [add_mul]; refine add_le_add ?_ ?_
    · have hD : 0 ≤ D₁ := by unfold D₁ C5 Cz; positivity
      refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg hD hP0) (one_le_pow₀ hL1 : 1 ≤
        (Λ.stepParams.side : ℝ) ^ x) |>.trans_eq (mul_assoc _ _ _))
      rw [show D₁ * P = 1 / 2 * (C5 * P * (Cz * G * G)) by unfold D₁; ring]
      have hB : 0 ≤ Cz * G * G := by unfold Cz; positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard0 hB) (by norm_num)
    · rw [show D₂ * (P * (Λ.stepParams.side : ℝ) ^ x) =
          (Λ.stepParams.side : ℝ) ^ x * (Λ.stepParams.coupling * (4 * C5 * P) * Es) by unfold D₂; ring]
      have hE : 0 ≤ Λ.stepParams.coupling * (4 * C5 * P) * Es := by unfold Es C5; positivity
      exact mul_le_mul_of_nonneg_right hmin hE
  intro j hj ht; simp only [if_pos rfl]; generalize hu : s - j - 1 = u at ht ⊢
  obtain rfl : s = u + (j + 1) := by omega
  have hus : u ≤ S.data.scaleLevel := by omega
  have hn := le_fineSide_of_pos hLpos S.n₀_le_period j
  have hm64 : 64 ≤ fineSide Λ.stepParams.side j (S.data.period Λ.stepParams.side) :=
    le_trans (by norm_num) (hf.n₀_ge.trans hn)
  have hM : fineSide Λ.stepParams.side (j + 1) (S.data.period Λ.stepParams.side) =
      fineSide Λ.stepParams.side j (S.data.period Λ.stepParams.side) * Λ.stepParams.side := by
    rw [fineSide_eq, fineSide_eq, pow_succ, mul_assoc]
  have hN := hM.symm.trans (S.fineSide_period hs)
  have hdist : ∀ (N' : ℕ) [NeZero N'], N' = S.levelSide u → ∀ i i' : Fin Λ.k, i ≠ i' →
      ∀ y ∈ S.supportAt u N' i, ∀ y' ∈ S.supportAt u N' i',
      Λ.d / 2 * (Λ.stepParams.side : ℝ) ^ (S.data.scaleLevel - u) - 1 ≤ (TorusFields.supDist y y' : ℝ) := by
    intro N' _ hN' i i' hne y hy y' hy'
    subst hN'; exact supportSites_dist hodd S.supAdmissible hus i i' hne y hy y' hy'
  have hκ (i : Fin Λ.k) := f₃ S u hus _ hN i
  obtain ⟨π, ν, hπ, hC0, hν, hνE⟩ := levelPair_estimates f₁ j (u + (j + 1))
    (S.data.period Λ.stepParams.side) S.n₀_le_period hj
  have hw (i : Fin Λ.k) (m : ℕ) : weightSup (S.weight i m) ≤ 1 :=
    Real.iSup_le (fun p => S.supAdmissible.isSupTestFamily.abs_le_one i _) zero_le_one
  obtain ⟨W, hWd⟩ : ∃ W : Fin Λ.k → ChartBondIndex Λ.stepParams.side u
        (fineSide Λ.stepParams.side j (S.data.period Λ.stepParams.side)) → ℝ, ∀ i β, W i β =
      ∑ y ∈ S.supportAt u (fineSide Λ.stepParams.side j (S.data.period Λ.stepParams.side) * Λ.stepParams.side) i,
        Real.exp (-(ρ * (TorusFields.supDist (chartBond β).1 y : ℝ))) := ⟨fun i β => _, fun _ _ => rfl⟩
  have hW0 (i β) : 0 ≤ W i β := by
    rw [hWd]; exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hmom (i : Fin Λ.k)
      (b : Fin 3 × ChartBondIndex Λ.stepParams.side u (fineSide Λ.stepParams.side j (S.data.period Λ.stepParams.side))) :
      HasLpBound μ Λ.k (fun X => S.levelStepGradient u (fineSide Λ.stepParams.side j (S.data.period Λ.stepParams.side)) i
        (levelPair j (u + (j + 1)) (S.data.period Λ.stepParams.side) hj X).1
        (levelPair j (u + (j + 1)) (S.data.period Λ.stepParams.side) hj X).2 b) (Cw * W i b.2) := by
    let m := fineSide Λ.stepParams.side j (S.data.period Λ.stepParams.side)
    let q := S.supportForm u (m * Λ.stepParams.side) i
    let g := bondBlockMean Λ.stepParams.side (u + 1) m (S.weight i _)
    let A := unitExtension b
    let f : ColourForm (m * Λ.stepParams.side) →ₗ[ℝ] ℝ :=
      {  toFun := fun Y => (1 / 2) * (colourEval q Y A + colourEval q A Y)
         map_add' := fun Y Y' => by simp only [colourEval_add_left, colourEval_add_right]; ring
         map_smul' := fun r Y => by
          simp only [colourEval_smul_left, colourEval_smul_right, smul_eq_mul, RingHom.id_apply]
          ring }
    let d : LevelChain Λ.stepParams.side (u + (j + 1)) (S.data.period Λ.stepParams.side) →ₗ[ℝ] ℝ :=
      { toFun := fun X => ∑ c : TorusBond m, g c * ∑ e : Fin 3,
          ν X e c * MomentLaw.contourAverage Λ.stepParams.side (A e) c
        map_add' := fun X Y => by rw [map_add]; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
        map_smul' := fun r X => by
          rw [map_smul]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring }
    -- Take one scalar marginal of the full gradient, including its defect term.
    let F := f.comp π - Λ.stepParams.coupling • d
    let K := (P₁ * (1 + |C₁|) + Λ.stepParams.coupling * P₂) * W i b.2
    have hK : 0 ≤ K := by unfold K; positivity [hW0 i b.2]
    have bound X (hX : 0 ≤ levelEnergy Λ.stepParams.coupling (u + (j + 1)) (S.data.period Λ.stepParams.side) X) :
        |F X| ≤ K * Real.sqrt (levelEnergy Λ.stepParams.coupling (u + (j + 1)) (S.data.period Λ.stepParams.side) X) := by
      let R := Real.sqrt (levelEnergy Λ.stepParams.coupling (u + (j + 1)) (S.data.period Λ.stepParams.side) X)
      have hA := unitExtension_bounds b
      have hY (e : Fin 3) (p) (hp : p ∈ plaquettesIn (Finset.univ : Finset (TorusSite (m * Λ.stepParams.side)))) :
          |curl (π X e) p| ≤ (1 + |C₁|) * R := by
        refine abs_le_of_sq_le_sq ?_ (by positivity); rw [mul_pow, show R ^ 2 = _ from Real.sq_sqrt hX]
        refine (CurvatureMoments.curl_sq_le_curlNorm_sq (π X) e p).trans ((hC0 X ⟨p, (Finset.mem_filter.1 hp).2.1⟩).trans ?_)
        exact mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self (C₁), abs_nonneg (C₁)]) hX
      have h₁ : |f (π X)| ≤ _ := abs_formPart_le (Cz := Cz) (S.supportAt u (m * Λ.stepParams.side) i)
        (fun y => classicalQuadratic S.tower S.resp u (m * Λ.stepParams.side) (S.weight i _) y)
        (R := (1 + |C₁|) * R) (x := (chartBond b.2).1) hρ.le (by positivity)
        (fun y _ => hκ i y) hY (fun e c => (hA e c).1) (fun e c h => (hA e c).2 h)
      have h₂ : |d X| ≤ _ := abs_fluctuationPart_le hodd h₈ (t := u) (S.weight i _) (hw i _) hρ.le
        (x := (chartBond b.2).1) (B := A) (fun e c => (hA e c).1) (fun e c h => (hA e c).2 h)
        (ν X) (V := R) (fun e c => Real.abs_le_sqrt ((le_mul_of_one_le_left (sq_nonneg _) ha).trans (hνE X e c)))
      refine (abs_sub (f (π X)) (Λ.stepParams.coupling * d X)).trans ?_; rw [abs_mul, abs_of_pos ha0]
      refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ ha0.le)).trans_eq ?_
      unfold K R P₁ P₂; rw [hWd]
      unfold MomentPoint.supportAt; ring!
    refine (moment_le_of_energy_bound hμ F F.continuous_of_finiteDimensional.measurable.aemeasurable hK
      bound Λ.k).congr_le (fun X => ?_) (le_of_eq ?_)
    · simp only [F, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, hπ,
        d, LinearMap.coe_mk, AddHom.coe_mk, hν] <;> rfl
    · unfold K Cw; ring
  let I := Fin 3 × ChartBondIndex Λ.stepParams.side u (fineSide Λ.stepParams.side j (S.data.period Λ.stepParams.side))
  let pos (b : I) := (chartBond b.2).1
  have hsum (f : TorusSite (fineSide Λ.stepParams.side j (S.data.period Λ.stepParams.side) * Λ.stepParams.side) → ℝ)
      (hf : ∀ x, 0 ≤ f x) : ∑ b, f (pos b) ≤ 12 * ∑ x, f x := by
    unfold pos I; rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast
    exact (mul_le_mul_of_nonneg_left (sum_chartBond_le (u := u) f hf) (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by ring)
  have hg (b b' : I) : |fluctuationCov Λ.stepParams.coupling Λ.stepParams.side 1 u
        (fineSide Λ.stepParams.side j (S.data.period Λ.stepParams.side)) b b'| ≤
        Hc * Real.exp (-(2 * c₂ * (TorusFields.supDist (pos b) (pos b') : ℝ))) := by
    unfold fluctuationCov; split_ifs
    · simpa only [inv_one, one_mul] using!
        (f₂ S u _ hm64 b.2 b'.2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    · rw [abs_zero]; positivity
  -- The product estimate accepts zero bounds, including empty supports.
  refine ⟨fun i b => Cw * W i b.2, hmom, fun i i' hne => ?_⟩
  have hT := sum_weights_kernel_le pos hsum hCw0 hδ hδ1 hδ2 hHc0 hg (S.supportAt u
    (fineSide Λ.stepParams.side j (S.data.period Λ.stepParams.side) * Λ.stepParams.side) i) (S.supportAt u
    (fineSide Λ.stepParams.side j (S.data.period Λ.stepParams.side) * Λ.stepParams.side) i') (hdist _ hN i i' hne)
  simp only [pos, ← hWd] at hT
  have hc1 := hcard u hus _ hN i; have hc2 := hcard u hus _ hN i'
  have e1 : Real.exp (-(δ * (Λ.d / 2 * (Λ.stepParams.side : ℝ) ^ (S.data.scaleLevel - u) - 1))) =
      Real.exp δ * Real.exp (-(δ * Λ.d / 2 * (Λ.stepParams.side : ℝ) ^ (S.data.scaleLevel - u))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcc := mul_le_mul hc1 hc2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hc1)
  rw [← sq, mul_pow, ← pow_mul,
    show 4 * (S.data.scaleLevel - u) * 2 = (S.data.scaleLevel - u) * 8 by ring, pow_mul] at hcc
  rw [if_true, abs_of_nonneg hKc]; refine hT.trans ((mul_le_mul_of_nonneg_right hcc (by positivity)).trans_eq ?_)
  unfold Kc; rw [e1]; ring
end YangMills.Construction.MomentLaw
