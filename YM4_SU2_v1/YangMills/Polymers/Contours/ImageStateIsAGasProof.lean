import YangMills.Polymers.Contours.MassOfASetting
import YangMills.Polymers.Contours.CalculusOfASplit
open scoped Classical
set_option linter.unusedSectionVars false
open MeasureTheory
noncomputable section
namespace YangMills.Construction.ClusterExpansionOfAStep
namespace GasExpansion
variable {R : StepSettings.StepSetup} {n : ℕ} [NeZero n]
instance (G : StepGas.GasGround R n) (A : Finset (TorusFields.TorusSite n)) (i : G.GasSpin) :
    SigmaFinite (open Classical in if i.1.Touches A then 0 else G.spinStateMeasure i) := by
  split_ifs <;> infer_instance
theorem measure_pi_eq_zero_of_eq_zero {I : Type} [Fintype I] {S : I → Type} [∀ i, MeasurableSpace (S i)]
    (μ : ∀ i, Measure (S i)) [∀ i, SigmaFinite (μ i)] (i : I) (h : μ i = 0) : Measure.pi μ = 0 := by
  rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])
end GasExpansion
open GasExpansion in
theorem caseMassEqGasMass_of_families
    (hc : GroundCasesAreFamilies) (hf : FamilyCaseSumEqIntegral) : CaseMassEqGasMass := by
  intro T hT; obtain ⟨y₀, hf⟩ := hf T hT
  refine ⟨y₀, fun y hy R hR hx' n _ G hG A F hF hB => ?_⟩
  obtain ⟨hfar, casesEq⟩ := hf y hy R hR hx' n G hG; obtain ⟨c1, c2, c3, c4⟩ := hc R hfar n G hG
  have fam := casesEq F hF hB
  set P := ENNReal.ofReal (R.functional (n * R.params.side) (TorusFields.trivialField (n * R.params.side))) *
    ENNReal.ofReal (∏ X ∈ TorusLumps.chainComponents R.nextRange G.state.1,
      StepSettings.coarseFactor G.coarse G.state X) with hP
  set S : Finset (Finset G.GasSpin) :=
    Finset.univ.filter fun Γ => G.IsPairwiseFarApart Γ ∧ ∀ i ∈ Γ, ¬ i.1.Touches A with hS
  have gas : G.gasMass A F = ∑ Γ ∈ S, ∫⁻ τ, G.gasIntegrand F (TorusLumps.valuesOn Γ τ)
      ∂Measure.pi (fun i : Γ => G.spinStateMeasure i) := by
    unfold StepGas.GasGround.gasMass
    have e : G.referenceMeasure A = fun i => TorusLumps.withNoneMeasure
        (if i.1.Touches A then (0 : Measure (G.SpinState i)) else G.spinStateMeasure i) := by
      funext i
      by_cases h : i.1.Touches A <;>
        simp [StepGas.GasGround.referenceMeasure, StepGas.GasGround.referenceMeasureOff, h, TorusLumps.withNoneMeasure]
    rw [e, TorusLumps.WithNoneProduct.pi_withNone_eq_sum_supports, lintegral_finsetSum_measure, hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Γ _ => ?_
    rw [lintegral_map hB (TorusLumps.WithNoneProduct.measurable_valuesOn Γ)]
    by_cases hΓ : G.IsPairwiseFarApart Γ
    · by_cases ht : ∀ i ∈ Γ, ¬ i.1.Touches A
      · rw [if_pos ⟨hΓ, ht⟩]
        suffices (fun i : Γ => (if i.1.1.Touches A then (0 : Measure (G.SpinState i.1))
            else G.spinStateMeasure i.1)) = fun i : Γ => G.spinStateMeasure i.1 by simp only [this]
        · funext i; rw [if_neg (ht i.1 i.2)]
      · rw [if_neg fun h => ht h.2]; push Not at ht; obtain ⟨i, hi, hti⟩ := ht
        rw [measure_pi_eq_zero_of_eq_zero _ (⟨i, hi⟩ : Γ) (by simp [hti])]; simp
    · rw [if_neg fun h => hΓ h.1]; simp [StepGas.GasGround.gasIntegrand, SpinFamilies.isAdmissible_valuesOn, hΓ]
  have cases : G.caseMass A F = ∑ Γ ∈ S, ∑ b : StepCosts.BaseChoice R.params.side n,
      G.caseIntegral F (G.familyBadBonds Γ) (G.familySites Γ) b := by
    rw [StepGas.GasGround.caseMass, ← Finset.sum_product']; symm
    refine Finset.sum_of_injOn (fun Γ => (G.familyBadBonds Γ, G.familySites Γ)) ?_ ?_ ?_ ?_
    · intro Γ hΓ Γ' hΓ' e; have h1 := (Finset.mem_filter.mp hΓ).2.1
      exact c2 Γ Γ' h1 ((Finset.mem_filter.mp hΓ').2.1) (congrArg Prod.fst e) (congrArg Prod.snd e)
    · intro Γ hΓ
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powerset, Finset.mem_univ, and_true]
      exact c1 Γ (Finset.mem_filter.mp (Finset.mem_coe.mp hΓ)).2.1
    · rintro ⟨bad, Yt⟩ hm hn
      have hbad : bad ⊆ StepSettings.markedBonds R G.cut := Finset.mem_powerset.mp (Finset.mem_product.mp hm).1
      if ho : G.CaseAvoids A bad Yt then ?pos else simp only [if_neg ho]
      · simp only [if_pos ho]; refine Finset.sum_eq_zero fun b _ => ?_
        unfold StepGas.GasGround.caseIntegral
        suffices ∀ W (ν : G.state.unlabelled Yt → R.labels.Ω), G.caseIntegrand F bad Yt b W ν = 0 by simp [this]
        · intro W ν; unfold StepGas.GasGround.caseIntegrand; rw [if_neg]
          rintro ⟨t1, t2⟩; obtain ⟨Γ, g1, g2, g3⟩ := c4 bad Yt b W ν hbad t1 t2
          apply hn; refine ⟨Γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g1, ?_⟩, by rw [g2, g3]⟩
          rw [g2, g3] at ho; exact (c3 Γ A g1).mp ho
    · intro Γ hΓ; obtain ⟨g1, g2⟩ := (Finset.mem_filter.mp hΓ).2
      simp only [if_pos ((c3 Γ A g1).mpr g2)]
  rw [cases, gas, Finset.mul_sum]; exact Finset.sum_congr rfl fun Γ hΓ => fam Γ (Finset.mem_filter.mp hΓ).2.1
end YangMills.Construction.ClusterExpansionOfAStep
end
namespace YangMills.Construction.CoarseGas
open YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.StepSettings YangMills.Construction.StepGas YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.RenormalizationStepParameters YangMills.Construction.Dobrushin YangMills.Construction.ClusterExpansionOfAStep
theorem _root_.YangMills.Construction.StepGas.GasGround.coarseFactorProduct_pos
    {R : StepSetup} {n : ℕ} [NeZero n] (G : GasGround R n) (hG : G.IsCanonicalGround)
    (hrow : R.HasExpansions) (hcut : IsCutoff R.ballRadius R.barrierFn) :
    0 < ∏ X ∈ chainComponents R.nextRange G.state.1, coarseFactor G.coarse G.state X := by
  rcases hG with h | h
  · simp [h.state_empty, chainComponents]
  exact Finset.prod_pos fun X hX => lt_of_le_of_ne
    (CoarseFactorLocality.coarseFactor_bounds hrow h.isBlockSide.mul_side hcut _ _ X).1 (h.factor_ne_zero X hX).symm
theorem groundGasPartition_holds (hC : SettingMassEqIntegral) (hS : FamilyAdmissionAtParameters) (hP : CaseMassEqGasMass)
    (hW : GasIsActivityBounded) : GroundGasPartition := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hC hW) ?_; rintro T hT ⟨⟨yc, hc⟩, ⟨yw, hwt⟩⟩
  obtain ⟨y₁, h1⟩ := hS T hT; obtain ⟨y₃, h3⟩ := hP T hT
  refine ⟨max (max yc yw) (max y₁ y₃), fun y hy R hOn hx n _ G hG => ?_⟩; simp only [max_le_iff] at hy
  obtain ⟨⟨eyc, eyw⟩, ey₁, ey₃⟩ := hy; have ha := h1 y ey₁ R hOn n G hG
  have hset : G.groundSetting.IsAdmissible := ha.of_weight _ _ ha.weight_empty
  have hn₀ : T.n₀ ≤ n := hOn.n₀_eq ▸ StepGas.GasGround.canonical_side_le hG
  obtain ⟨-, hp, hm⟩ := hc y eyc R hOn n hn₀ _ hset
  have hw := hwt y eyw R hOn hx n G hG fun _ => False
  have hv : G.pairConstraint.IsAdmissible G.allVacant := fun i j _ => Or.inl rfl
  let F : CaseFunctional R n := fun _ _ _ _ _ => 1
  have hint : G.gasIntegrand F = G.pairConstraint.weightDensity G.weight :=
    funext fun σ => by
      simpa only [F, ENNReal.ofReal_one, one_mul] using G.gasIntegrand_labelFactor
        (G.settingMass_ne_top_of_weight_pos hw.pos_of_admissible) (fun _ _ => 1) σ
  have hmeas := hw.measurable_weightDensity; refine ⟨hset, hw.pos_of_admissible _ hv, ?_, hmeas, fun A => ?_⟩
  · rw [GasGround.coldWeight, GasGround.weight, if_pos hv, G.familyOf_allVacant]
    exact (congrArg ENNReal.toReal hm).trans (ENNReal.toReal_ofReal hp.le)
  have he := h3 y ey₃ R hOn hx n G hG A F isCaseFunctional_one (hint.symm ▸ hmeas)
  unfold GasGround.gasMass at he; rwa [hint] at he

theorem coarseStateGasStatement_holds (hGas : GroundGasPartition) : coarseStateGasStatement := by
  refine AtSmallStepRate.mono hGas ?_; rintro T hT ⟨y₀, h⟩
  refine ⟨y₀, fun y hy R hOn hx n _ G hG => ?_⟩
  obtain ⟨hs, hp, hc, -, hpart⟩ := h y hy R hOn hx n G hG
  let F : CaseFunctional R n := fun _ _ _ _ _ => 1
  have hcm : G.caseMass ∅ F = coarseStateMass R G.cut G.coarse G.state := by
    rw [GasGround.caseMass_empty_eq]
    refine Finset.sum_congr rfl fun bad _ => Finset.sum_congr rfl fun Yt _ => Finset.sum_congr rfl fun b _ => ?_
    simp [GasGround.caseIntegral, GasGround.caseIntegrand, F]
  have hsum : coarseStateMass R G.cut G.coarse G.state = ENNReal.ofReal (R.functional (n * R.params.side)
    (trivialField (n * R.params.side))) * ENNReal.ofReal (∏ X ∈ chainComponents R.nextRange G.state.1,
    coarseFactor G.coarse G.state X) * G.partitionFunction ∅ := hcm.symm.trans (hpart ∅)
  have hside := TorusLumps.IsBlockTorusSide.of_coarse_floor (StepGas.GasGround.canonical_side_le hG)
  have hΦ := (G.coarseFactorProduct_pos hG hOn.isStep.1 (hOn.cutoff_at_ball hT)).le
  have hD := (hOn.functional_trivial_pos hT hside.coarse_floor).le
  refine ⟨hs, hp, hc, hsum, ?_⟩; unfold coarseStateWeight GasGround.xi
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hD, ENNReal.toReal_ofReal hΦ]
  field_simp
end YangMills.Construction.CoarseGas
