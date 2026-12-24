import YangMills.Response.Contours.PriceOnLabelSlicesProof
open MeasureTheory
namespace YangMills.Construction.ResponseInTheExpansion
open scoped Classical
open ClusterExpansionOfAStep BlockAverages LumpContours ColdStepAtMirrorFrames StepSettings TorusLumps TorusFields StepGas
  KeptRegion RenormalizationStepParameters StepCosts StepEnergy StepFactors StepFloors ImageDensities SliceStates
  BlockPlaces BlockOffsets WeightedResponses
open ClusterExpansionOfAStep.ComponentPrice (nearDensityBound_of lintegral_slice_weighted_le
  sliceWeightedIntegrand guarded_product stateDensity_eq surplus_le exponent_le_sub natPow_mul_ofReal_exp_le)
private theorem sum_coarseLabelScore_shape {ι Ω : Type} {L : ℕ} [Fintype ι] (s₁ : ℝ) (s : Ω → ℝ)
    (σ : ι → Option (BlockShape L)) (g : ShapeLinkData σ) (u : ShapeLabelData Ω σ) : ∑ y : ι, coarseLabelScore s₁ s
    (labelsOfShapes σ (u, g) y) = s₁ * (Fintype.card ι : ℝ) + ∑ p : (Σ y, storedOffsets (σ y)), s (u p) := by
  have one (sh : Option (BlockShape L)) (a : storedOffsets sh → Ω) (b : storedBonds sh → UnitQuaternion) :
      coarseLabelScore s₁ s (labelOfShape sh (a, b)) = s₁ + ∑ o, s (a o) := by
    rcases sh with _ | sh
    · simp [labelOfShape, coarseLabelScore, storedOffsets]
      exact Finset.sum_eq_zero fun o _ => (Finset.notMem_empty o.1 o.2).elim
    · simp only [labelOfShape, coarseLabelScore, markOfShape]; congr 1
      refine Eq.trans ?_ (Finset.sum_attach_eq_sum_dite (storedOffsets (some sh)) fun o => s (a o)).symm
      refine Finset.sum_congr rfl fun o _ => ?_
      by_cases ho : o ∈ sh.2.2.1 <;> simp [storedOffsets, ho]
  simp only [labelsOfShapes, one, Finset.sum_add_distrib, Fintype.sum_sigma, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm _ s₁]
theorem scoredComponentPriceBound_proof (hLab : CoarseLabelMeasureByShapes)
    (h5 : StepSettings.DensitySumNearComponentsBound) (h6 : ClusterExpansionOfAStep.NearPotentialLeEnergy)
    (hint : ClusterExpansionOfAStep.LocalIntegralLeBallVolume) (hE : ClusterExpansionOfAStep.EnergyAndFrameBounds)
    (h72 : ClusterExpansionOfAStep.ActivityNearLevelShare) (hgas : StepGas.LogPartitionEqSumDensities)
    (hsh : ClusterExpansionOfAStep.LevelShareBounded)
    (hA : StepSettings.coarseStateGasStatement) (hB : StepGas.HullStateIsHotCase)
    (hC : StepFactors.AttachedUnionFactorBound) : scoredComponentPriceBound := by
  obtain ⟨⟨r5, hr5, H5⟩, ⟨r72, hr72, H72⟩, ⟨rg, hrg, Hg⟩, ⟨rA, hrA, HA⟩⟩ := h5, h72, hgas, hA
  refine ⟨fun c => min (r5 c) (min (r72 c) (min (rg c) (rA c))),
    fun c => lt_min (hr5 c) (lt_min (hr72 c) (lt_min (hrg c) (hrA c))), @fun T hT hrt s₁ hs₁ => ?_⟩
  obtain ⟨hrt5, ⟨hrt72, ⟨hrtg, hrtA⟩⟩⟩ := (le_min_iff.mp hrt).imp id (fun h => (le_min_iff.mp h).imp id le_min_iff.mp)
  obtain ⟨C5, y5, hC5, F5⟩ := H5 T hT hrt5
  obtain ⟨C6, y6, hC6, F6⟩ := h6 T hT; obtain ⟨yE, FE⟩ := hE T hT
  obtain ⟨C8, y8, hC8, F8⟩ := H72 T hT hrt72
  obtain ⟨yG, FG⟩ := Hg T hT hrtg; obtain ⟨yA, FA⟩ := HA T hT hrtA
  obtain ⟨Ash, hAsh, FS⟩ := hsh T hT
  obtain ⟨yB, FB⟩ := hB T hT; obtain ⟨yC, FC⟩ := hC T hT
  obtain ⟨yF, FF⟩ := StepFloors.eventuallyAbove T hT 1 1 one_pos one_pos
  have hBpos : 1 ≤ T.B := hT.B_ge
  set lc : ℕ := blockDataCount T.side with hlc
  set CE : ℝ := C5 + C6 + 4 * (T.side : ℝ) ^ 4 * |Real.log (liePointBallVolume T.ballRadius)| + 2 +
    2 * T.B * Ash + 2 * C8 + |Real.log (lc : ℝ) + s₁| with hCE
  refine ⟨CE, max (max (max y5 y6) (max yE y8)) (max (max yG yA) (max (max yB yC) (max yF T.floorMin))), by positivity, ?_⟩
  intro y hy R hOn hforms hx'eq hmv s hsc n _ hn V Y ω P hhull hP hoth M hM; have hlet := hOn.params_eq
  simp only [max_le_iff] at hy; obtain ⟨⟨⟨a5, a6⟩, aE, a8⟩, ⟨aG, aA⟩, ⟨aB, aC⟩, aF, a0⟩ := hy
  have hxF := FF R.coupling (aF.trans hOn.le_coupling)
  have hBe : R.params.B = T.B := by rw [hlet]; rfl
  have hLe : R.params.side = T.side := by rw [hlet]; rfl
  have hmv' : |R.nextCoupling - R.coupling| ≤ 2 * T.B := by rw [← hBe]; exact hmv
  have y9 := hxF.stable_nearby.2 R.nextCoupling hmv'
  obtain ⟨hx3, hlog1⟩ := StepFloors.floor_lower_bounds hT hxF
  have hr16 : 2 ^ 16 ≤ R.range := by have := hforms.range_ge_base; omega
  have hch : 0 ≤ T.gasRate := hT.gasRate_pos.le
  have hset : ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround → G.groundSetting.IsAdmissible :=
    fun n _ G hG => (FA y aA R hOn y9.2.1 n G hG).1
  have hnb := nearDensityBound_of hOn hforms hmv' (zero_le_one.trans hlog1) hint hC5.le
    hC6.le hC8.le hAsh.le (F5 y a5 R hOn) (F6 y a6 R hOn)
    (FE y aE R hOn).1 (FB y aB R hOn hforms) hset
    (fun n _ G hG Y => by
      have h := (FG y aG R hOn y9.2.1 n G hG).2 Y; refine ⟨h.1, h.2.trans (Real.exp_le_one_iff.mpr ?_)⟩
      have : 0 ≤ T.gasRate * R.coupling := mul_nonneg hch (by linarith)
      linarith)
    (fun n _ hn s hs Y => FS y R a0 hlet n hn s hs Y)
    (fun n _ hn s hs c Y hc ho => ((F8 y a8 R hOn n hn s hs).1 c Y hc ho).1)
    (fun n _ hn => by
      obtain ⟨hc, hcore, hsupport⟩ := trivialFieldColdGround (R := R) (n := n) hforms.admissible
        (by rw [hOn.n₀_eq]; exact hn)
      exact ⟨Or.inl hc, (F8 y a8 R hOn n hn _ (hset n _ (Or.inl hc))).2 hcore rfl hsupport⟩)
  have hlcpos : 1 ≤ lc := show 0 < Fintype.card (Option (BlockShape T.side)) from Fintype.card_pos
  have hρe : R.ballRadius = T.ballRadius := hOn.step_ballRadius_eq
  have hLr : (R.params.side : ℝ) = T.side := by rw [hLe]
  have hrR : (1 : ℝ) ≤ (R.range : ℝ) := by exact_mod_cast (show 1 ≤ R.range by omega)
  have hclasscost := surplus_le (Cd := C5) (Cp := C6)
    (D := 4 * (T.side : ℝ) ^ 4 * |Real.log (liePointBallVolume T.ballRadius)|)
    (Bb := 2 * T.B * Ash) (Ca := C8) (l := Real.log (lc : ℝ) + s₁) hC5.le hC6.le (by positivity) (by positivity)
    hC8.le hrR hlog1
  have hDe : 4 * (R.params.side : ℝ) ^ 4 * |Real.log (liePointBallVolume R.ballRadius)| =
      4 * (T.side : ℝ) ^ 4 * |Real.log (liePointBallVolume T.ballRadius)| := by rw [hLr, hρe]
  have hsub : P.biUnion id ⊆ nearSites R.nextRange (P.biUnion id) := fun {z} hz => by
    simp only [nearSites, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨z, hz, ?_⟩; rw [supDist_self]
    have hpos : 0 < R.nextRange := by have := hforms.nextRange_ge; omega
    simpa only [Nat.cast_zero] using (by positivity : (0 : ℝ) < (R.nextRange : ℝ) / 4)
  have hcard : (Fintype.card ↥(P.biUnion id) : ℝ) ≤ ((nearSites R.nextRange (P.biUnion id)).card : ℝ) := by
    rw [Fintype.card_coe]; exact_mod_cast Finset.card_le_card hsub
  have hlab := lintegral_le_of_shapes (R := R) hLab (P.biUnion id)
    (sliceWeightedIntegrand R T.lam (coarseLabelScore s₁ s) n V Y ω P)
    (ENNReal.ofReal (Real.exp (M - Real.log (lc : ℝ) * ((nearSites R.nextRange (P.biUnion id)).card : ℝ))))
    (fun σ g =>
      (lintegral_slice_weighted_le s₁ s (coarseLabelScore s₁ s) hsc hforms hnb (FC y aC R hOn)
        hn V Y ω P hhull hP hoth
        (M - (Real.log (lc : ℝ) + s₁) * ((nearSites R.nextRange (P.biUnion id)).card : ℝ))
        (fun ν W Yt ωt bad b' hh hst => by
          have h := hM ν W Yt ωt bad b' hh hst; unfold componentExponent at h
          exact hDe.symm ▸ exponent_le_sub (by positivity) hclasscost h)
        σ g (sum_coarseLabelScore_shape s₁ s σ g)).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_left hcard hs₁
          linarith))))
  simp only [guarded_product, CoarseFactorLocality.coarseFactorExpansion_eq, stateDensity_eq]
  refine hlab.trans ?_; have hlcE : blockDataCount R.params.side = lc := by rw [hlc, hLe]
  refine hlcE.symm ▸ natPow_mul_ofReal_exp_le hlcpos ?_
  rw [Fintype.card_coe]; exact_mod_cast Finset.card_le_card hsub
end YangMills.Construction.ResponseInTheExpansion
