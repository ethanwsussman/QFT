import YangMills.Response.Observables.ScoredPriceReturnsProof
import YangMills.Response.Frames.ColdExpansionIsAnExpansionBelow
import YangMills.Response.Coupling.DensityOfTheStepAtParametersProof
namespace YangMills.Construction.ClusterExpansionOfAStep
open YangMills.Construction.StepSettings YangMills.Construction.RenormalizationStepParameters YangMills.Construction.TorusLumps YangMills.Construction.StepFloors
open WeightedResponses ResponseInTheExpansion
theorem imageHasHullExpansionPrice_holds (hComp : scoredComponentPriceBound)
    (hExp : ClassExponentLePrice) (hOnParameters : ParameterChoiceMeetsClassSum) : ImageHasHullExpansionPrice := by
  obtain ⟨r, hr, H⟩ := CoarseScore.priceBoundsScore_coarse hComp hExp hOnParameters
  refine ⟨r, hr, fun T hT hrt => ?_⟩
  obtain ⟨y₀, h⟩ := H T hT hrt 0 le_rfl; refine ⟨y₀, fun y hy R hOn hforms hshift hmove hL => ?_⟩
  have hzero (w : CoarseLabel R.labels.Ω R.params.side) : coarseLabelScore 0 (fun _ => 0) w = 0 := by
    cases w with
    | inl => rfl
    | inr st =>
      simp only [coarseLabelScore, zero_add]
      exact Finset.sum_eq_zero fun o _ => by cases st.siteLabel o <;> rfl
  have hp := h y hy R hOn hforms hshift hmove (fun _ => 0) (PriceBoundsScore.zero_of_hull hOn.isStep.1.2) hL
  rw [funext hzero] at hp; refine ⟨fun n _ hn V Y ω P hY hP hoff => ?_⟩
  simpa only [Finset.sum_const_zero, Real.exp_zero, mul_one] using hp.price n hn V Y ω P hY hP hoff
end YangMills.Construction.ClusterExpansionOfAStep
namespace YangMills.Construction.ClusterExpansionOfAStep
open BlockAverages ColdStepAtMirrorFrames StepSettings TorusLumps TorusFields RenormalizationStepParameters ShareFamilies
theorem floor_bounds_of_le {C CE G Ct S X A Bh Rm : ℝ} (hCE : 0 ≤ CE) (hCt : 0 ≤ Ct) (hS : 0 ≤ S)
    (hC1 : CE * G ≤ C) (hC2 : CE ≤ C) (hC3 : 2 * Ct ≤ C) (hC4 : 2 * S ≤ C) (hC5 : 4 ≤ C)
    (hX : 0 ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ Bh) (hR : 0 ≤ Rm) {M : ℝ} (hy : C * X + (C * A + Bh) * C + Rm ≤ M) :
    CE * X * G + 2 * (Ct * A) + 2 * (2 * Bh) ≤ M ∧ CE * X + (Ct * A + 2 * Bh) * S ≤ M := by
  have hC : 0 ≤ C := hCE.trans hC2
  have hCA := le_mul_of_one_le_right (mul_nonneg hC hA) (show 1 ≤ C by linarith)
  have hterm : Ct * A * S ≤ C * A * C :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hA) (by linarith) hS (mul_nonneg hC hA)
  constructor
  · linarith only [hy, hR, hCA, mul_le_mul_of_nonneg_right hC1 hX,
      mul_le_mul_of_nonneg_right hC3 hA, mul_le_mul_of_nonneg_left hC5 hB]
  · linarith only [hy, hR, hterm, mul_le_mul_of_nonneg_right hC2 hX, mul_le_mul_of_nonneg_left hC4 hB]
theorem imageCarriesItsNumber_holds (h1 : TorusLumps.CurvatureCoefficientOfSum)
    (h2 : ClusterExpansionOfAStep.ExpansionDensityBoundsOfColdStep)
    (h3 : ColdStepAtMirrorFrames.ColdExpansionRegular) (h4 : ClusterExpansionOfAStep.HotFactorization)
    (h5 : StepSettings.ColdImageFactorsThroughColdStep)
    (h7 : ClusterExpansionOfAStep.LogIntegralEqSumActivity) (h8 : TorusLumps.KernelImageIsDensity)
    (h9 : ShareFamilies.LevelSharesFormCurvatureFamily) (h10 : ShareFamilies.LevelSharesHaveUnitCurvatureForm)
    (h12 : TorusLumps.PotentialSumsFinite) : ClusterExpansionOfAStep.ImageCarriesItsNumber := by
  obtain ⟨r, hr, bounds⟩ := AtSmallStepRate.and h5 (AtSmallStepRate.and h4 h7)
  refine ⟨r, hr, fun T hD hC hrt => ?_⟩
  obtain ⟨hc, ⟨yh, Hh⟩, ys, Hs⟩ := bounds T hD hrt; obtain ⟨yc, Hc⟩ := hc hC
  obtain ⟨-, -, -, -, -, hS0, hG1⟩ := h12 T.rt T.n₁ hD.rt_pos (hD.fits T.floorMin le_rfl).n₁_pos
  have hCE := hD.CE_pos; have hCt := hD.Ct_pos
  have hCs := hD.Cs_pos
  set G := weightGrowthSup T.rt T.n₁ with hGd; set S := potentialWeightSum T.rt T.n₁ with hSd
  set C : ℝ := T.CE * G + T.CE + 2 * T.Ct + 2 * S + 4 + (4 * T.n₀ + 2 ^ 16) with hCd
  have hCEG : 0 ≤ T.CE * G := mul_nonneg hCE.le (by linarith)
  obtain ⟨yf, Hf⟩ := StepFloors.eventuallyAbove T hD C 1 (by rw [hCd]; linarith) one_pos
  refine ⟨max (max (max yh ys) yc) (max yf (max T.floorMin T.yC)), fun y hy R hR hArr => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨⟨b1, b2⟩, b3⟩, b5, b6, b7⟩ := hy
  have hHot := Hh y b1 R hR hArr
  have hSum := Hs y b2 R hR; have hCI := Hc y b3 R hR
  rcases R with ⟨ℓ, t, x, x', D, f, Λ, Dq, Φ, φ, ρA, p⟩
  obtain ⟨hL, hρ, hp, hxy, hstep⟩ := hR; change ℓ = T.stepParameters y at hL
  change ρA = T.ρA at hρ; change p = T.cutoff at hp
  change y ≤ x at hxy; subst hL hρ hp
  set R : StepSetup := ⟨T.stepParameters y, t, x, x', D, f, Λ, Dq, Φ, φ, T.ρA, T.cutoff⟩ with hRd
  obtain ⟨hCold, hHull⟩ := hstep.1; have hF : (T.stepParameters y).Admissible := hD.fits y b6
  have hy1 : 1 ≤ y := hF.y₁_ge; have hxpos : 0 < x := by linarith
  obtain ⟨c, nss, ⟨-, hc2, hc3, -, -, -, hc7, -⟩, hDA⟩ := hC
  have hSD : ColdStepDensityConditions T.coupling c.ρA (T.threshold / 64) c.lam x T.threshold
      T.rt (T.rt / 2 ^ 10) c.δ₂ T.E T.E₃ T.Ct T.Cs T.CE
      T.side t T.n₀ T.cutoff (localFamilyOfDensity f)
      (interactionFamily T.coupling c.ρA (T.threshold / 64) c.lam x (frameRadius x) T.cutoff (localFamilyOfDensity f))
      (expansionFamily T.coupling c.ρA (T.threshold / 64) x (frameRadius x) T.cutoff (localFamilyOfDensity f))
      (frameFamily T.coupling c.ρA x (frameRadius x)) :=
    hDA T.yC le_rfl t x (b7.trans hxy) (localFamilyOfDensity f) (h3 (T.stepParameters y) t x D f hF rfl hCold)
  rw [hc2, hc3, hc7] at hSD
  obtain ⟨hsmall, hdisp⟩ := hHot
  obtain ⟨hLs, hfour⟩ : HasLimitSecondDeriv (coldExpansionDensity R) ∧
      ExpansionDensityBounds (T.stepParameters y) T.Cs T.CE
      (T.Ct * x * Real.exp (-(T.δc / 8 * R.frameReach)))
      (2 * Real.exp (-(T.gasRate * x / 2))) x (coldInteractionDensity R T.lam) (coldExpansionDensity R)
      (coldFrameDensity R) R.blockDensity :=
    h2 (T.stepParameters y) hF rfl t T.coupling T.ρA (T.threshold / 64) T.lam x T.δc T.Ct T.Cs T.CE
      (Real.exp (-(T.gasRate * x / 2))) T.cutoff
      (localFamilyOfDensity f) _ _ _ R.blockDensity (Real.exp_pos _).le hSD hsmall
  obtain ⟨hfam, hcarA, hsumA⟩ := h9 T hD y b6 t
  have hform := h10 T hD t; have hσ := hD.σ_pos
  have cold98 : ∀ (n : ℕ) (V : TorusField n), IsCold T.threshold V → IsCold (9 / 8 * T.threshold) V :=
    fun n V hV a μ ν h => lt_of_lt_of_le (hV a μ ν h) (by linarith)
  have hdisplay : ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ V : TorusField n, IsCold T.threshold V → ∑ z, centered (sumOfFour
    (coldInteractionDensity R T.lam) (coldExpansionDensity R) (coldFrameDensity R) R.blockDensity) n z V = Real.log
    (kernelImage (T.stepParameters y) x D n V) - Real.log (kernelImage (T.stepParameters y) x D n (trivialField n)) +
    x * actionAtLevel (T.stepParameters y).coupling (T.stepParameters y).side (t + 1) Finset.univ V := by
    intro n _ hn V hV; have : NeZero (n * T.side) := ⟨mul_ne_zero (NeZero.ne n) (NeZero.ne T.side)⟩
    have hLpos : 1 ≤ T.side := Nat.pos_of_ne_zero (NeZero.ne T.side)
    have hD1 : 0 < D (n * T.side) (trivialField (n * T.side)) :=
      hCold.positive (n * T.side) (hn.trans (Nat.le_mul_of_pos_right n hLpos)) _ (SharedProofs.trivialField_isCold hσ _)
    have hΦ (W : TorusField n) (hW : IsCold T.threshold W) : ∑ z, sumOfFour (coldInteractionDensity R T.lam)
      (coldExpansionDensity R) (coldFrameDensity R) R.blockDensity n z W = Real.log
      (kernelImage (T.stepParameters y) x D n W) - Real.log (D (n * T.side) (trivialField (n * T.side))) +
      x * ∑ z, levelShareFamily T.coupling T.side (t + 1) n z W -
      (Fintype.card (TorusSite n) : ℝ) * R.coldBlockConstant T.lam := by
      obtain ⟨hci, -, hlog⟩ := hdisp n hn W hW
      obtain ⟨hSet, hcd⟩ := hCI n hn W (cold98 n W hW)
      have hz := hSum n hn (coldChartSetting R W) hSet
      have hprod : coldImageIntegral R W = D (n * T.side) (trivialField (n * T.side)) *
          ∫ η, (coldChartSetting R W).cutoffProduct η * Real.exp (-(coldChartSetting R W).potential η) := rfl
      have hI : 0 < ∫ η, (coldChartSetting R W).cutoffProduct η * Real.exp (-(coldChartSetting R W).potential η) := by
        rw [hprod] at hci; exact (mul_pos_iff_of_pos_left hD1).mp hci
      have hshare (Y) : levelShareFamily T.coupling T.side (t + 1) n Y W =
          StepCosts.levelShare T.coupling T.side (t + 1) Finset.univ Y W := dif_neg (NeZero.ne n)
      have hsplit (Y) : coldInteractionDensity R T.lam n Y W + coldExpansionDensity R n Y W +
        coldFrameDensity R n Y W = (coldChartSetting R W).blockActivity T.lam Y +
        x * StepCosts.levelShare T.coupling T.side (t + 1) Finset.univ Y W - R.coldBlockConstant T.lam := (hcd Y).symm
      simp only [sumOfFour, hsplit, hshare, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [hlog, hprod, Real.log_mul hD1.ne' hI.ne', hz]; ring
    have s1 (h : LocalDensity) : ∑ z, centered h n z V = ∑ z, h n z V - ∑ z, h n z (trivialField n) := by
      simp only [centered, Finset.sum_sub_distrib]
    have hA := hsumA n hn V hV; rw [s1] at hA
    rw [s1, hΦ V hV, hΦ (trivialField n) (SharedProofs.trivialField_isCold hσ n)]
    show _ = _ + x * actionAtLevel T.coupling T.side (t + 1) Finset.univ V; rw [← hA]; ring
  have hrange : 4 * T.n₀ + 2 ^ 16 ≤ clusterRange x := by
    have h0 := (Hf x (b5.trans hxy)).range_ge
    suffices h1' : ((4 * T.n₀ + 2 ^ 16 : ℕ) : ℝ) ≤ clusterRange x by exact_mod_cast h1'
    · refine le_trans ?_ h0; push_cast
      rw [hCd]; linarith
  have hRow : HasExpansion (T.stepParameters y) t x D := ⟨hArr, f, hCold, Λ, Dq, Φ, φ, hHull⟩
  have hcar : SumInvariantUnderIsometries (T.stepParameters y)
      (sumOfFour (coldInteractionDensity R T.lam) (coldExpansionDensity R) (coldFrameDensity R) R.blockDensity) := by
    intro n _ hn g W W' hW hW' hCar
    have arr := (h8 (T.stepParameters y) hF t x D hxpos hrange hRow n hn).2.2.2.2 g W W' hCar
    rw [hdisplay n hn W' hW', hdisplay n hn W hW, arr]
    show _ + x * actionAtLevel T.coupling T.side (t + 1) Finset.univ W' =
      _ + x * actionAtLevel T.coupling T.side (t + 1) Finset.univ W
    rw [← hsumA n hn W hW, ← hsumA n hn W' hW', hcarA n hn g W W' hW hW' hCar]
  have hfl := (Hf x (b5.trans hxy)).error_sum
  have hX : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hxpos.le _
  have hAe : 0 ≤ x * Real.exp (-(T.δc / 8 * R.frameReach)) := mul_nonneg hxpos.le (Real.exp_pos _).le
  have hBe : 0 ≤ Real.exp (-(T.gasRate * x / 2)) := (Real.exp_pos _).le
  have hRm : 0 ≤ x ^ C * Real.exp (-(1 * (clusterRange x : ℝ))) :=
    mul_nonneg (Real.rpow_nonneg hxpos.le _) (Real.exp_pos _).le
  have hfl' : C * x ^ (-(1 / 2 : ℝ)) + (C * (x * Real.exp (-(T.δc / 8 * R.frameReach))) +
      Real.exp (-(T.gasRate * x / 2))) * C + x ^ C * Real.exp (-(1 * (clusterRange x : ℝ))) ≤
        min 1 (T.E / 64) := by rwa [← mul_assoc]
  obtain ⟨ns1, ns2⟩ := floor_bounds_of_le (C := C) (CE := T.CE) (G := G) (Ct := T.Ct) (S := S) hCE.le
    hCt.le hS0
    (by rw [hCd]; linarith) (by rw [hCd]; linarith) (by rw [hCd]; linarith) (by rw [hCd]; linarith)
    (by rw [hCd]; linarith) hX hAe hBe hRm hfl'
  have eε : T.Ct * x * Real.exp (-(T.δc / 8 * R.frameReach)) =
      T.Ct * (x * Real.exp (-(T.δc / 8 * R.frameReach))) := mul_assoc _ _ _
  have hε0 : 0 ≤ T.Ct * x * Real.exp (-(T.δc / 8 * R.frameReach)) := eε.symm ▸ mul_nonneg hCt.le hAe
  have hfloor : T.CE * x ^ (-(1 / 2 : ℝ)) + (T.Ct * x * Real.exp (-(T.δc / 8 * R.frameReach)) +
      2 * Real.exp (-(T.gasRate * x / 2))) * potentialWeightSum (T.stepParameters y).rt (T.stepParameters y).n₁ ≤ 1 :=
    eε.symm ▸ ns2.trans (min_le_left _ _)
  obtain ⟨hform4, hsize, herr⟩ := h1 (T.stepParameters y) hF T.Cs T.CE _ _ x _ _ _ _ hCs.le hCE.le hε0
    (by positivity) hxpos hfour hLs hcar hfloor
  refine ⟨?_, herr⟩
  refine ⟨hF, hfour, fun n _ hn V hV => (hdisp n hn V hV).2.1, hdisplay, hfam, hsumA, hform4, hform, hsize,
    hCs.le, hCE.le, ?_, hxpos.le, hε0, by positivity, rfl, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, hN, -⟩ := hD.chain
    exact (hN 0).le.trans (le_trans (le_max_left _ _) (le_max_left _ _))
  · show T.E ≤ T.E / T.η₃
    exact (le_div_iff₀ hD.η₃_pos).mpr (mul_le_of_le_one_right (hF.E_pos : 0 < T.E).le hD.η₃_le)
  · have := ns1.trans (min_le_right _ _)
    show T.CE * x ^ (-(1 / 2 : ℝ)) * G + 2 * (T.Ct * x * Real.exp (-(T.δc / 8 * R.frameReach))) +
      2 * (2 * Real.exp (-(T.gasRate * x / 2))) ≤ T.E / 64
    exact eε.symm ▸ this
end YangMills.Construction.ClusterExpansionOfAStep
