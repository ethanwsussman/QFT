import YangMills.Expansion.Observables.ManyLevelsOfSeveralSupportsProof
namespace YangMills.Construction.TransfersOffTheWalk
open MeasureTheory
open Dobrushin StepSettings StepGas RenormalizationStepParameters TorusFields TorusLumps WeightedResponses ResponseInTheExpansion FreeEnergies
open scoped Classical
namespace SeveralResponses
section
variable {R : StepSetup} {n : ℕ} [NeZero n]
-- Cases
noncomputable def caseProduct {ι : Type} (J : Finset ι) (X : ι → CaseFunction R n) : CaseFunction R n :=
  fun W Yt ωt bad b => ∏ i ∈ J, X i W Yt ωt bad b

/-- Transfer a product of observables dominated by site scores from a case mean to the gas law. -/
theorem caseProduct_gasMean {ι : Type} {G : GasGround R n} (hgas : GroundCaseMeanIdentities G)
    (hrow : R.HasExpansions) (hn : R.params.n₀ ≤ n)
    (hone : CaseIntegrable R G.cut G.coarse G.state (fun _ _ _ _ _ => 1))
    {J : Finset ι} (X : ι → CaseFunction R n) (sites : ι → Finset (TorusSite (n * R.params.side)))
    {s : R.labels.Ω → ℝ} (hs₀ : ∀ w, 0 ≤ s w) (K : ι → ℝ) (hK : ∀ i, 0 ≤ K i)
    (hm : ∀ i ∈ J, IsMeasurableCaseFunction (liveCaseFunction (X i)))
    (hg : ∀ i ∈ J, IsGaugeInvariantCase (liveCaseFunction (X i)))
    (hb : ∀ i ∈ J, ∀ W Yt ωt bad b, IsLiveState R.params R.coupling R.labelWeight W Yt ωt →
      |X i W Yt ωt bad b| ≤ K i * meanSiteScore s (sites i) Yt ωt)
    (hscore : CaseIntegrable R G.cut G.coarse G.state fun _ Yt ωt _ _ => ∏ i ∈ J, meanSiteScore s (sites i) Yt ωt) :
    let F := caseProduct J X
    let Fl := caseProduct J (fun i => liveCaseFunction (X i))
    let M := fun σ => settingMean (configSetting G σ) (G.badBondsOf σ) Fl
    CaseIntegrable R G.cut G.coarse G.state F ∧ Integrable M (G.gibbsLaw ∅) ∧
      caseMean R G.cut G.coarse G.state F = G.expectation ∅ M := by
  dsimp only
  have hmeas : IsMeasurableCaseFunction (caseProduct J fun i => liveCaseFunction (X i)) :=
    fun Yt bad b => Finset.measurable_fun_prod _ fun i hi => hm i hi Yt bad b
  have hgauge : IsGaugeInvariantCase (caseProduct J fun i => liveCaseFunction (X i)) :=
    fun W Yt ωt bad b u hl h₁ h₂ => Finset.prod_congr rfl fun i hi => hg i hi W Yt ωt bad b u hl h₁ h₂
  have hfl : CaseIntegrable R G.cut G.coarse G.state (caseProduct J fun i => liveCaseFunction (X i)) := by
    refine caseIntegrable_of_domination (G := G) hone (caseIntegrable_const_mul (∏ i ∈ J, K i) hscore) hmeas ?_
    intro W Yt ωt bad b; rw [caseProduct, Finset.abs_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => ?_
    unfold liveCaseFunction; split_ifs with hl
    · exact hb i hi W Yt ωt bad b hl
    · rw [abs_zero]; exact mul_nonneg (hK i) (zero_le_one.trans (one_le_meanSiteScore_of_nonneg hs₀ _ _ _))
  obtain ⟨hintM, heq⟩ := hgas.expectation _ hmeas hgauge hfl
  obtain ⟨hint, hm⟩ := caseMean_congr_live hrow hn (G := caseProduct J X) hfl
    fun _ _ _ _ _ hl => by simp only [caseProduct, liveCaseFunction, if_pos hl]
  exact ⟨hint, hintM, hm.trans heq⟩
end
private theorem add_le_combined_bound {Ca Cb p S K N' d₁ d₂ ε : ℝ} (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (hp : 1 ≤ p) (hS : 1 ≤ S) (hK : 0 ≤ K) (hN : 0 ≤ N') (hd₁ : 0 ≤ d₁) (h₁ : d₁ ≤ d₂) (hε : ε ≤ 1) :
    Ca * p * S * d₁ * K * (Real.exp (p * ε) * N') + Cb * p ^ 2 * Real.exp (2 * p) * S * d₂ * (K * N') ≤
      (Ca + Cb) * p ^ 2 * Real.exp (2 * p) * S * d₂ * (K * N') := by
  have hpp : p ≤ p ^ 2 := by nlinarith
  have he : Real.exp (p * ε) ≤ Real.exp (2 * p) :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hε (by linarith)).trans (by linarith))
  have hS0 : 0 ≤ S := by linarith
  have hd₂ := hd₁.trans h₁
  calc _ = (Ca * p * Real.exp (p * ε) * d₁ + Cb * p ^ 2 * Real.exp (2 * p) * d₂) * (S * (K * N')) := by ring
    _ ≤ (Ca * p ^ 2 * Real.exp (2 * p) * d₂ + Cb * p ^ 2 * Real.exp (2 * p) * d₂) * (S * (K * N')) := by gcongr
    _ = _ := by ring
private theorem combine_mean_bounds {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {P M N : Ω → ℝ} {target Ca Cb p r S K N' d₁ d₂ ε : ℝ} (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hp : 1 ≤ p) (hpr : p ≤ r)
    (hS : 1 ≤ S) (hK : 0 ≤ K) (hN : 0 ≤ N') (hd₁ : 0 ≤ d₁) (h₁ : d₁ ≤ d₂)
    (hε : ε ≤ 1) (hi : Integrable P μ) (hj : Integrable M μ) (hn : Integrable N μ)
    (hae : ∀ᵐ x ∂μ, |P x - M x| ≤ Ca * p * S * d₁ * K * N x) (hs : ∫ x, N x ∂μ ≤ Real.exp (p * ε) * N')
    (hb : |∫ x, M x ∂μ - target| ≤ Cb * p ^ 2 * Real.exp (2 * p) * S * d₂ * (K * N')) :
    |∫ x, P x ∂μ - target| ≤ (Ca + Cb) * r ^ 2 * Real.exp (2 * r) * S ^ 2 * d₂ * K * N' := by
  have hp0 := zero_le_one.trans hp
  have hsq : S ≤ S ^ 2 := le_self_pow₀ hS (by decide)
  have hd₂ := hd₁.trans h₁
  refine (abs_sub_le _ (∫ x, M x ∂μ) _).trans ((add_le_add ?_ hb).trans
    ((add_le_combined_bound hCa hCb hp hS hK hN hd₁ h₁ hε).trans ?_))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [← integral_sub hi hj, ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans (integral_mono_ae (hi.sub hj).abs (hn.const_mul _) hae)
  · rw [mul_assoc _ K N']; gcongr

end SeveralResponses
open SeveralResponses in
theorem severalSupportsStepDecorrelation_holds (hCase : WeightedResponses.caseMeanEqGasMeanStatement)
    (hScores : FreeEnergies.gasMeanScoreProductBound) (hSizes : centeredSupportResponseBounds)
    (hA : separatedProductInChartStatement) (hB : ResponseInTheExpansion.GasSupportMeansDecorrelate)
    (hWeight : ClusterExpansionOfAStep.GasIsActivityBounded) (hLaws : Dobrushin.ActivityConditionalLawsStatement)
    (hCfg : ClusterExpansionOfAStep.GasConfigIsAdmissibleSetting) : severalSupportsStepDecorrelation := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hCase (AtSmallStepRate.and hScores
      (AtSmallStepRate.and hSizes (AtSmallStepRate.and hA (AtSmallStepRate.and hB hWeight))))) ?_
  rintro T hT ⟨⟨y₁, h₁⟩, H₂, H₃, H₅, H₆, ⟨y₇, h₇⟩⟩ K
  obtain ⟨y₂, h₂⟩ := H₂ K; obtain ⟨y₃, h₃⟩ := H₃ K
  obtain ⟨y₅, Ca, hCa, h₅⟩ := H₅ K
  obtain ⟨y₆, Cb, hCb, h₆⟩ := H₆ K; obtain ⟨y₈, h₈⟩ := hCfg T hT
  refine ⟨max y₁ (max y₂ (max y₃ (max y₅ (max y₆ (max y₇ (max y₈ (200 * T.B))))))),
    fun p => ⟨(Ca + Cb) * (p : ℝ) ^ 2 * Real.exp (2 * p), by positivity, ?_⟩⟩
  intro y hy R A hK htab n _ G hG ι I f D hcard hsize hr h8 hsep
  by_cases hlive : ∀ i ∈ I, (upperSites (f i)).Nonempty
  case neg =>
    obtain ⟨i, hi, hupper⟩ : ∃ i ∈ I, weightSupportSites R.params.side (R.depth + 1) n (f i) = ∅ :=
      Decidable.byContradiction fun h => hlive fun i hi => Finset.nonempty_iff_ne_empty.mpr fun he => h ⟨i, hi, he⟩
    have hparent := parentBlocks_lowerSites (R := R) (n := n) (f i)
    change (weightSupportSites R.params.side R.depth (n * R.params.side) (f i)).image (parentBlock R.params.side) =
      weightSupportSites R.params.side (R.depth + 1) n (f i) at hparent
    have hlower := Finset.image_eq_empty.mp (hparent.trans hupper)
    have hsum (V : TorusField n) : supportResponseSum A V (f i) = fun _ _ _ _ _ => 0 := by
      funext W Yt ωt bad b; simp [supportResponseSum, hupper, hlower]
    have hzero : centeredSupportResponse A G.coarse (f i) = fun _ _ _ _ _ => 0 := by
      funext W Yt ωt bad b; simp [centeredSupportResponse, hsum, caseMean_zero_fn]
    have hp : (fun W Yt ωt bad b => ∏ j ∈ I, centeredSupportResponse A G.coarse (f j) W Yt ωt bad b) =
        fun _ _ _ _ _ => 0 := by
      funext W Yt ωt bad b; exact Finset.prod_eq_zero hi (by rw [hzero])
    have hm : ∏ j ∈ I, caseMean R G.cut G.coarse G.state (centeredSupportResponse A G.coarse (f j)) = 0 :=
      Finset.prod_eq_zero hi (by rw [hzero, caseMean_zero_fn])
    have hb : ∏ j ∈ I, (4 * (K.C₀ * ((lowerSites (f j)).card : ℝ))) = 0 :=
      Finset.prod_eq_zero hi (by simp [lowerSites, hlower])
    refine ⟨hp.symm ▸ caseIntegrable_zero, ?_⟩
    simp only [hp, hm, hb, caseMean_zero_fn, sub_zero, abs_zero, mul_zero, zero_mul, le_refl]
  have hap : SeparatedWeights I f D := ⟨hsize, hlive, hr, h8, hsep⟩
  simp only [max_le_iff] at hy; obtain ⟨e₁, e₂, e₃, e₅, e₆, e₇, e₈, e₀⟩ := hy
  have hon := htab.onFamily; have hn := GasGround.canonical_side_le hG
  have hxy : y ≤ R.coupling := hon.le_coupling
  have hX' : R.nextCoupling ≤ 1.01 * R.coupling := htab.nextCoupling_le (by linarith [htab.onFamily.le_coupling])
  have hxpos : 0 < R.coupling := by linarith [hT.B_ge]
  have hP₁ := h₁ y e₁ R hon hX' n G hG; have hW := h₇ y e₇ R hon hX' n G hG (fun j => j.1.Touches ∅)
  have hL := hLaws G.GasSpin G.SpinValue G.pairConstraint (G.referenceMeasureOff fun j => j.1.Touches ∅) G.weight _ hW
  have : IsProbabilityMeasure (G.gibbsLaw ∅) := hL.1
  have hone : CaseIntegrable R G.cut G.coarse G.state (fun _ _ _ _ _ => (1 : ℝ)) := by
    have := (h₂ y e₂ R A hK htab n G hG ι ∅ (fun _ => ∅) (fun i hi => absurd hi (Finset.notMem_empty i))
      (fun i hi => absurd hi (Finset.notMem_empty i))).1
    simpa using this
  by_cases hI : I.Nonempty
  swap
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hI
    refine ⟨by simpa using hone, ?_⟩; simp only [Finset.prod_empty, Finset.sum_empty, totalLowerSites]
    rw [GroundCaseMeanIdentities.mean_one hP₁ hone]; simp
  obtain ⟨i₀, hi₀⟩ := id hI
  have hs := htab.admissible.price; have hP₂ := h₂ y e₂ R A hK htab
  have ha1 : 1 ≤ R.params.coupling := by simpa only [hon.params_eq] using! hT.a_ge
  have hC₀ := zero_le_one.trans (htab.admissible.params_admissible.one_le_C₀ ha1); rw [hK] at hC₀
  set X : ι → CaseFunction R n := fun i => centeredSupportResponse A G.coarse (f i) with hXdef
  set Fl : CaseFunction R n := fun W Yt ωt bad b => ∏ i ∈ I, liveCaseFunction (X i) W Yt ωt bad b with hFldef
  set Pr : CaseFunction R n := fun W Yt ωt bad b => ∏ i ∈ I, X i W Yt ωt bad b with hPrdef
  have hsz := fun i (hi : i ∈ I) => h₃ y e₃ R A hK htab n hn G.coarse (f i) (hap.weightNorm_le i hi) (hap.nonempty i hi)
  have hK0 (i) : 0 ≤ 4 * (K.C₀ * ((lowerSites (f i)).card : ℝ)) := by positivity
  have hN := fun (J : Finset ι) (hJ : J ⊆ I) => hP₂ n G hG ι J (fun i => lowerSites (f i))
    (fun i hi => lowerSites_nonempty (hap.nonempty i (hJ hi)))
    (fun i hi j hj hij => lowerSites_disjoint hap i (hJ hi) j (hJ hj) hij)
  have productLaw (J : Finset ι) (hJI : J ⊆ I) :=
    caseProduct_gasMean (G := G) hP₁ hon.isStep.1 hn hone (J := J) X (fun i => lowerSites (f i)) hs.nonneg
      (fun i => 4 * (K.C₀ * ((lowerSites (f i)).card : ℝ))) hK0 (fun i hi => (hsz i (hJI hi)).1)
      (fun i hi => (hsz i (hJI hi)).2.1)
      (fun i hi => by simpa only [lowerSizeConst, hK, X] using (hsz i (hJI hi)).2.2) (hN J hJI).1
  obtain ⟨hPrI, hPint, hmean⟩ := productLaw I subset_rfl
  have m₁ : caseMean R G.cut G.coarse G.state Pr =
      G.expectation ∅ fun σ => settingMean (configSetting G σ) (G.badBondsOf σ) Fl := hmean
  have m₂ (i) (hi : i ∈ I) : caseMean R G.cut G.coarse G.state (X i) = G.expectation ∅ (gasSupportMean A G (f i)) := by
    have single (Y : ι → CaseFunction R n) : caseProduct {i} Y = Y i := by funext W Yt ωt bad b; simp [caseProduct]
    simpa only [single] using! (productLaw {i} (Finset.singleton_subset_iff.mpr hi)).2.2
  set pp : ℝ := (I.card : ℝ) with hpdef
  set Sm : ℝ := ∑ i ∈ I, ((lowerSites (f i)).card : ℝ) with hSm
  set Kp : ℝ := ∏ i ∈ I, (4 * (K.C₀ * ((lowerSites (f i)).card : ℝ))) with hKp
  set N' : ℝ := ∏ i ∈ I, meanSiteScore (coarseLabelScore K.s₁ A.score) (upperSites (f i)) G.state.1 G.state.2 with hN'
  have hrt : 0 < R.params.rt := by simpa only [hon.params_eq] using! hT.rt_pos
  have hSm1 : 1 ≤ Sm := by
    have h1 : ((lowerSites (f i₀)).card : ℝ) ≤ Sm :=
      Finset.single_le_sum (f := fun i => ((lowerSites (f i)).card : ℝ)) (fun i _ => by positivity) hi₀
    have h2 : 1 ≤ (lowerSites (f i₀)).card := Finset.card_pos.mpr (lowerSites_nonempty (hap.nonempty i₀ hi₀))
    linarith [(show (1 : ℝ) ≤ ((lowerSites (f i₀)).card : ℝ) by exact_mod_cast h2)]
  have hKp0 : 0 ≤ Kp := Finset.prod_nonneg fun i _ => hK0 i
  have hs₁ := (htab.admissible.params_admissible.s₁_pos ha1).le; rw [hK] at hs₁
  have hs' := CoarseScore.coarseLabelScore_nonneg (L := R.params.side) hs₁ hs.nonneg
  have hN'0 : 0 ≤ N' := Finset.prod_nonneg fun i _ => le_trans zero_le_one (one_le_meanSiteScore_of_nonneg hs' _ _ _)
  set c₁ : ℝ := Ca * pp * Sm * Real.exp (-(R.params.rt * D / 2 ^ 4)) * Kp with hc₁
  set P : G.Config → ℝ := fun σ => settingMean (configSetting G σ) (G.badBondsOf σ) Fl with hP
  set Mp : G.Config → ℝ := fun σ => ∏ i ∈ I, gasSupportMean A G (f i) σ with hMp
  set Nσ : G.Config → ℝ := fun σ => ∏ i ∈ I, gasMeanSiteScore A G (lowerSites (f i)) σ with hNσ
  have hae : ∀ᵐ σ ∂(G.gibbsLaw ∅), |P σ - Mp σ| ≤ c₁ * Nσ σ := by
    filter_upwards [hL.2.1.ae_admissible] with σ hσ
    have hset := h₈ y e₈ R hon hX' n G hG σ hσ
    have hFar := h₅ y e₅ R A hK htab n (configSetting G σ) hn hset (G.badBondsOf σ) ι I f D hI hap
    simp only [lowerMajorant, lowerSizeConst, hK] at hFar
    rw [Finset.prod_mul_distrib] at hFar; refine hFar.trans (le_of_eq ?_)
    show Ca * pp * Sm * Real.exp (-(R.params.rt * D / 2 ^ 4)) * (Kp * Nσ σ) = _
    rw [hc₁]; ring
  obtain ⟨hMint, hBb⟩ := h₆ y e₆ R n G hG ι I A f D hI hK htab hap; rw [mul_assoc] at hBb
  obtain ⟨-, hNint, hNle⟩ := hN I subset_rfl
  have hε : Real.exp (-(7 * T.gasRate * R.coupling)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) hT.gasRate_pos.le) hxpos.le))
  simp only [parentBlocks_lowerSites, hK] at hNle
  refine ⟨hPrI, ?_⟩; rw [m₁, Finset.prod_congr rfl m₂]
  have hrtD : 0 ≤ R.params.rt * D := by positivity
  have hp1 : 1 ≤ pp := hpdef.symm ▸ (by exact_mod_cast hI.card_pos)
  have hdec : Real.exp (-(R.params.rt * D / 2 ^ 4)) ≤ Real.exp (-(R.params.rt * D / 2 ^ 7)) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left hrtD (by norm_num) (by norm_num)))
  exact combine_mean_bounds (P := P) (M := Mp) (N := Nσ) (μ := G.gibbsLaw ∅) (r := p) hCa hCb hp1
    (Nat.cast_le.mpr hcard) hSm1 hKp0 hN'0 (Real.exp_pos _).le hdec hε hPint hMint hNint hae hNle hBb
end YangMills.Construction.TransfersOffTheWalk
