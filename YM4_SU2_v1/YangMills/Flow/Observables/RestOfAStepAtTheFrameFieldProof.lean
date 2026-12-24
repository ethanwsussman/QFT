import YangMills.Expansion.Observables.CalculusOfTheParts
import YangMills.Expansion.Observables.FieldsOfOneColour
import YangMills.Flow.Observables.ScoresAboveTheFramesProof
namespace YangMills.Construction.WeightedResponses
open RenormalizationStepParameters StepSettings TorusFields TorusLumps StepCosts MomentLaw
open BlockAverages (AreUnitVectors imaginaryQuaternions)
/-- Smoothness, decay and comparison for the same centered weight. -/
def remainderAtWeight (ℓ : TorusLumps.StepParameters) (K : ResponseParameters) (t : ℕ)
    (P : ColdResponse ℓ.side t) {n : ℕ} [NeZero n] (y : TorusSite n) (h : PlaquetteWeight (fineSide ℓ.side t n)) : Prop :=
  (∀ W : TorusField n, IsCold ℓ.threshold W → ContDiffThreeAt (responseRemainder P n y h) W) ∧
  (∀ W : TorusField n, IsCold ℓ.threshold W →
    ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 3 → AreUnitVectors X →
    |mixedDeriv (responseRemainder P n y h) W c X| ≤
      (if k = 3 then K.Kc / K.η₃ else K.Kc) * weightLipschitz ℓ.side t h / ℓ.weight (supportDiam y c)) ∧
  ∀ (W W' : TorusField n) (m : ℕ), 2 * m + 2 < n →
    IsCold ℓ.threshold W → IsCold ℓ.threshold W' → FieldsAgreeNear W W' y y m →
    ∀ (k : ℕ) (b : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ 2 →
    (∀ l, TorusFields.BondOffsetInBox m (b l)) → AreUnitVectors X →
    |mixedDeriv (centeredRemainder P n y h) W (fun l => bondFrom y (b l)) X -
        mixedDeriv (centeredRemainder P n y h) W' (fun l => bondFrom y (b l)) X| ≤
      K.Kc * weightLipschitz ℓ.side t h / ℓ.weight m

def stepRemainderAtFrameFieldStatement : Prop :=
  ∀ a : ℝ, 1 ≤ a → ∃ (L₀ : ℕ) (rt₀ : ChainParameters → ℝ), (∀ c, 0 < rt₀ c) ∧
    ∀ T : ParameterAssignment, T.coupling = a → L₀ ≤ T.side → T.Admissible → T.ColdStepHolds →
      T.HoldsFrom ColdRegimeEstimatesAt →
      T.rt ≤ rt₀ T.toChainParameters → ∃ C₁ K₀ : ℝ, ∀ K : ResponseParameters, ∃ C₂ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
        ∀ (R : StepSetup) (A : ResponseSetup R),
        A.responseParams = K → ControlledStep T y A → R.IsSymmetricWeight → ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n →
          ∀ (Y : TorusSite n) (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)),
          (K₀ ≤ K.Kc → remainderAtWeight R.params K (R.depth + 1) A.coldStep Y h) ∧ ∀ b b' : TorusBond n,
          |hessianAtIdentity (fun V : TorusField n => ∑ z ∈ sitesInBlocks R.params.side {Y},
              (blockMean R.params.side R.depth (n * R.params.side) z h - blockMean R.params.side (R.depth + 1) n Y h) *
                levelShare R.params.coupling R.params.side R.depth Finset.univ z
                  (ResponseInTheExpansion.coldFieldAboveFrames R V 0)) b b'| ≤
            C₁ * weightLipschitz R.params.side (R.depth + 1) h / R.params.weight (tripleDiam Y b b') ∧
          |hessianAtIdentity (responseRemainder A.coldStep n Y h) b b' -
              hessianAtIdentity (fun V : TorusField n => ∑ z ∈ sitesInBlocks R.params.side {Y},
                responseRemainder A.cold (n * R.params.side) z h (ResponseInTheExpansion.coldFieldAboveFrames R V 0)) b b' -
              A.coeff * hessianAtIdentity (fun V : TorusField n => ∑ z ∈ sitesInBlocks R.params.side {Y},
                (blockMean R.params.side R.depth (n * R.params.side) z h - blockMean R.params.side (R.depth + 1) n Y h) *
                  levelShare R.params.coupling R.params.side R.depth Finset.univ z
                    (ResponseInTheExpansion.coldFieldAboveFrames R V 0)) b b'| ≤
            C₂ * R.coupling ^ (-(1 / 2) : ℝ) * weightLipschitz R.params.side (R.depth + 1) h /
              R.params.weight (tripleDiam Y b b')
end YangMills.Construction.WeightedResponses
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MeasureTheory Filter
namespace YangMills.Construction.ResponseInTheExpansion.RemainderBounds
open BlockAverages ColdStepAtMirrorFrames Interpolation WeightedResponses

variable {F : BlockFrame}

theorem combinedMean_jet_sub_raw_anchors (Q : ColdHalfLaw) (al : ℝ)
    (r r₂ : F.Site F.depth → F.GaugeField F.depth → ℝ) (w : F.Site F.depth → ℝ) (Y : F.Cell)
    (V : F.GaugeField F.top) {k : ℕ} (hk : k ≤ 3) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (hr : ContDiffThreeAlongBonds (Q.blockSum r Y 0) V) (hr₂ : ContDiffThreeAlongBonds (Q.blockSum r₂ Y 0) V)
    (hw : ContDiffThreeAlongBonds (Q.weightedFrameShares w Y) V) :
    bondDeriv (Q.expectationOf (Q.blockSum (combinedSiteRemainder Q.a al r r₂ w) Y)) V c X -
        bondDeriv (Q.blockSum r Y 0) V c X - al * bondDeriv (Q.weightedFrameShares w Y) V c X =
      (bondDeriv (Q.expectationOf (Q.blockSum (combinedSiteRemainder Q.a al r r₂ w) Y)) V c X -
        bondDeriv (Q.blockSum (combinedSiteRemainder Q.a al r r₂ w) Y 0) V c X) +
        bondDeriv (Q.blockSum r₂ Y 0) V c X := by
  have hRaw : Q.blockSum (combinedSiteRemainder Q.a al r r₂ w) Y 0 =
      fun U => (Q.blockSum r Y 0 U + Q.blockSum r₂ Y 0 U) + al * Q.weightedFrameShares w Y U := by
    rw [Q.blockSum_combined]; rfl
  have hsum : ContDiffThreeAlongBonds (fun U => Q.blockSum r Y 0 U + Q.blockSum r₂ Y 0 U) V :=
    fun j b Z => (hr j b Z).add (hr₂ j b Z)
  have hshare : ContDiffThreeAlongBonds (fun U => al * Q.weightedFrameShares w Y U) V :=
    fun j b Z => contDiffAt_const.mul (hw j b Z)
  rw [hRaw, bondDeriv_add hk hsum hshare, bondDeriv_add hk hr hr₂,
    TorusComparison.BlockExpansionAdmissibility.bondDeriv_const_mul]
  ring

end YangMills.Construction.ResponseInTheExpansion.RemainderBounds

namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages ColdStepAtMirrorFrames WeightedResponses Interpolation TorusFields TorusLumps StepSettings RenormalizationStepParameters StepGas StepCosts
open TopFamilyEvaluations (frameBonds mixedDeriv_readAtLevel bondSpan_frameBonds frameBonds_bondFrom)
namespace FrameFieldRemainder
variable {L t n : ℕ}
-- A field difference cancels the centering even at derivative order zero.
private theorem mixedDeriv_sub_const_diff {k : ℕ} (G : TorusField n → ℝ) (d : ℝ)
    (V V' : TorusField n) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) : mixedDeriv
    (fun W => G W - d) V c X - mixedDeriv (fun W => G W - d) V' c X = mixedDeriv G V c X - mixedDeriv G V' c X := by
  cases k with
  | zero => simp only [mixedDeriv_of_fin_zero, sub_sub_sub_cancel_right]
  | succ k => simp only [DensityExpansion.mixedDeriv_sub_const (Nat.succ_pos k)]

open MomentLaw in
theorem hessian_eq_frame_of_eq_on_cold [NeZero n] {G : TorusField n → ℝ}
    {H : (torusFrame L t n).GaugeField (torusFrame L t n).top → ℝ} {s : ℝ} (hW : IsCold s (trivialField n))
    (h : ∀ V, IsCold s V → G V = H (readAtLevel (torusFrame L t n) (torusFrame L t n).top V)) (b b' : TorusBond n) :
    hessianAtIdentity G b b' = bondDeriv H (readAtLevel (torusFrame L t n) (torusFrame L t n).top (trivialField n))
    (frameBonds L t ![b, b']) ![unitGenerator, unitGenerator] := by
  exact (ResponseSubShare.mixedDeriv_congr_of_isCold TorusFields.coldNear hW h
    ![b, b'] ![unitGenerator, unitGenerator]).trans (mixedDeriv_readAtLevel (L := L) (t := t) H _ _ _)
end FrameFieldRemainder
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor YangMills.Construction.TorusLumps.StepParameters.weight in
open FrameFieldRemainder RemainderBounds YangMills.Construction.TopLevelSites YangMills.Construction.Dilation YangMills.Construction.MomentLaw in
theorem stepRemainderAtFrameField_holds (hImg : coldStepAboveFramesStatement) (hLaw : coldHalfLawIsLawStatement)
    (hGas : GasTermAtColdFields) (hWN : WeightsCloseToBlockMeans) (hMW : BlockMeanIsLinearAndLocal)
    (hRow : ColdExpansionRegular) : stepRemainderAtFrameFieldStatement := by
  classical
  intro a _
  obtain ⟨rt₀, hrt₀, hframe⟩ := RemainderBounds.frameRemainderFrom hImg hLaw hMW hGas; refine ⟨0, rt₀, hrt₀, ?_⟩
  rintro T _ _ hD hCold ⟨cn, nss, ⟨-, -, e_ρ, -, -, -, -, -⟩, hall⟩ hrt
  have hTs : ColdRegimeEstimatesAt (T.stepParamsAt cn nss T.yC) := hall T.yC le_rfl
  have hLpos : 0 < T.side := lt_of_lt_of_le (by norm_num) hD.L_ge
  have hδ : 0 < T.rt / 2 ^ 10 := by positivity [hD.rt_pos]
  obtain ⟨Cw, hCw1, hCw⟩ : ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : ℕ) {r : ℝ}, 2 * (T.rt / 2 ^ 10) ≤ r →
      Real.exp (-(r * u)) ≤ C / torusDecayFactor T.side (T.rt / 2 ^ 10) u := by
    refine ⟨max 1 ((16000 : ℕ).factorial / (T.rt / 2 ^ 10) ^ 16000), le_max_left _ _, fun u r hr => ?_⟩
    apply RemainderExpectation.exp_neg_le_div_torusDecayFactor _ hr (Nat.cast_nonneg u)
    simpa only [two_mul] using torusDecayFactor_le_exp_growth hLpos hδ (Nat.cast_nonneg u) (δ := T.rt / 2 ^ 10)
  let Ts : ColdStepAtMirrorFrames.StepParameters := T.stepParamsAt cn nss T.yC
  let S := combinedShareScale Ts; refine ⟨2⁻¹ ^ 7 * (Ts.L : ℝ) * S * 3, 12 * T.Cs + 2, fun K => ?_⟩
  obtain ⟨y₀, hy₀⟩ := hframe T hD hCold hrt K
  have hS : 0 ≤ S := div_nonneg hD.Cs_pos.le (combinedShareDecayCost_pos Ts hLpos).le
  obtain ⟨M, hSm⟩ := hTs.smoothBlockRemainder; obtain ⟨Cnr, hnval⟩ := hTs.nearValue
  -- A common coefficient controls both the thermal and the flat-field errors.
  let Cthermal := Ts.CE + |Cnr|
  obtain ⟨yE, hyE⟩ := TermCalculus.gasRate_exp_bound (half_pos hD.gasRate_pos) (1 / 2)
  let Mraw := 2⁻¹ ^ 5 * (3 * (Ts.L : ℝ) * K.Ka)
  let Mtherm := Cthermal * ((K.Kc + 3 * (Ts.L : ℝ) * K.Ka + 6 * (Ts.L : ℝ) * S) / Ts.η₃) * Cw
  -- The gas, thermal and raw errors all have the same inverse-square-root bound.
  let Mx := Mraw + Mtherm + 3
  refine ⟨Mx, max y₀ (max T.yC (max T.floorMin (max ((4 * Mx) ^ 2) yE))), fun y hy R A hK hA hArr => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨fAll, fC, f₀, fM, fE⟩ := hy
  obtain ⟨frame, gas⟩ := hy₀ y fAll R A hK hA
  have hG' := gas hArr; have hresp := hA.admissible
  have hx : y ≤ R.coupling := hA.onFamily.le_coupling
  obtain ⟨t, x, x', D, f, Λ, Dq, Φ, φ, rfl⟩ := hA.onFamily.exists_fixed_setup
  let R : StepSetup := ⟨T.stepParameters y, t, x, x', D, f, Λ, Dq, Φ, φ, T.ρA, T.cutoff⟩
  have hσ : 0 < T.threshold := hD.σ_pos; have hfits := hD.fits y f₀
  have hbelow : IsRegularFamily Ts.L t Ts.n₀ Ts.σ Ts.decayRate Ts.E Ts.energyRatio (localFamilyOfDensity f) :=
    hRow (T.stepParameters y) t x D f hfits rfl hA.onFamily.isStep.1.1
  have hxT : Ts.coupling ≤ x := fC.trans hx
  have hq : coldHalfLawAt Ts x (localFamilyOfDensity f) = coldHalfLawOf R := by
    show ColdHalfLaw.mk T.coupling cn.ρA _ x T.rt (frameRadius x) T.cutoff _ =
      ColdHalfLaw.mk T.coupling T.ρA _ x T.rt _ T.cutoff _
    exact e_ρ.symm ▸ (by rfl)
  have hKf : K.Admissible R.params := hK ▸ hresp.params_admissible
  have hrowK : ResponseControl R.params K R.depth R.coupling A.coeff R.labels R.labelWeight A.score A.cold A.hull
      A.siteRemainder A.totalRemainder := hK ▸ hresp.bounds
  have hη₃ : K.η₃ = Ts.η₃ := hKf.eta_eq_of_energy_ratio hfits.E_pos hD.η₃_pos rfl
  have hη₀ : 0 < Ts.η₃ := hD.η₃_pos; have hKc1 : 1 ≤ K.Kc := hKf.Kc_ge
  have hKa : 0 ≤ K.Ka := hKf.Ka_nonneg; have hCE : 0 ≤ Ts.CE := hD.CE_pos.le
  have hx1 : 1 ≤ x := hD.yC_ge.trans (fC.trans hx); have hx0 : 0 < x := one_pos.trans_le hx1
  have hxs : 0 ≤ x ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hx0.le _
  have hMx : x ^ (-(1 / 2) : ℝ) * Mx ≤ 1 / 4 := by
    rw [mul_comm]; exact ColdResponseCoefficient.mul_rpow_neg_half_le_quarter hx0 (fM.trans hx)
  let u := x ^ (-(1 / 2) : ℝ); have hu₁ : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hInvη : 1 ≤ Ts.η₃⁻¹ := (one_le_inv₀ hη₀).2 hD.η₃_le
  have hLr : (0 : ℝ) ≤ Ts.L := Nat.cast_nonneg _
  have hSprod : combinedShareDecayCost Ts * S = Ts.Cs := mul_div_cancel₀ _ (combinedShareDecayCost_pos Ts hLpos).ne'
  have hS₂ : 2⁻¹ ^ 5 * (Ts.L : ℝ) * S ≤ Ts.Cs := (mul_le_mul_of_nonneg_right (le_max_right _ _) hS).trans_eq hSprod
  have hMt₀ : 0 ≤ Mtherm := by
    dsimp [Mtherm, Cthermal]; positivity [(show 0 ≤ K.Kc by linarith)]
  have hal := hresp.abs_coeff_le; have hLodd : Odd R.params.side := hD.L_odd
  have hweight (s : ℕ) : R.params.weight s = torusDecayFactor Ts.L Ts.decayRate s := by
    unfold torusDecayFactor TorusLumps.StepParameters.weight
    rfl
  intro n _ hn Y h; have hm := hn.trans (Nat.le_mul_of_pos_right n hLpos)
  obtain ⟨lip, c, h₁, hlipdef, hcdef, hlip0, hB, hat_eq, hat₀, hw, hlip₁0, hLe₁, hsize⟩ :=
    clampedFrameWeight_data (R := R) hWN hMW hLodd Y h
  unfold remainderAtWeight; rw [← hlipdef]
  have he : 0 ≤ K.Kc * weightLipschitz R.params.side R.depth h₁ := mul_nonneg (by linarith) hlip₁0
  have he₂ : 0 ≤ 3 * lip * (K.Ka * x ^ (-(1 / 2) : ℝ)) := mul_nonneg hB (mul_nonneg hKa hxs)
  obtain ⟨cold, site⟩ := responseRemaindersOnTorus R.params R.depth (stepFrame R n) (n * R.params.side)
    hfits rfl ⟨rfl, rfl, n, fun _ => rfl, hm⟩ RemainderBounds.period_depth_eq
  have hr := cold K A.cold (fun z g W hW h' => hrowK.cold_gauge _ hm z g W hW h')
    ⟨hrowK.remainder.smooth, hrowK.remainder.decay, hrowK.remainder.compare⟩ h₁
  have hr₂ := site _ _ (3 * lip) A.siteRemainder _ hrowK.site_family hB hw; rw [hη₃] at hr
  rw [hη₃, ← mul_div_assoc] at hr₂
  have htop : IsCubicTopTorus Ts.L R.depth Ts.n₀ (stepFrame R n) := ⟨rfl, rfl, n, fun _ => rfl, hn⟩
  let YF := torusSiteInFrame (stepFrame R n) (stepFrame R n).top Y
  let d := K.Kc * weightLipschitz R.params.side R.depth h₁ + 3 * lip * (K.Ka * u) + |A.coeff| * (S * (3 * lip))
  have hshare := hTs.rawFrameShares R.depth (stepFrame R n) (3 * lip) (levelWeight h₁) htop hB hw
  have hRaw := hr.combined (al := A.coeff) hr₂ hshare; have hd : 0 ≤ d := by positivity
  have parts := hTs.blockRemainder R.depth x d (localFamilyOfDensity f) (stepFrame R n) _ YF hxT hbelow htop hd hRaw
  rw [hq] at parts
  have c54 {V : TorusField n} (hV : IsCold R.params.threshold V) :=
    coldFrameThreshold (L := R.params.side) (t := R.depth) hσ (show 1 < (5 / 4 : ℝ) by norm_num) hV
  have c98 {V : TorusField n} (hV : IsCold R.params.threshold V) :=
    coldFrameThreshold (L := R.params.side) (t := R.depth) hσ (show 1 < (9 / 8 : ℝ) by norm_num) hV
  have hLeq : (Ts.L : ℝ) * (K.Kc * weightLipschitz R.params.side R.depth h₁) ≤ K.Kc * lip := by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hLe₁ (by linarith)
  have hu : 0 ≤ u := hxs
  have hLd : (Ts.L : ℝ) * d ≤ (K.Kc + 3 * (Ts.L : ℝ) * K.Ka * u + 6 * (Ts.L : ℝ) * S) * lip := by
    have ha := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hal (mul_nonneg hS hB)) hLr
    unfold d; linarith only [hLeq, ha]
  have thermal {a b E G : ℝ} (ha : a ≤ Cthermal) (hb : 0 ≤ b) (hb' : b ≤ (Ts.L : ℝ) * d)
      (hE : 0 ≤ E) (hEG : E ≤ Cw / G) : a * (b / Ts.η₃) * u * E ≤ Mtherm * u * lip / G := by
    have hscale : b ≤ (K.Kc + 3 * (Ts.L : ℝ) * K.Ka + 6 * (Ts.L : ℝ) * S) * lip :=
      (hb'.trans hLd).trans (mul_le_mul_of_nonneg_right
        (add_le_add (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hu₁)) le_rfl) hlip0)
    have hC : 0 ≤ Cthermal := add_nonneg hCE (abs_nonneg _)
    have hd₀ := mul_nonneg (mul_nonneg hC (div_nonneg (hb.trans hscale) hη₀.le)) hu
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul ha (div_le_div_of_nonneg_right hscale hη₀.le) (by positivity) hC) hu) hEG hE hd₀).trans_eq ?_
    unfold Mtherm; ring
  have key (V : TorusField n) (hV : IsCold R.params.threshold V) := (frame n hn V hV).2.2 Y h h₁ c hcdef hat_eq hat₀
  have dec (V : TorusField n) (hV : IsCold R.params.threshold V) := decomposition_contDiff_mixedDeriv hV key
      (contDiffThreeAt_readAtLevel (G := frameRemainderTerms A Y h₁) (parts.1 _ (c54 hV)).1) (hG'.1 n hn Y V hV h₁).1
  have gas_bound (q : ℕ) : Real.exp (-(T.gasRate * x / 2)) * weightNorm R.params.side R.depth h₁ /
      R.params.weight q ≤ u * (3 * lip) / torusDecayFactor Ts.L Ts.decayRate q := by
    rw [hweight]
    exact div_le_div_of_nonneg_right (mul_le_mul (hyE x (fE.trans hx)) hsize
      (weightNorm_nonneg _ _ _) hu) (torusDecayFactor_positive _ _ _).le
  -- A single expansion supplies both the uniform bounds and the sharper flat-field estimate.
  constructor
  · intro hKc; have hKc' : 12 * Ts.Cs + 2 ≤ K.Kc := hKc
    have budget {G : ℝ} (hG : 0 < G) :
        2⁻¹ ^ 5 * ((Ts.L : ℝ) * d) / G + Mtherm * u * lip / G + u * (3 * lip) / G ≤ K.Kc * lip / G := by
      have small : 2⁻¹ ^ 5 * (K.Kc + 3 * (Ts.L : ℝ) * K.Ka * u + 6 * (Ts.L : ℝ) * S) + Mtherm * u + 3 * u ≤ K.Kc := by
        change u * (Mraw + Mtherm + 3) ≤ 1 / 4 at hMx; unfold Mraw at hMx
        rw [show ((2 : ℝ)⁻¹) ^ 5 = 1 / 32 by norm_num] at hMx hS₂ ⊢; linarith only [hMx, hS₂, hKc', hKc1]
      rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hG]
      linarith only [mul_le_mul_of_nonneg_left hLd (show 0 ≤ (2⁻¹ : ℝ) ^ 5 by norm_num),
        mul_le_mul_of_nonneg_right small hlip0]
    refine ⟨fun V hV => (dec V hV).1, ?_, ?_⟩
    · intro V hV k e X h1 h3 hX
      rw [(dec V hV).2 k e X h3, mixedDeriv_readAtLevel, ResponseSubShare.mixedDeriv_const (k := k) (by omega), add_zero, hweight]
      have gs := ((hG'.1 n hn Y V hV h₁).2 k e X h1 h3 hX).trans (gas_bound (supportDiam Y e))
      refine (abs_add_le _ _).trans ((add_le_add le_rfl gs).trans ?_)
      rw [← bondSpan_frameBonds (L := R.params.side) (t := R.depth) Y e]
      let c' := frameBonds R.params.side R.depth e; have t₀ := (parts.1 _ (c54 hV)).2 k c' X h1 h3 hX
      let G := torusDecayFactor Ts.L Ts.decayRate (bondSpan YF c')
      have hG : 0 < G := torusDecayFactor_positive _ _ _
      have hex := hCw (bondSpan YF c') (r := Ts.κ / 2 ^ 5) (by
        show 2 * (T.rt / 2 ^ 10) ≤ T.rt / 2 ^ 5
        linarith [hD.rt_pos])
      have ht := thermal (a := Ts.CE) (le_add_of_nonneg_right (abs_nonneg Cnr))
        (mul_nonneg hLr hd) le_rfl (Real.exp_pos _).le hex
      refine (add_le_add_left t₀ _).trans ((add_le_add_left (add_le_add le_rfl ht) _).trans ?_)
      let j := if k = 3 then Ts.η₃⁻¹ else 1
      have hj : 1 ≤ j := by dsimp [j]; split_ifs <;> first | exact hInvη | exact le_rfl
      have hj₀ : 0 ≤ j := zero_le_one.trans hj
      have scale (z : ℝ) : (if k = 3 then z / Ts.η₃ else z) = z * j := by
        dsimp [j]
        split_ifs <;> ring
      rw [hη₃, scale, scale]
      have extra := le_mul_of_one_le_right (add_nonneg (div_nonneg (mul_nonneg (mul_nonneg hMt₀ hu) hlip0) hG.le)
        (div_nonneg (mul_nonneg hu hB) hG.le)) hj
      have coeff := mul_le_mul_of_nonneg_right (show (2⁻¹ : ℝ) ^ 7 ≤ 2⁻¹ ^ 5 by norm_num)
        (mul_nonneg (div_nonneg (mul_nonneg hLr hd) hG.le) hj₀)
      change 2⁻¹ ^ 7 * ((Ts.L : ℝ) * (d * j)) / G + Mtherm * u * lip / G + u * (3 * lip) / G ≤ K.Kc * j * lip / G
      linear_combination (mul_le_mul_of_nonneg_right (budget hG) hj₀) + extra + coeff
    · intro V V' q hq' hV hV' ha k b X hk hb hX; let cY := fun i => bondFrom Y (b i)
      have eq (d : ℝ) : mixedDeriv (fun _ => d) V' cY X = mixedDeriv (fun _ => d) V cY X := rfl
      unfold centeredRemainder
      rw [mixedDeriv_sub_const_diff, (dec V hV).2 k cY X (by omega), (dec V' hV').2 k cY X (by omega),
        eq, add_sub_add_right_eq_sub, add_sub_add_comm, mixedDeriv_readAtLevel, mixedDeriv_readAtLevel,
        frameBonds_bondFrom, hweight]
      have gs := (hG'.2 n n hn hn Y Y V V' q hq' hq' hV hV' ha h₁ h₁
        (fun _ _ _ _ _ => rfl) le_rfl k b X hk hb hX).trans (gas_bound q)
      refine (abs_add_le _ _).trans ((add_le_add le_rfl gs).trans ?_)
      have t₀ := parts.2 _ _ q k b X (c98 hV) (c98 hV') (agreeOnBall_readAtLevel hq' ha) hk hb hX
      let G := torusDecayFactor Ts.L Ts.decayRate q; have hGp : 0 < G := torusDecayFactor_positive _ _ _
      have ht : 0 ≤ Mtherm * u * lip / G := by positivity
      exact (add_le_add_left (t₀.trans (le_add_of_nonneg_right ht)) _).trans (budget hGp)
  intro c₁ c₂; have hL1 : (1 : ℝ) ≤ (T.side : ℝ) := by exact_mod_cast hLpos
  have hflat : IsCold R.params.threshold (trivialField n) := TermCalculus.isCold_trivialField hσ n
  have hc0 := c54 hflat; have hgas := hG'.1 n hn Y (trivialField n) hflat h₁
  have pr := (dec _ hflat).2 2 ![c₁, c₂] ![unitGenerator, unitGenerator] (by norm_num)
  rw [mixedDeriv_readAtLevel, ResponseSubShare.mixedDeriv_const (k := 2) (by norm_num), add_zero] at pr
  have hhat (z) (hz : z ∈ sitesInBlocks R.params.side {Y}) := (blockMean_eq_sub_of_local (t := R.depth) hMW hLodd z
    (h := h) (h₁ := h₁) (fun p hp => hat_eq p (isPlaquetteAt_succ_of_mem_sitesInBlocks hz hp))).trans
    (congrArg (blockMean R.params.side R.depth (n * R.params.side) z h - ·) hcdef)
  have hrest : ∀ z ∈ sitesInBlocks R.params.side {Y}, ∀ W : TorusField (n * R.params.side), IsCold R.params.threshold W →
      responseRemainder A.cold (n * R.params.side) z h₁ W = responseRemainder A.cold (n * R.params.side) z h W := fun z hz W hW => by
    have hs := IsBlockTorusSide.of_coarse_floor (p := R.params) hn
    have live := isLiveState_empty_of_cold hD hA.onFamily hn hW (emptyLabeling R)
    have eh := hrowK.empty _ hs z W _ live
    exact RemainderBounds.responseRemainder_eq_of_shift A.cold z W h h₁ c
      (by simpa only [eh] using hrowK.hull_linear _ hs z W _ _ live)
      (by simpa only [eh] using hrowK.hull_reads _ hs z W _ _ live)
      (fun p hp => hat_eq p (isPlaquetteAt_succ_of_mem_sitesInBlocks hz hp)) (by rw [hcdef]; exact hhat z hz)
  have e (V : TorusField n) (hV : IsCold R.params.threshold V) : ∑ z ∈ sitesInBlocks R.params.side {Y},
      responseRemainder A.cold (n * R.params.side) z h (coldFieldAboveFrames R V 0) =
      (coldHalfLawOf R).blockSum (remainderOnFrame A.cold (stepFrame R n) (n * R.params.side) h₁)
        (torusSiteInFrame (stepFrame R n) (stepFrame R n).top Y) 0 (readAtLevel (stepFrame R n) (stepFrame R n).top V) := by
    refine Eq.trans ?_ (blockSum_remainder_eq (frame n hn V hV).2.1 A Y h₁ 0).symm
    exact Finset.sum_congr rfl fun z hz => (hrest z hz _ (frame n hn V hV).1).symm
  have e₁ := hessian_eq_frame_of_eq_on_cold (L := R.params.side) (t := R.depth) hflat e c₁ c₂
  have hshV (V : TorusField n) (hV : IsCold R.params.threshold V) : ∑ z ∈ sitesInBlocks R.params.side {Y},
      (blockMean R.params.side R.depth (n * R.params.side) z h - blockMean R.params.side (R.depth + 1) n Y h) *
        levelShare R.params.coupling R.params.side R.depth Finset.univ z (coldFieldAboveFrames R V 0) =
      (coldHalfLawOf R).weightedFrameShares (levelWeight (R := R) (n := n) h₁) (torusSiteInFrame (stepFrame R n) (stepFrame R n).top Y)
        (readAtLevel (stepFrame R n) (stepFrame R n).top V) := by
    have facts := (frame n hn V hV).2.1
    refine Eq.trans ?_ (blockSum_weightedSiteShare_eq facts Y h₁ 0 (fun b => by simpa using facts.radius_pos)).symm
    exact Finset.sum_congr rfl fun z hz => by rw [hhat z hz]
  have e₂ := hessian_eq_frame_of_eq_on_cold (L := R.params.side) (t := R.depth) hflat hshV c₁ c₂
  have hunit : AreUnitVectors ![unitGenerator, unitGenerator] := fun l => by
    fin_cases l <;> exact SingleColourFields.norm_unitGenerator
  let cc₁ := frameBonds R.params.side R.depth ![c₁, c₂]
  set G := R.params.weight (tripleDiam Y c₁ c₂) with hGd
  have hGe : torusDecayFactor Ts.L Ts.decayRate (bondSpan YF cc₁) = G := by
    unfold YF cc₁; rw [bondSpan_frameBonds]; exact (hweight (tripleDiam Y c₁ c₂)).symm
  have hGp : 0 < G := WilsonExpansion.weight_pos R.params (tripleDiam Y c₁ c₂)
  have hex6 := (hCw (bondSpan YF cc₁) (r := Ts.κ / 2 ^ 6) (by
    show 2 * (T.rt / 2 ^ 10) ≤ T.rt / 2 ^ 6
    linarith [hD.rt_pos])).trans_eq (congrArg (Cw / ·) hGe)
  let XX := (![unitGenerator, unitGenerator] : Fin 2 → imaginaryQuaternions)
  let U := coldTopField R (trivialField n)
  have tg := hgas.2 2 ![c₁, c₂] XX (by norm_num) (by norm_num) hunit
  have st : IsAdmissibleAt Ts R.depth x (localFamilyOfDensity f) (stepFrame R n) U :=
    ⟨hxT, ⟨hbelow.smooth, hbelow.gauge_invariant, hbelow.translation_invariant, hbelow.decay, hbelow.locality⟩, htop, hc0⟩
  -- Evaluate the full remainder once at zero. Its two smaller pieces use the same raw bound.
  have h0 : InClosedBallProduct (F := stepFrame R n) Ts.ballRadius (0 : StepVariable (finiteCells (stepFrame R n))) :=
    fun _ => by simpa using ColdStepAtMirrorFrames.StepParameters.ballRadius_nonneg_of (T := Ts) hσ.le
  have raw {e : ℝ} {r : (stepFrame R n).Site (stepFrame R n).depth →
      (stepFrame R n).GaugeField (stepFrame R n).depth → ℝ}
      (he : 0 ≤ e) (hr : IsTorusRemainder (F := stepFrame R n) Ts.L Ts.σ Ts.decayRate e (e / Ts.η₃) r) :=
    (hTs.rawBlockRemainder R.depth x e (localFamilyOfDensity f) _ U U r hxT htop hc0 hc0 he hr).1.low_order
      YF 0 2 cc₁ XX h0 (by decide) le_rfl hunit
  have ts := raw (mul_nonneg hS hB) hshare
  have jet := combinedMean_jet_sub_raw_anchors (coldHalfLawAt Ts x (localFamilyOfDensity f)) A.coeff
    _ _ (levelWeight (R := R) (n := n) h₁) YF U (by decide) cc₁ XX
    (rawBlockSum_contDiffAlong hSm hη₀ hσ st he hr YF) (rawBlockSum_contDiffAlong hSm hη₀ hσ st he₂ hr₂ YF)
    (rawBlockSum_contDiffAlong hSm hη₀ hσ st (mul_nonneg hS hB) hshare YF)
  have near {r : (stepFrame R n).Site (stepFrame R n).depth → (stepFrame R n).GaugeField (stepFrame R n).depth → ℝ}
      (hr : IsTorusRemainder (F := stepFrame R n) Ts.L Ts.σ Ts.decayRate d (d / Ts.η₃) r) :=
    hr.bound_at_scale hd hη₀
      (A := |bondDeriv ((coldHalfLawAt Ts x (localFamilyOfDensity f)).expectationOf
        ((coldHalfLawAt Ts x (localFamilyOfDensity f)).blockSum r YF)) U cc₁ XX -
        bondDeriv ((coldHalfLawAt Ts x (localFamilyOfDensity f)).blockSum r YF 0) U cc₁ XX|)
      (B := fun e => Cnr * (e / Ts.η₃) * u * Real.exp (-(Ts.κ / 2 ^ 6 * bondSpan YF cc₁))) (by fun_prop)
      fun e he hs => hnval R.depth x e _ _ U r YF 2 cc₁ XX st hbelow he hs (by decide) le_rfl hunit
  have tb := (le_of_eq (congrArg abs jet)).trans ((abs_add_le _ _).trans (add_le_add (near hRaw) (raw he₂ hr₂)))
  rw [hq] at ts tb; rw [hGe] at ts tb
  refine ⟨?_, ?_⟩
  · rw [e₂]; exact ts.trans_eq (by ring)
  · have pr' : hessianAtIdentity (responseRemainder A.coldStep n Y h) c₁ c₂ = _ := pr; rw [pr', e₁, e₂]
    have gas := tg.trans (gas_bound (supportDiam Y ![c₁, c₂]))
    rw [← hweight, show R.params.weight (supportDiam Y ![c₁, c₂]) = G from hGd.symm] at gas
    have cancel (a b c g al : ℝ) : a + g - b - al * c = (a - b - al * c) + g := by ring
    rw [cancel]; refine ((abs_add_le _ _).trans (add_le_add tb gas)).trans ?_
    have ht := thermal (a := Cnr) ((le_abs_self _).trans (le_add_of_nonneg_left hCE))
      hd (le_mul_of_one_le_left hd hL1) (Real.exp_pos _).le hex6
    have hraw : 2⁻¹ ^ 7 * ((Ts.L : ℝ) * (3 * lip * (K.Ka * u))) / G ≤ Mraw * u * lip / G := by
      refine div_le_div_of_nonneg_right ?_ hGp.le
      exact (mul_le_mul_of_nonneg_right
        (show (2⁻¹ : ℝ) ^ 7 ≤ 2⁻¹ ^ 5 by norm_num) (mul_nonneg hLr he₂)).trans_eq (by ring)
    refine (add_le_add_left (add_le_add ht hraw) _).trans_eq ?_
    change Mtherm * u * lip / G + Mraw * u * lip / G + u * (3 * lip) / G = Mx * u * lip / G
    unfold Mx; ring

end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction.ResponseInTheExpansion.ColdResponseCoefficient
open WeightedResponses TorusFields TorusLumps ShareFamilies in
theorem coldResponseCoefficient_holds (hRem : WeightedResponses.stepRemainderAtFrameFieldStatement)
    (hCoeff : ResponseInTheExpansion.responseCurvatureCoeffStatement)
    (hSh : ShareFamilies.LevelSharesFormCurvatureFamily)
    (hFm : ShareFamilies.LevelSharesHaveUnitCurvatureForm) (hFlat : BlockAverages.flatTopVanishingStatement)
    : ResponseInTheExpansion.coldResponseCoefficient := fun a ha => by
  obtain ⟨L, r, hr, step⟩ := hRem a ha
  obtain ⟨r', hr', coeff⟩ := hCoeff
  refine ⟨L, fun c => min (r c) (r' c), fun c => lt_min (hr c) (hr' c), fun T hTa hLT hT hCS hOn hrt => ?_⟩
  obtain ⟨t₁, t₂⟩ := le_min_iff.mp hrt; obtain ⟨base, C₁, step⟩ := step T hTa hLT hT hCS hOn t₁
  obtain ⟨C₂, hC₂, coeff⟩ := coeff T hT hCS hOn t₂; refine ⟨C₁, C₂, C₂, fun K hKc hKa hKb => ?_⟩
  have hKa0 : 0 < K.Ka := one_pos.trans_le (hC₂.trans hKa)
  have hKb0 : 0 < K.Kb := one_pos.trans_le (hC₂.trans hKb)
  obtain ⟨C, y₄, hC0, coeff⟩ := coeff K hKa hKb; obtain ⟨d, y₃, step⟩ := step K
  set Ca : ℝ := TorusLumps.weightGrowthSup T.rt T.n₁ * TorusLumps.maxOfFirstFour T.N with hCa
  set c : ℝ := C * |Ca| with hc; have hc0 : 0 ≤ c := mul_nonneg hC0 (abs_nonneg _)
  refine ⟨C, max (max y₃ y₄) (max T.floorMin (max (2 * T.B + 1)
    (max (4 * c / K.Ka) ((8 * c / K.Kb) ^ 2)))), hC0, fun y hy R A hK hA hArr => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨e₃, e₄⟩, hy0, hyB, hy₁, hy₂⟩ := hy
  have hℓ : R.params = T.stepParameters y := hA.onFamily.params_eq
  have hxy : y ≤ R.coupling := hA.onFamily.le_coupling
  have hmv := hA.abs_sub_le; have hB1 : 1 ≤ T.B := hT.B_ge
  rw [abs_le] at hmv
  have hx0 : 0 < R.coupling := by linarith
  have hx'0 : 0 < R.nextCoupling := by linarith [hmv.1]
  have hx'4 : R.nextCoupling ≤ 4 * R.coupling := by linarith [hmv.2]
  have hfit : R.params.Admissible := hℓ.symm ▸ hT.fits y hy0
  have hKf : K.Admissible R.params := hK ▸ hA.admissible.params_admissible
  have hS : WeightedResponses.LevelShareBounds R.params R.depth Ca :=
    hℓ.symm ▸ levelShareBounds_of_admissible hT hy0 R.depth hSh (hFm T hT R.depth) hFlat
  obtain ⟨b, hb, hF, hfF, G, hG, hTG, hfG⟩ := coeff y e₄ R A hK hA hArr
  have est := step y e₃ R A hK hA hArr
  have hRm : WeightedResponses.RemainderBounds R.params K (R.depth + 1) A.coldStep :=
    ⟨fun n _ hn Y W hW h => ((est n hn Y h).1 hKc).1 W hW, fun n _ hn Y W hW h => ((est n hn Y h).1 hKc).2.1 W hW,
    fun n _ hn Y W W' m hm hW hW' he h => ((est n hn Y h).1 hKc).2.2 W W' m hm hW hW' he⟩
  have hbc : |b| * Ca ≤ c * R.coupling ^ (-(3 / 2) : ℝ) := by
    have h1 : |b| * Ca ≤ |b| * |Ca| := mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
    suffices h2 : |b| * |Ca| ≤ C * R.coupling ^ (-(3 / 2) : ℝ) * |Ca| by linarith
    · exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have hb₁ : |b| * Ca ≤ K.Ka * R.nextCoupling ^ (-(1 / 2) : ℝ) / 2 :=
    hbc.trans (mul_rpow_neg_three_halves_le_site hx0 hx'0 hx'4 hKa0 hc0 (hy₁.trans hxy))
  have hb₂ : |b| * Ca ≤ K.Kb * R.nextCoupling⁻¹ / 2 :=
    hbc.trans (mul_rpow_neg_three_halves_le_total hx0 hx'0 hx'4 hKb0 hc0 (hy₂.trans hxy))
  let share := levelShareFamily R.params.coupling R.params.side (R.depth + 1)
  have hEa : 0 ≤ K.Ka * R.nextCoupling ^ (-(1 / 2) : ℝ) := by positivity
  have hEb : 0 ≤ K.Kb * R.nextCoupling⁻¹ := by positivity
  refine ⟨A.coeff + b, by simpa using hb,
    fun n y W => responseSubShare R.params.coupling A.coldStep A.coeff n y W - b * share n y W,
    fun n y W => G n y W - b * share n y W, ?_, ?_,
    coldDensityBounds_sub_of_half hfit hEa hKf.η₃_pos hKf.η₃_le hF hS.isCurvatureFamily hb₁ hfF hS.hasForm,
    coldDensityBounds_sub_of_half hfit hEb hKf.η₃_pos hKf.η₃_le hG hS.isCurvatureFamily hb₂ hfG hS.hasForm, hRm⟩
  · intro n _ hn z W _
    simp only [centeredResponse, centered, responseSubShare, share, responseAtOne, levelShareFamily,
      dite_eq_right (NeZero.ne n), hS.share_trivial n hn z]
    ring
  · intro n _ hn W hW
    have hsub (z) : centered (fun n y W => G n y W - b * share n y W) n z W =
        centered G n z W - b * centered share n z W := by
      simp only [centered]; ring
    simp only [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, hTG.sum_eq n hn W hW]; unfold share
    rw [hS.sum_centered_eq n hn W hW]; ring
end YangMills.Construction.ResponseInTheExpansion.ColdResponseCoefficient
