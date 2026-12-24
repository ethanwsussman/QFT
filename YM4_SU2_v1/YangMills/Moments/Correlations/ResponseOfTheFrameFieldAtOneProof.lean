import YangMills.Expansion.Frames.DensityOfTheFramesProof
import YangMills.Moments.Correlations.ExactSquareOfAStepProof
import YangMills.Minimizers.Chains.ChainsAtTheSameOffsets
import YangMills.Expansion.Frames.SecondOrderOfTheExpansionAtAFlatTopProof
import YangMills.Expansion.Observables.CalculusOfTheParts
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open scoped Quaternion Topology
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.MomentLaw
open TorusFields TorusLumps TorusCharts TopLevelSites TorusFrame StepCosts BlockAverages ColdStepAtMirrorFrames
  WeightedResponses ResponseInTheExpansion ResponseInTheExpansion.SingleColourFields SecondOrder Interpolation TwoLevelMixtures
namespace FrameFieldAtIdentity
open RecursionLemmas (fderiv_alongAngles_eq_zero
  hessianAtIdentity_apply_eq bilinearEval_hessian_eq contDiffAt_alongAngles)
open RecursionLemmas renaming alongAngles → angleRead
private theorem hessianAtIdentity_comp_of_colour {n N : ℕ} [NeZero n] [NeZero N] {Fd : TorusField n → TorusField N}
    {ψ : (TorusBond n → ℝ) → TorusBond N → ℝ} (hψ : ContDiffAt ℝ 2 ψ 0) (h0 : ψ 0 = 0)
    (hev : ∀ᶠ θ in 𝓝 (0 : TorusBond n → ℝ), Fd (singleColourField θ) = singleColourField (ψ θ))
    {g : TorusField N → ℝ} (hg : ContDiffThreeAt g (trivialField N))
    (hf : HasZeroColourDerivative g) (c c' : TorusBond n) : hessianAtIdentity (fun V => g (Fd V)) c c' =
      ∑ b, ∑ b', fderiv ℝ ψ 0 (Pi.single c 1) b * hessianAtIdentity g b b' * fderiv ℝ ψ 0 (Pi.single c' 1) b' := by
  have hg2 := contDiffAt_alongAngles hg
  have hz : fderiv ℝ (angleRead g) 0 = 0 := fderiv_alongAngles_eq_zero (hg2.differentiableAt (by norm_num)) hf
  have hg2' : ContDiffAt ℝ 2 (angleRead g) (ψ 0) := by rwa [h0]
  have hcomp : ContDiffAt ℝ 2 (fun θ => angleRead g (ψ θ)) 0 := hg2'.comp (0 : TorusBond n → ℝ) hψ
  have hev' : angleRead (fun V => g (Fd V)) =ᶠ[𝓝 0] fun θ => angleRead g (ψ θ) := hev.mono fun θ h => by
    show g (Fd (singleColourField θ)) = g (singleColourField (ψ θ)); rw [h]
  have hC : ContDiffAt ℝ 2 (angleRead fun V => g (Fd V)) 0 := hcomp.congr_of_eventuallyEq hev'
  rw [hessianAtIdentity_apply_eq hC]
  change _ = bilinearEval (hessianAtIdentity g) (fderiv ℝ ψ 0 (Pi.single c 1)) (fderiv ℝ ψ 0 (Pi.single c' 1))
  rw [bilinearEval_hessian_eq hg2]
  simpa [hessianAtZero, h0, hz] using (LineCalculus.second_fderiv_of_eventuallyEq_comp
    (g := angleRead g) (h := ψ) hev' hg2' hψ (Pi.single c 1) (Pi.single c' 1))
section Frames
variable (a ρ : ℝ) (m : ℕ) {L : ℕ} [NeZero L] (u : ℕ) {n : ℕ} [NeZero n]
private def frameComponent (star : Bool) (b : TorusBond (n * L)) (V : TorusField n) : imaginaryQuaternions :=
  stepFrame star a ρ m (torusSiteInFrame (torusFrame L u n) (torusFrame L u n).depth b.1, b.2)
    (readAtLevel (torusFrame L u n) (torusFrame L u n).top V)
private def frameAngle (θ : TorusBond n → ℝ) (b : TorusBond (n * L)) : ℝ :=
  ((frameComponent a ρ m u false b (singleColourField θ) : imaginaryQuaternions) : ℍ[ℝ]).imI
end Frames
open MaxwellStepProof (imIComponent frameBond chartAngles chartDerivative)
section
variable (a ρ : ℝ) (m : ℕ) {L : ℕ} [NeZero L] (u : ℕ) {n : ℕ} [NeZero n]

private abbrev frameDeriv (star : Bool) (b : TorusBond (n * L)) (c : TorusBond n) :=
  chartDerivative L u (stepFrame (F := torusFrame L u n) star a ρ m) b c
private theorem abs_imIComponent_le (w : imaginaryQuaternions) : |imIComponent w| ≤ ‖w‖ := BlockAverages.abs_imaginaryComponent_le 0 w
private theorem exists_responseMatrix (hL : Odd L) (h2 : 2 ≤ n) {g₀ C₁ κ : ℝ} (hg₀ : 0 ≤ g₀) (hC₁ : 0 ≤ C₁)
    (hcol : ∀ᶠ θ in 𝓝 (0 : TorusBond n → ℝ), ∀ b : TorusBond (n * L), b ∈ chartBonds L n →
      frameComponent a ρ m u false b (singleColourField θ) = frameAngle a ρ m u θ b • unitGenerator)
    (han : ∀ b : TorusBond (n * L), b ∈ chartBonds L n →
      IsBondAnalyticAt (stepFrame false a ρ m (torusSiteInFrame (torusFrame L u n) (torusFrame L u n).depth b.1, b.2))
        (uniformField (torusFrame L u n) (torusFrame L u n).top))
    (hzero : ∀ b : TorusBond (n * L), b ∈ chartBonds L n → frameComponent a ρ m u false b (trivialField n) = 0)
    (hgap : ∀ b : TorusBond (n * L), b ∈ chartBonds L n → ∀ c : TorusBond n,
      ‖((frameDeriv a ρ m u false b c : imaginaryQuaternions) : ℍ[ℝ]) -
          ((frameDeriv a ρ m u true b c : imaginaryQuaternions) : ℍ[ℝ])‖ ≤
        g₀ * Real.exp (-(κ * bondSiteDist L b c.1)))
    (hdec : ∀ b : TorusBond (n * L), b ∈ chartBonds L n → ∀ c : TorusBond n,
      ‖frameDeriv a ρ m u true b c‖ ≤ C₁ * Real.exp (-(κ * bondSiteDist L b c.1))) :
    ∃ Z : TorusBond (n * L) → TorusBond n → ℝ,
      (∀ g : TorusField (n * L) → ℝ, ContDiffThreeAt g (trivialField (n * L)) → HasZeroColourDerivative g →
        ∀ c c' : TorusBond n,
          hessianAtIdentity (fun V : TorusField n => g (restrictToTorus (n * L)
            (interpolatedField 1 a ρ m (readAtLevel (torusFrame L u n) (torusFrame L u n).top V) 0))) c c' =
            ∑ b : TorusBond (n * L), ∑ b' : TorusBond (n * L), Z b c * hessianAtIdentity g b b' * Z b' c') ∧
      (∀ (b : TorusBond (n * L)) (c : TorusBond n),
        |Z b c - responseKernel a ρ L u b c| ≤ g₀ * Real.exp (-(κ * bondSiteDist L b c.1))) ∧
      ∀ (b : TorusBond (n * L)) (c : TorusBond n),
        |responseKernel a ρ L u b c| ≤ (C₁ + 1) * Real.exp (-(κ * bondSiteDist L b c.1)) := by
  classical
  let W := stepFrame (F := torusFrame L u n) false a ρ m; let ψ := chartAngles L u W
  obtain ⟨hψ, hd⟩ := MaxwellStepProof.chartAngles_differential L u W han
  have h0 : ψ 0 = 0 := MaxwellStepProof.chartAngles_zero L u W fun b hb => by
    change frameComponent a ρ m u false b (singleColourField (0 : TorusBond n → ℝ)) = 0
    rw [singleColourField_zero (n := n), hzero b hb]
  have hev : ∀ᶠ θ in 𝓝 (0 : TorusBond n → ℝ), (fun V : TorusField n => restrictToTorus (n * L)
      (interpolatedField 1 a ρ m (readAtLevel (torusFrame L u n) (torusFrame L u n).top V) 0))
        (singleColourField θ) = singleColourField (ψ θ) := by
    filter_upwards [hcol] with θ hθ
    have h := MaxwellStepProof.readAtLevel_chartAngles L u W hL h2 θ hθ
    have hp : ∀ i, (torusFrame L u n).period u i = n * L :=
      period_depth_of_extent (F := torusFrame L u n) (n := n) (fun _ => rfl)
    refine Eq.trans ?_ (FrameTorusAction.restrictToTorus_readAtLevel (F := torusFrame L u n) hp (singleColourField (ψ θ)))
    refine congrArg (restrictToTorus (n * L)) (Eq.trans ?_ h.symm); unfold interpolatedField interpolatedCoords
    simp [interpolatedFrame, W, _root_.YangMills.SharedProofs.stepCoordinates_zero] <;> rfl
  refine ⟨fun b c => fderiv ℝ ψ 0 (Pi.single c 1) b, ?_, @fun b c => ?_, @fun b c => ?_⟩
  · exact fun g hg hf c c' => hessianAtIdentity_comp_of_colour hψ h0 hev hg hf c c'
  · dsimp only [ψ]; rw [hd b c]
    by_cases hb : b ∈ chartBonds L n
    · rw [if_pos hb, MaxwellStepProof.responseKernel_eq, add_sub_add_right_eq_sub, ← map_sub]
      exact (abs_imIComponent_le _).trans (hgap b hb c)
    · rw [if_neg hb, responseKernel_eq_zero_of_tree hL h2 a ρ u c hb, sub_zero, abs_zero]; positivity
  · by_cases hb : b ∈ chartBonds L n
    · rw [MaxwellStepProof.responseKernel_eq]; refine (abs_add_le _ _).trans ?_
      have t₁ := (abs_imIComponent_le _).trans (hdec b hb c)
      have t₂ : |(if IsCrossingBond (F := torusFrame L u n) (frameBond L u b) ∧
          (parentBlock L b.1, b.2) = c then (1 : ℝ) else 0)| ≤ Real.exp (-(κ * bondSiteDist L b c.1)) := by
        split_ifs with h
        · have h₁ : parentBlock L b.1 = c.1 := congrArg Prod.fst h.2
          suffices h₂ : bondSiteDist L b c.1 = 0 from h₂.symm ▸ (by simp)
          rw [bondSiteDist, h₁, _root_.YangMills.Construction.TorusFields.supDist_self]
        · simpa using (Real.exp_pos _).le
      rw [add_mul, one_mul]; exact add_le_add t₁ t₂
    · rw [responseKernel_eq_zero_of_tree hL h2 a ρ u c hb, abs_zero]; positivity
end
private theorem bondListDistance_single {L u n : ℕ} [NeZero L] [NeZero n] (b : TorusBond (n * L)) (c : TorusBond n) :
    bondListDistance (F := torusFrame L u n)
      (enclosingCell (F := torusFrame L u n) (torusSiteInFrame (torusFrame L u n) (torusFrame L u n).depth b.1))
      ![(torusSiteInFrame (torusFrame L u n) (torusFrame L u n).top c.1, c.2)] = bondSiteDist L b c.1 := by
  have : NeZero (n * (torusFrame L u n).blockSide) := inferInstanceAs (NeZero (n * L))
  erw [enclosingCell_torusSiteInFrame (F := torusFrame L u n) (n := n) (fun _ => rfl) b.1]
  simp only [bondListDistance, Finset.univ_unique, Finset.sup_singleton]
  show cellSupDist (torusSiteInFrame (torusFrame L u n) (torusFrame L u n).top (parentBlock L b.1))
    (torusSiteInFrame (torusFrame L u n) (torusFrame L u n).top c.1) = _
  rw [cellSupDist_torusFrame, siteOfCell_torusSiteInFrame, siteOfCell_torusSiteInFrame]; rfl

end FrameFieldAtIdentity
open FrameFieldAtIdentity in
theorem framesPullbackForms (hW : frameBoundsStatement)
    (hS : twoDecayingFormsSumStatement) : framesPullbackFormsStatement := by
  classical
  refine @fun a ha => ⟨0, fun _ => 1, 0, fun _ => one_pos, fun L hodd _ T hTa hTL hD hCS hOn _ _ Kr hFit => ?_⟩
  obtain ⟨c, nss, ⟨-, -, eρ, -, -, -, eδ, hc⟩, -⟩ := hOn
  obtain ⟨Cf, C, σ₀, hCf, hC1, hσ₀, hWb⟩ := hW T.coupling T.side c hD.a_ge hD.L_odd hD.L_ge hc
  have hδ : 0 < c.δ₂ := by rw [eδ]; exact hD.δc_pos
  have hC0 : 0 < C := by linarith
  obtain ⟨y₀, hy₀, h⟩ := SummableBounds.frameRadius_bounds Estimates.frameRadiusGrowth Cf C hσ₀ hδ
  refine ⟨max y₀ T.floorMin, fun y hy hRt hWy gg hg hgy k _ _ _ R d _ => ?_⟩
  have hyy : y₀ ≤ y := (le_max_left _ _).trans hy
  have hn₁ : 0 < (T.stepParameters y).n₁ := show 0 < (T.side : ℝ) ^ (1 / 640 : ℝ) by
    exact Real.rpow_pos_of_pos (by exact_mod_cast hD.L_odd.pos) _
  obtain ⟨CS, _, bS⟩ := hS (T.stepParameters y) hD.rt_pos hn₁ hD.L_odd
    ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hD.L_ge)
  refine ⟨fun _ => CS * Cf * (Cf + (C + 1)) + CS * (C + 1) * Cf, 1, y, one_pos, le_rfl, fun S t ht n _ hn => ?_⟩
  have ht' : t ≤ S.data.windowLevel := by omega
  have st := S.storedStageOnFlow ht'
  have hρ : (S.tower.stage t).anchorRadius = c.ρA := st.onFamily.onFamily.anchorRadius_eq.trans eρ.symm
  have hxy : y ≤ (S.tower.stage t).coupling := st.onFamily.onFamily.le_coupling
  have hxc : (S.tower.stage t).coupling = S.coupling t := st.coupling_eq
  set x := (S.tower.stage t).coupling with hx
  set m := frameRadius x with hmdef; set u := (S.tower.stage t).depth with hu
  have hLo : Odd (T.stepParameters y).side := hD.L_odd
  have hn4 : 4096 ≤ n := hD.n₀_ge.trans hn; have h2 : 2 ≤ n := by omega
  have hx1 : 1 ≤ x := hy₀.trans (hyy.trans hxy)
  obtain ⟨hm16, f₁, -, f₂, hBm⟩ := h x (hyy.trans hxy)
  have hn₀ : 64 ≤ (T.stepParameters y).n₀ := by
    have := hD.n₀_ge
    show 64 ≤ T.n₀; omega
  have htop : IsCubicTopTorus T.side u (T.stepParameters y).n₀ (torusFrame (T.stepParameters y).side u n) :=
    ⟨rfl, rfl, n, fun _ => rfl, hn⟩
  have hold (V : TorusField n) (hV : IsCold (5 / 4 * σ₀) V) :
      FrameBoundsAt T.coupling T.side c Cf C σ₀ x m u (T.stepParameters y).n₀ (torusFrame (T.stepParameters y).side u n)
        (readAtLevel (torusFrame (T.stepParameters y).side u n) (torusFrame (T.stepParameters y).side u n).top V) :=
      hWb σ₀ x m u _ hσ₀ le_rfl hm16 hn₀ f₁ f₂ _ _ htop (SharedProofs.isSmallCurvature_readAtLevel hV)
  have hs0 : 0 < 5 / 4 * σ₀ := by positivity
  have hcoldflat : IsCold (5 / 4 * σ₀) (trivialField n) := TermCalculus.isCold_trivialField hs0 n
  have hsmall (star : Bool) (V : TorusField n) (hV : IsCold (5 / 4 * σ₀) V) : FrameSmallness star T.coupling
    (S.tower.stage t).anchorRadius c.δ₂ c.κ₂ C σ₀ c.Kk m (readAtLevel (torusFrame (T.stepParameters y).side u n)
    (torusFrame (T.stepParameters y).side u n).top V) := hρ.symm ▸ (hold V hV).2.1 star
  have hchart (b : TorusBond (n * (T.stepParameters y).side)) (hb : b ∈ chartBonds (T.stepParameters y).side n) :
      (torusSiteInFrame (torusFrame (T.stepParameters y).side u n) (torusFrame (T.stepParameters y).side u n).depth b.1,
        b.2) ∈ chordBonds (finiteCells (torusFrame (T.stepParameters y).side u n)) := by
    exact (ResponseInTheExpansion.SharedEstimates.mem_chartBonds_iff hLo h2 u b).mp hb
  have hcol : ∀ᶠ θ in 𝓝 (0 : TorusBond n → ℝ), ∀ b : TorusBond (n * (T.stepParameters y).side), b ∈
    chartBonds (T.stepParameters y).side n → frameComponent T.coupling (S.tower.stage t).anchorRadius m u false b
    (singleColourField θ) = frameAngle T.coupling (S.tower.stage t).anchorRadius m u θ b • unitGenerator := by
    filter_upwards [MaxwellStepProof.eventually_curvature_lt hs0] with θ hθ' b hb
    have hθ : TorusFields.IsCold (5 / 4 * σ₀) (singleColourField θ) := fun x i j _ => hθ' (x, i, j)
    have hg₁ := (hsmall false _ hθ).gauge_covariant _ (hchart b hb) (fun _ => colourRotation (Real.pi / 2))
    erw [MaxwellStepProof.gaugeTransform_halfRotation_topField (L := (T.stepParameters y).side) (u := u) θ] at hg₁
    exact MaxwellStepProof.eq_smul_unitGenerator_of_fixed _ (Subtype.ext hg₁.symm)
  have hzero (b : TorusBond (n * (T.stepParameters y).side)) (hb : b ∈ chartBonds (T.stepParameters y).side n) :
      frameComponent T.coupling (S.tower.stage t).anchorRadius m u false b (trivialField n) = 0 := by
    rw [frameComponent, hρ]
    exact stepFrame_uniformField_zero (F := torusFrame (T.stepParameters y).side u n) hc hm16
      ⟨rfl, n, by omega, fun _ => rfl⟩ _
  have hrate : 2 * (T.stepParameters y).weightRate ≤ c.δ₂ / 4 := by
    have h₁ : T.rt ≤ T.δc / 2 ^ 14 := hD.rt_le
    have h₂ : (T.stepParameters y).weightRate = T.rt / 2 ^ 10 := rfl
    rw [h₂, eδ]; linarith [hD.δc_pos]
  have hexp (d : ℕ) : Real.exp (-(c.δ₂ / 4 * (d : ℝ))) ≤ Real.exp (-(2 * (T.stepParameters y).weightRate * (d : ℝ))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg d)))
  have hx0 : 0 < x := by linarith
  have hE : Real.exp (-(c.δ₂ / 4 * (m : ℝ))) ≤ x ^ (-(1 / 2) : ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (-2 : ℝ) ≤ -(1 / 2)))
    rwa [Real.rpow_neg hx0.le, Real.rpow_ofNat, ← one_div, le_div_iff₀ (by positivity), mul_comm]
  have hdist := bondListDistance_single (L := (T.stepParameters y).side) (u := u) (n := n)
  have hunit : AreUnitVectors ![unitGenerator] := fun l => by
    fin_cases l
    exact norm_unitGenerator
  have hgap (b : TorusBond (n * (T.stepParameters y).side)) (hb : b ∈ chartBonds (T.stepParameters y).side n)
      (z : TorusBond n) :
        ‖((frameDeriv T.coupling (S.tower.stage t).anchorRadius m u false b z : imaginaryQuaternions) : ℍ[ℝ]) -
            ((frameDeriv T.coupling (S.tower.stage t).anchorRadius m u true b z : imaginaryQuaternions) : ℍ[ℝ])‖ ≤
          (Cf * x ^ (-(1 / 2) : ℝ)) *
            Real.exp (-(2 * (T.stepParameters y).weightRate * bondSiteDist (T.stepParameters y).side b z.1)) := by
    unfold frameDeriv MaxwellStepProof.chartDerivative MaxwellStepProof.frameBond
    by_cases hbig : ∀ i, 4 * m + 5 < (torusFrame (T.stepParameters y).side u n).extent i
    · have hnear := ((hold (trivialField n) hcoldflat).1 hbig _ (hchart b hb)).2 1
        ![(torusSiteInFrame (torusFrame (T.stepParameters y).side u n)
          (torusFrame (T.stepParameters y).side u n).top z.1, z.2)] ![unitGenerator] le_rfl (by norm_num) hunit
      rw [hρ]; refine (show _ ≤ _ from hnear).trans ?_
      rw [hdist, mul_add, neg_add, Real.exp_add, mul_assoc Cf]; apply mul_le_mul_of_nonneg_left _ hCf.le
      refine mul_le_mul hE (le_trans ?_ (hexp _)) (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _); gcongr
      exact le_max_right _ _
    · have e := fun (b : (torusFrame (T.stepParameters y).side u n).Site (torusFrame (T.stepParameters y).side u n).depth × Fin 4) =>
        show stepFrame false T.coupling (S.tower.stage t).anchorRadius m (F := torusFrame (T.stepParameters y).side u n) b =
          stepFrame true T.coupling (S.tower.stage t).anchorRadius m (F := torusFrame (T.stepParameters y).side u n) b from funext fun _ => by
            simp [stepFrame, bondFrameCoord, hbig]
      rw [e, sub_self, norm_zero]; positivity [(Real.rpow_nonneg hx0.le _ : 0 ≤ x ^ (-(1 / 2) : ℝ))]
  have hdec (b : TorusBond (n * (T.stepParameters y).side)) (hb : b ∈ chartBonds (T.stepParameters y).side n)
      (z : TorusBond n) : ‖frameDeriv T.coupling (S.tower.stage t).anchorRadius m u true b z‖ ≤
          C * Real.exp (-(2 * (T.stepParameters y).weightRate * bondSiteDist (T.stepParameters y).side b z.1)) := by
    have h₁ := (hsmall true (trivialField n) hcoldflat).deriv_decay _ (hchart b hb) 1
      ![(torusSiteInFrame (torusFrame (T.stepParameters y).side u n)
        (torusFrame (T.stepParameters y).side u n).top z.1, z.2)] ![unitGenerator] le_rfl (by norm_num) hunit
    rw [hdist] at h₁; exact h₁.trans (mul_le_mul_of_nonneg_left (hexp _) hC0.le)
  have hg₀ : 0 ≤ Cf * x ^ (-(1 / 2) : ℝ) := mul_nonneg hCf.le (Real.rpow_nonneg hx0.le _)
  obtain ⟨Z, z₁, z₂, z₃⟩ := exists_responseMatrix T.coupling (S.tower.stage t).anchorRadius m
    (L := (T.stepParameters y).side) u (n := n) hLo h2 hg₀ hC0.le hcol
      (fun b hb => (hsmall false (trivialField n) hcoldflat).analytic _ (hchart b hb)) hzero hgap hdec
  refine ⟨Z, fun g hg hf c₁ c₂ => z₁ g hg hf c₁ c₂, fun Y e he q hq v w => ?_⟩
  -- Expand the difference in its two slots while the matrix estimates are available.
  rw [← hxc]
  let M := responseKernel (T.stepParameters y).coupling (S.tower.stage t).anchorRadius
    (T.stepParameters y).side u (n := n)
  let r := x ^ (-(1 / 2) : ℝ); have hr : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hZ (b) : |Z b w| ≤ (Cf + (C + 1)) *
      Real.exp (-(2 * (T.stepParameters y).weightRate * bondSiteDist (T.stepParameters y).side b w.1)) := by
    rw [add_mul]
    have hgap' := (z₂ b w).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCf.le hr) (Real.exp_pos _).le)
    exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hgap')).trans (add_le_add le_rfl (z₃ b w))
  have s₁ := bS n Y v w e (Cf * r) (Cf + (C + 1)) q
    (fun b => Z b v - M b v) (fun b => Z b w) he hg₀ (by positivity) hq (fun b => z₂ b v) hZ
  have s₂ := bS n Y v w e (C + 1) (Cf * r) q
    (fun b => M b v) (fun b => Z b w - M b w) he (by positivity) hg₀ hq (fun b => z₃ b v) (fun b => z₂ b w)
  let s := TorusLumps.sitesInBlocks (T.stepParameters y).side {Y}
  change |(∑ z ∈ s, bilinearEval (q z) (fun b => Z b v) (fun b => Z b w)) -
    ∑ z ∈ s, bilinearEval (q z) (fun b => M b v) (fun b => M b w)| ≤ _ * r * e / _
  rw [← Finset.sum_sub_distrib]
  simp_rw [RecursionLemmas.bilinear_sub_bilinear]; rw [Finset.sum_add_distrib]
  refine (abs_add_le _ _).trans ((add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans s₁)
    ((Finset.abs_sum_le_sum_abs _ _).trans s₂)).trans_eq ?_)
  rw [← add_div]; exact congrArg (· / (T.stepParameters y).weight (tripleDiam Y v w)) (by ring)
end YangMills.Construction.MomentLaw
end
