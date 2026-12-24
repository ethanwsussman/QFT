import YangMills.Moments.Correlations.PathFormAboutASiteProof
import YangMills.Moments.Correlations.FarLevelNearTheScale
import YangMills.Flow.Observables.TheCasesOffABoxAreTheMirrorProof
import YangMills.Moments.Correlations.GaussianChainOfTheLaw
import YangMills.Expansion.Bounds.RimMomentsOfALawProof
section
section
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.MomentLaw
def classicalFormsAnnihilateClosedStatement : Prop :=
  ForAllPoints fun Λ _ _ _ S => ∀ t ≤ S.data.windowLevel, ∀ (n : ℕ) [NeZero n], Λ.stepParams.n₀ ≤ n → ∀ (y : TorusFields.TorusSite n)
    (h : WeightedResponses.PlaquetteWeight (WeightedResponses.fineSide Λ.stepParams.side (S.tower.stage t).depth n)),
    AnnihilatesGradients (classicalRemainder S.tower S.resp t n h y) ∧ AnnihilatesClosedForms (classicalQuadratic S.tower S.resp t n h y) ∧
    ((∀ p, WeightedResponses.IsPlaquetteAt Λ.stepParams.side (S.tower.stage t).depth y p → h p = 0) →
      classicalQuadratic S.tower S.resp t n h y = 0)
end YangMills.Construction.MomentLaw

namespace YangMills.Construction.MomentLaw.ClosedFormAnnihilation
open TorusFields WeightedResponses
variable {n : ℕ} [NeZero n]
theorem bilinearEval_eq_of_curl_of_closed {q : BondBilinear n} (hq : AnnihilatesClosedForms q)
    {A A' : TorusBond n → ℝ} (h : ∀ p, curl A p = curl A' p) (B : TorusBond n → ℝ) :
    bilinearEval q A B = bilinearEval q A' B ∧ bilinearEval q B A = bilinearEval q B A' := by
  have hd (p : TorusPlaquette n) : curl (fun b => A b - A' b) p = 0 := by
    have hp := h p; simp only [curl] at hp ⊢; linarith
  simpa only [bilinearEval, sub_mul, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hq (fun b => A b - A' b) hd B
end YangMills.Construction.MomentLaw.ClosedFormAnnihilation
end
namespace YangMills.Construction.MomentLaw
open MeasureTheory
noncomputable section
open YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.StepSettings YangMills.Construction.StepGas YangMills.Construction.WeightedResponses YangMills.Construction.ResponseInTheExpansion YangMills.Construction.BlockAverages YangMills.Construction.LumpContours
theorem MomentPoint.parentBlock_originSite {Λ : MomentParameters} (S : MomentPoint Λ) (hodd : Odd Λ.stepParams.side)
    (u n : ℕ) [NeZero n] :
    parentBlock Λ.stepParams.side (S.originSite u (n * Λ.stepParams.side)) = S.originSite (u + 1) n := by
  have hz : (0 : Fin 4 → ℤ) ∈ centredCube Λ.stepParams.side := by
    refine (BlockOffsets.mem_centredCube_iff _).mpr fun i => ?_; have := hodd.pos
    simp only [Pi.zero_apply]; omega
  have e : BlockOffsets.blockPoint Λ.stepParams.side 0 0 = 0 := funext fun i => by simp [BlockOffsets.blockPoint]
  have z (m : ℕ) : (siteOfInt (0 : Fin 4 → ℤ) : TorusSite m) = 0 := funext fun i => by simp [siteOfInt]
  simpa only [MomentPoint.originSite, e, z] using BlockOffsets.parentBlock_blockPoint (n := n) hodd 0 0 hz
section Boxes
variable {n : ℕ} [NeZero n]
def PlaquetteInBox (o : TorusSite n) (r : ℝ) (p : TorusPlaquette n) : Prop :=
  p.2.1 < p.2.2 ∧ ∀ c ∈ plaquetteVertices p.1 p.2.1 p.2.2, c ∈ supBall o r
def boxCurvature (o : TorusSite n) (r : ℝ) (W : TorusField n) : ℝ :=
  ⨆ p : {p : TorusPlaquette n // PlaquetteInBox o r p}, curvature W p.1.1 p.1.2.1 p.1.2.2
def axialCoords (ℓ : YangMills.Construction.TorusLumps.StepParameters) (W : TorusField n) (o : TorusSite n)
    (b : TorusBond n) : imaginaryQuaternions := minimalLog (gaugeTransform (axialGaugeAt ℓ W o) W b)
def cutoffProfile (o : TorusSite n) (m : ℕ) (z : TorusSite n) : ℝ :=
  max 0 (min 1 ((2 * (m : ℝ) - 1 - (TorusFields.supDist z o : ℝ)) / ((m : ℝ) - 1)))
def cutoffCoords (ℓ : YangMills.Construction.TorusLumps.StepParameters) (W : TorusField n) (o : TorusSite n)
    (m : ℕ) (b : TorusBond n) : imaginaryQuaternions := cutoffProfile o m b.1 • axialCoords ℓ W o b
def toColourForm (B : TorusBond n → imaginaryQuaternions) : ColourForm n := fun e b => imaginaryComponent e (B b)
open scoped Quaternion in
attribute [local instance] quaternionBorel quaternionBorelSpace in
theorem measurable_toColourForm_axialCoords (hlog : MeasurableQuaternion
    (fun g : UnitQuaternion => ((minimalLog g : imaginaryQuaternions) : ℍ[ℝ]))) (ℓ : TorusLumps.StepParameters)
    (o : TorusSite n) : Measurable fun W : TorusField n => (toColourForm (axialCoords ℓ W o) : ColourForm n) := by
  refine Measurable.of_eval fun e => Measurable.of_eval fun b => ?_
  have hg : Measurable fun W : TorusField n => axialGaugeAt ℓ W o := Measurable.of_eval fun z => by
    refine ClusterExpansionOfAStep.GasWeight.measurable_pathHolonomy
      (fun W : TorusField n => readAtLevel (stepBlockFrame ℓ.side n) 1 W) (fun x i => ?_) _ _
    exact (measurable_pi_apply i).comp (measurable_pi_apply _)
  have ht : Measurable fun W : TorusField n => ResponseInTheExpansion.gaugeTransform (axialGaugeAt ℓ W o) W b := by
    have h (y : TorusSite n) := (measurable_pi_apply y).comp hg
    have hv : Measurable fun W : TorusField n => W b.1 b.2 := (measurable_pi_apply _).comp (measurable_pi_apply _)
    exact ((h _).mul hv).mul (h _).inv
  have hm := Measurable.comp hlog ht
  fin_cases e
  · exact Quaternion.continuous_imI.measurable.comp hm
  · exact Quaternion.continuous_imJ.measurable.comp hm
  · exact Quaternion.continuous_imK.measurable.comp hm
def expField (v : ℝ) (B : TorusBond n → imaginaryQuaternions) : TorusField n := fun x i => expUnit (v • B (x, i))
def weightedCurvatureNorm {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (ω : TorusPlaquette n → ℝ) (q : ENNReal)
    (X : Ω → ColourForm n) : ENNReal :=
  ⨆ p : OrientedPlaquette n, ENNReal.ofReal (ω p.1) * eLpNorm (fun e => curlNorm (X e) p.1) q μ
end Boxes
namespace CutoffProfile
variable {n : ℕ} (o z : TorusSite n)
theorem nonneg (m : ℕ) : 0 ≤ cutoffProfile o m z := le_max_left _ _
theorem le_one (m : ℕ) : cutoffProfile o m z ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem abs_le_one (m : ℕ) : |cutoffProfile o m z| ≤ 1 := (abs_of_nonneg (nonneg o z m)).trans_le (le_one o z m)
theorem eq_one_of_le {m : ℕ} (hm : 2 ≤ m) (h : (TorusFields.supDist z o : ℝ) ≤ m) : cutoffProfile o m z = 1 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) - 1 := by linarith
  exact (le_one o z m).antisymm (le_max_of_le_right (le_min le_rfl ((le_div_iff₀ hp).mpr (by linarith))))
theorem eq_zero_of_le {m : ℕ} (hm : 1 ≤ m)
    (h : 2 * (m : ℝ) - 1 ≤ (TorusFields.supDist z o : ℝ)) : cutoffProfile o m z = 0 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hm')))
theorem eq_zero_of_far {m : ℕ} (hm : 2 ≤ m) (h : 2 * m ≤ TorusFields.supDist z o + 1) : cutoffProfile o m z = 0 := by
  have h' : 2 * (m : ℝ) ≤ (TorusFields.supDist z o : ℝ) + 1 := by exact_mod_cast h
  exact eq_zero_of_le o z (by omega) (by linarith only [h'])
theorem dist_le_of_ne_zero {m : ℕ} (hm : 2 ≤ m) (h : cutoffProfile o m z ≠ 0) : TorusFields.supDist z o + 2 ≤ 2 * m :=
  Decidable.byContradiction fun hn => h (eq_zero_of_far o z hm (by omega))
theorem abs_sub_le_of_adjacent (z' : TorusSite n) {m : ℕ} (hm : 2 ≤ m)
    (h1 : TorusFields.supDist z o ≤ TorusFields.supDist z' o + 1)
    (h2 : TorusFields.supDist z' o ≤ TorusFields.supDist z o + 1) :
    |cutoffProfile o m z - cutoffProfile o m z'| ≤ 1 / ((m : ℝ) - 1) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) - 1 := by linarith
  have h1' : (TorusFields.supDist z o : ℝ) ≤ (TorusFields.supDist z' o : ℝ) + 1 := by exact_mod_cast h1
  have h2' : (TorusFields.supDist z' o : ℝ) ≤ (TorusFields.supDist z o : ℝ) + 1 := by exact_mod_cast h2
  refine (abs_max_min_sub_le _ _ _ _).trans ?_; rw [← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hp.le
theorem norm_cutoffCoords_bounds [NeZero n] (ℓ : TorusLumps.StepParameters) (W : TorusField n) (O : TorusSite n) {m : ℕ} (hm : 1 ≤ m)
    {v : ℝ} (hv : 0 ≤ v)
    (hax : ∀ c : TorusBond n, c.1 ∈ supBall O (2 * (m : ℝ)) → c.1 + TorusFields.unitStep n c.2 ∈ supBall O (2 * (m : ℝ)) →
      ‖(axialCoords ℓ W O c : Quaternion ℝ)‖ ≤ 4 * ((TorusFields.supDist c.1 O : ℝ) + 1) * v) (c : TorusBond n) :
    ‖cutoffCoords ℓ W O m c‖ ≤ 4 * ((TorusFields.supDist c.1 O : ℝ) + 1) * v ∧ ‖cutoffCoords ℓ W O m c‖ ≤ 8 * (m : ℝ) * v := by
  by_cases h : 2 * (m : ℝ) - 1 ≤ (TorusFields.supDist c.1 O : ℝ)
  · rw [cutoffCoords, CutoffProfile.eq_zero_of_le O c.1 hm h, zero_smul, norm_zero]
    exact ⟨by positivity, by positivity⟩
  have hn' : (TorusFields.supDist (c.1 + TorusFields.unitStep n c.2) O : ℝ) ≤ TorusFields.supDist c.1 O + 1 :=
    by exact_mod_cast BoxGaussian.supDist_add_unitStep_le_succ c.1 O c.2
  have hA := hax c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  have hc : ‖cutoffCoords ℓ W O m c‖ ≤ ‖(axialCoords ℓ W O c : Quaternion ℝ)‖ := by
    rw [cutoffCoords, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (CutoffProfile.abs_le_one O c.1 m)
  exact ⟨hc.trans hA, (hc.trans hA).trans (mul_le_mul_of_nonneg_right (by linarith) hv)⟩
end CutoffProfile
section ColdSituation
variable {n : ℕ} [NeZero n]
abbrev coldSettingOver (R : StepSetup) (V : TorusField n) : ChartSetting R n := coldChartSetting R V
def coldExpectation (R : StepSetup) (V : TorusField n) (G : FreeCoords (coldSettingOver R V).free → ℝ) : ℝ :=
  weightedMean (chartDensity (coldSettingOver R V)) G
def coldFreeLaw (R : StepSetup) (V : TorusField n) : Measure (FreeCoords (coldSettingOver R V).free) :=
  ((∫⁻ η, ENNReal.ofReal (chartDensity (coldSettingOver R V) η))⁻¹) •
    (volume.withDensity fun η => ENNReal.ofReal (chartDensity (coldSettingOver R V) η))
/-- A single normalization is used for both coordinate moments and the fine-field step. -/
structure ColdLawFacts (R : StepSetup) (V : TorusField n) : Prop where
  isProb : IsProbabilityMeasure (coldFreeLaw R V)
  expectation : ∀ G, coldExpectation R V G = ∫ η, G η ∂coldFreeLaw R V
  balls : ∀ᵐ η ∂coldFreeLaw R V, ∀ b, coordNorm (η b) < R.ballRadius
def freeCoordForm {R : StepSetup} (s : ChartSetting R n) (η : FreeCoords s.free) :
    ColourForm (n * R.params.side) := fun e b =>
  open Classical in if hb : b ∈ s.free then η ⟨b, hb⟩ e else 0
omit [NeZero n] in
theorem measurable_freeCoordForm {R : StepSetup} (s : ChartSetting R n) :
    Measurable fun η : FreeCoords s.free => freeCoordForm s η := by
  refine measurable_pi_iff.2 fun e => measurable_pi_iff.2 fun b => ?_
  unfold freeCoordForm; by_cases hb : b ∈ s.free
  · simp only [dif_pos hb]
    exact (EuclideanSpace.proj (𝕜 := ℝ) e).continuous.measurable.comp (measurable_pi_apply _)
  · simp only [dif_neg hb]; exact measurable_const
def IsSlowlyVaryingPair (L : ℕ) (c : ℝ) (ω : TorusPlaquette (n * L) → ℝ) (ω' : TorusPlaquette n → ℝ) : Prop :=
  ∀ (p : TorusPlaquette (n * L)) (p' : TorusPlaquette n),
    ω p ≤ Real.exp (c * (1 + (TorusFields.supDist (parentBlock L p.1) p'.1 : ℝ))) * ω' p'
omit [NeZero n] in
theorem isSlowlyVaryingPair_one {L : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsSlowlyVaryingPair L c (fun _ : TorusPlaquette (n * L) => 1) (fun _ : TorusPlaquette n => 1) := fun p p' => by
  rw [mul_one]; exact Real.one_le_exp (mul_nonneg hc (by linarith))
end ColdSituation
namespace MomentPoint
variable {Λ : MomentParameters} (S : MomentPoint Λ)
variable (u n : ℕ) [NeZero n]
def localCurvature (W : TorusField n) : ℝ := boxCurvature (S.originSite u n) (2 * S.rangeSq) W
structure IsGoodConfig (W : TorusField n) (Y : Finset (TorusSite n)) : Prop where
  disjoint_lumps : Disjoint Y (supBall (S.originSite u n) (8 * S.rangeSq))
  curvature_le : S.localCurvature u n W ≤ S.scaleCoupling ^ (-(1 / 4) : ℝ)
def cutoffLie (W : TorusField n) : TorusBond n → imaginaryQuaternions :=
  cutoffCoords Λ.stepParams W (S.originSite u n) S.rangeSq
def smoothedField (W : TorusField n) : TorusField n := expField 1 (S.cutoffLie u n W)
def cutoffColourForm (W : TorusField n) : ColourForm n := toColourForm (S.cutoffLie u n W)
def distanceWeight (p : TorusPlaquette n) : ℝ :=
  Real.exp (-(Λ.stepParams.weightRate / 8 * max 0 ((TorusFields.supDist p.1 (S.originSite u n) : ℝ) - (S.radius : ℝ))))
theorem distanceWeight_le_one (hrt : 0 ≤ Λ.stepParams.rt) (u n : ℕ) [NeZero n] (p : TorusPlaquette n) :
    S.distanceWeight u n p ≤ 1 := by
  rw [distanceWeight, Real.exp_le_one_iff, neg_nonpos]
  have : 0 ≤ Λ.stepParams.weightRate := by unfold TorusLumps.StepParameters.weightRate; positivity
  positivity
end MomentPoint
end

section ColourCoordinates
open BlockAverages WeightedResponses ResponseInTheExpansion TorusFields
open scoped Quaternion

theorem imaginaryComponent_smul (e : Fin 3) (r : ℝ) (w : imaginaryQuaternions) :
    imaginaryComponent e (r • w) = r * imaginaryComponent e w := (imaginaryComponentLinear e).map_smul r w

private theorem imaginaryComponent_sub (e : Fin 3) (u w : imaginaryQuaternions) : imaginaryComponent e
    (u - w) = imaginaryComponent e u - imaginaryComponent e w := (imaginaryComponentLinear e).map_sub u w

theorem imaginaryComponent_toImaginary (e : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    imaginaryComponent e (ColdStepAtMirrorFrames.toImaginary v) = v e := by
  fin_cases e <;> rfl

variable {m : ℕ} (F G : TorusBond m → imaginaryQuaternions)
theorem curlNorm_zero (p : TorusPlaquette m) : curlNorm (0 : ColourForm m) p = 0 := by
  simp [curlNorm, WeightedResponses.curl]
theorem curlNorm_toColourForm (p : TorusPlaquette m) : curlNorm (toColourForm F) p = ‖lieFormCurl F p‖ := by
  have hcomp (e : Fin 3) : WeightedResponses.curl (toColourForm F e) p = imaginaryComponent e (lieFormCurl F p) := by
    simp only [WeightedResponses.curl, toColourForm, lieFormCurl, imaginaryComponent_add, imaginaryComponent_sub]
  simp only [curlNorm, hcomp, sq]
  rw [← AdjointInvariantForms.inner_eq_sum_imaginaryComponent, real_inner_self_eq_norm_sq]
  exact Real.sqrt_sq (norm_nonneg _)

theorem toColourForm_add : (fun e b => toColourForm F e b + toColourForm G e b) = toColourForm fun b => F b + G b :=
  funext fun e => funext fun b => (imaginaryComponent_add e (F b) (G b)).symm
theorem toColourForm_sub : (fun e b => toColourForm F e b - toColourForm G e b) = toColourForm fun b => F b - G b :=
  funext fun e => funext fun b => (imaginaryComponent_sub e (F b) (G b)).symm
theorem pushColours_toColourForm (L : ℕ) [NeZero L] (n : ℕ) [NeZero n] (a ρA : ℝ) (u : ℕ) (A : TorusBond n →
    imaginaryQuaternions) : pushColours a ρA L u (toColourForm A) = toColourForm (responseOfLieForm a ρA L u A) := by
  funext e b
  simp only [pushColours, WeightedResponses.responseMap, toColourForm, responseOfLieForm,
    imaginaryComponent_sum, imaginaryComponent_smul]
end ColourCoordinates

section
open TorusFields TorusLumps WeightedResponses
abbrev MomentPoint.SupportNearQuadraticAt {Λ : MomentParameters} (S : MomentPoint Λ) (C c : ℝ) : Prop :=
    ∀ (i : Fin Λ.k) (q : StageState S.tower S.lastSeparated (S.levelSide S.lastSeparated)),
    IsLiveState Λ.stepParams (S.tower.stage S.lastSeparated).coupling (S.tower.stage S.lastSeparated).labelWeight
      q.1 q.2.1 q.2.2 →
    S.IsGoodConfig S.lastSeparated (S.levelSide S.lastSeparated) q.1 q.2.1 →
    |S.supportTotal S.lastSeparated (S.levelSide S.lastSeparated) i q -
        1 / 2 * colourEval (S.supportForm S.lastSeparated (S.levelSide S.lastSeparated) i)
          (S.cutoffColourForm S.lastSeparated (S.levelSide S.lastSeparated) q.1)
          (S.cutoffColourForm S.lastSeparated (S.levelSide S.lastSeparated) q.1)| ≤
      C * ((S.range : ℝ) ^ 7 * S.localCurvature S.lastSeparated (S.levelSide S.lastSeparated) q.1 ^ 3 +
        (S.range : ℝ) ^ 6 * S.scaleCoupling ^ (-(1 / 2) : ℝ) *
          S.localCurvature S.lastSeparated (S.levelSide S.lastSeparated) q.1 ^ 2 +
        (S.range : ℝ) ^ 4 * Real.exp (-(c * (S.range : ℝ) ^ 2)) *
          S.meanScore S.lastSeparated (S.levelSide S.lastSeparated) i q)
def supportTotalNearQuadraticStatement : Prop :=
  ForAllPoints fun _ C c X₀ S => X₀ ≤ S.scaleCoupling → S.SupportNearQuadraticAt (C 0) c
end

noncomputable section
open scoped Quaternion Classical
def weightedFormSize {n : ℕ} [NeZero n] (κ : ℝ) (Y : TorusFields.TorusSite n)
    (A : TorusFields.TorusBond n → BlockAverages.imaginaryQuaternions) : ℝ :=
  ∑ e : TorusFields.TorusBond n, Real.exp (-(κ * (TorusFields.supDist Y e.1 : ℝ))) * ‖A e‖
def crossingComponent (P : TorusLumps.StepParameters) {n : ℕ}
    (A : TorusFields.TorusBond n → BlockAverages.imaginaryQuaternions)
    (b : TorusFields.TorusBond (n * P.side)) : BlockAverages.imaginaryQuaternions :=
  if BlockAverages.IsCrossingBond (F := TorusLumps.stepBlockFrame P.side n)
      (StepCosts.torusSiteInFrame (TorusLumps.stepBlockFrame P.side n) 0 b.1, b.2) then
    A (TorusLumps.parentBlock P.side b.1, b.2) else 0
def frameOverCutTopStatement : Prop :=
  ∀ (P : TorusLumps.StepParameters) (c : ColdStepAtMirrorFrames.ColdChainParameters), 1 ≤ P.coupling → Odd P.side →
    c.Admissible P.coupling P.side → ∃ K : ℝ, 0 ≤ K ∧
    ∀ (t m n : ℕ) [NeZero n] (A : TorusFields.TorusBond n → BlockAverages.imaginaryQuaternions),
      16 ≤ m → 4 * m + 5 < n → 64 ≤ n → (∀ u : ℝ, 0 ≤ u → u ≤ 1 → TorusFields.IsCold c.s₀ (expField u A)) →
      (∀ b : TorusFields.TorusBond (n * P.side), b ∉ StepCosts.chartBonds P.side n →
        ResponseInTheExpansion.responseOfLieForm P.coupling c.ρA P.side t A b = 0) ∧
      ∀ b ∈ StepCosts.chartBonds P.side n,
        ‖((StepCosts.frameCoord P c.ρA t m (expField 1 A) b + crossingComponent P A b -
            ResponseInTheExpansion.responseOfLieForm P.coupling c.ρA P.side t A b :
              BlockAverages.imaginaryQuaternions) : ℍ[ℝ])‖ ≤
          K * weightedFormSize (c.δ₁ / 2) (TorusLumps.parentBlock P.side b.1) A ^ 2 + K * Real.exp (-(c.δ₂ * m)) ∧
        ‖((ResponseInTheExpansion.responseOfLieForm P.coupling c.ρA P.side t A b - crossingComponent P A b :
              BlockAverages.imaginaryQuaternions) : ℍ[ℝ])‖ ≤
          K * weightedFormSize (c.δ₁ / 2) (TorusLumps.parentBlock P.side b.1) A
end

def coldGroundMomentsAt (T : RenormalizationStepParameters.ParameterAssignment) (y : ℝ) : Prop := ∀ q : ℕ, ∃ C : ℝ,
    0 ≤ C ∧ ∀ (R : StepSettings.StepSetup), R.OnParameters T y → 0 < R.coupling → ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n →
    ∀ V : TorusFields.TorusField n, TorusFields.IsCold T.threshold V → ColdLawFacts R V ∧ ∀ b, ∫⁻ η, ENNReal.ofReal
    (StepSettings.coordNorm (η b) ^ (2 * q)) ∂(coldFreeLaw R V) ≤ ENNReal.ofReal (C * (R.coupling ^ q)⁻¹)
def coldGroundMomentsStatement : Prop := ResponseInTheExpansion.HoldsOnParameterFamilies coldGroundMomentsAt

open ProbabilityTheory
section
def coldFineFieldStatement : Prop :=
  ForAllPoints fun Λ C _ X₀ S => X₀ ≤ S.scaleCoupling → ∀ (d n : ℕ) [NeZero n], d < S.logIndex →
    n = S.levelSide (S.lastSeparated + d + 1) →
    ∀ (V : TorusFields.TorusField n) (Y : Finset (TorusFields.TorusSite n)), S.IsGoodConfig (S.lastSeparated + d + 1) n V Y →
    let R := (S.tower.stage (S.lastSeparated + d)).toStepSetup
    let W := S.smoothedField (S.lastSeparated + d + 1) n V
    let s := coldSettingOver R W; let μ := coldFreeLaw R W
    let o := S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side)
    let X := fun (η : StepSettings.FreeCoords s.free) e b =>
      pushColours Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side (S.lastSeparated + d)
        (S.cutoffColourForm (S.lastSeparated + d + 1) n V) e b + freeCoordForm s η e b
    ∃ E : Set (StepSettings.FreeCoords s.free), MeasurableSet E ∧
    (∀ η : StepSettings.FreeCoords s.free, (∀ b, StepSettings.coordNorm (η b) < R.ballRadius) → η ∈ E →
      boxCurvature o (2 * S.rangeSq) (s.field η) ≤ S.scaleCoupling ^ (-(1 / 4) : ℝ)) ∧
    ColdLawFacts R W ∧ (∀ η : StepSettings.FreeCoords s.free, (∀ b, StepSettings.coordNorm (η b) < R.ballRadius) →
      ∀ p : WeightedResponses.OrientedPlaquette (n * Λ.stepParams.side), curlNorm (X η) p.1 ≤ 1) ∧
    (∀ N : ℕ, μ Eᶜ ≤ ENNReal.ofReal (C N * S.scaleCoupling ^ (-(N : ℝ)))) ∧
    (∀ (p : WeightedResponses.OrientedPlaquette (n * Λ.stepParams.side)) (q : ℕ), 1 ≤ q →
      TorusFields.supDist p.1.1 o + 1 ≤ S.rangeSq →
      eLpNorm (E.indicator (fun η => curlNorm (fun e b =>
        toColourForm (axialCoords Λ.stepParams (s.field η) o) e b - X η e b) p.1)) (q : ENNReal) μ ≤
      ENNReal.ofReal (C q * (1 + (TorusFields.supDist p.1.1 o : ℝ)) ^ 2 *
        ((S.range : ℝ) ^ 2 * (S.localCurvature (S.lastSeparated + d + 1) n V + S.scaleCoupling ^ (-(1 / 2) : ℝ)) ^ 2))) ∧
    ∀ q : ℕ, 1 ≤ q → ENNReal.ofReal (S.scaleCoupling ^ ((1 : ℝ) / 2)) *
        weightedCurvatureNorm μ (S.distanceWeight (S.lastSeparated + d) (n * Λ.stepParams.side))
          (q : ENNReal) (E.indicator X) ≤
        ENNReal.ofReal (C q * (1 + S.scaleCoupling ^ ((1 : ℝ) / 2) * S.localCurvature (S.lastSeparated + d + 1) n V))

open TorusFields WeightedResponses in
def HasCurvatureKernel {n : ℕ} [NeZero n] (q : BondBilinear n) (y : TorusSite n) (ρ K : ℝ) : Prop :=
  ∃ κ : TorusPlaquette n → TorusPlaquette n → ℝ, (∀ X X' : TorusBond n → ℝ, bilinearEval q X X' =
      ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite n)),
      ∑ p' ∈ plaquettesIn (Finset.univ : Finset (TorusSite n)), κ p p' * curl X p * curl X' p') ∧
    ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite n)),
      ∑ p' ∈ plaquettesIn (Finset.univ : Finset (TorusSite n)), |κ p p'| *
        Real.exp (ρ * ((TorusFields.supDist p.1 y : ℝ) + (TorusFields.supDist p'.1 y : ℝ))) ≤ K

def formsReadCurvatureStatement : Prop :=
  ForAllPoints fun Λ C _ _ S => ∀ u ≤ S.data.windowLevel, ∀ (n : ℕ) [NeZero n], n = S.levelSide u →
    ∀ (y : TorusFields.TorusSite n) (sz : ℝ) (q : BondBilinear n), 0 < sz → IsDecayingAbout Λ.stepParams sz y q →
    (AnnihilatesClosedForms q → HasCurvatureKernel q y (Λ.stepParams.weightRate / 8) (C 0 * sz)) ∧
    ∀ (B : TorusFields.TorusBond n → BlockAverages.imaginaryQuaternions) (v R : ℝ), 0 ≤ v → 0 ≤ R →
      (∀ b, ‖B b‖ ≤ 4 * v * (R + 1 + (TorusFields.supDist b.1 y : ℝ))) →
      |colourEval q (toColourForm B) (toColourForm B)| ≤ C 1 * sz * (R + 1) ^ 2 * v ^ 2

/-- Stage samples record the fine support and bad bonds which generated their positive state. -/
def PositiveCoarseImage (R : StepSettings.StepSetup) {n : ℕ} [NeZero n] (V : TorusFields.TorusField n)
    (q : StepSettings.CoarseState R n) : Prop :=
  0 < StepSettings.coarseStateWeight R (StepSettings.hotCoreSites R V) V q ∧
    ∃ bad Yt, q.1 = TorusLumps.coarseHull R.params.side R.range R.nextRange bad Yt (StepSettings.hotCoreSites R V)
/-- At the finer scale only based gauge invariance is needed. The case law fixes every
block centre, and the coarse axial gauge also fixes the centre at the origin. -/
structure ReadsBasedGaugeInvariantly {n : ℕ} [NeZero n] (A : Finset (TorusFields.TorusSite n)) (M : ℝ)
    (f : TorusFields.TorusField n → Finset (TorusFields.TorusSite n) → ℝ) : Prop where
  abs_le : ∀ W Yt, |f W Yt| ≤ M
  measurable : ∀ Yt, Measurable fun W => f W Yt
  based_invariant : ∀ g : TorusFields.TorusSite n → BlockAverages.UnitQuaternion,
    g 0 = 1 → ∀ W Yt, f (TorusFields.gaugeTransform g W) Yt = f W Yt
  depends : ∀ W W' Yt Yt', (∀ c : TorusFields.TorusBond n, c.1 ∈ A → c.1 + TorusFields.unitStep n c.2 ∈ A →
      W c.1 c.2 = W' c.1 c.2) → Yt ∩ A = Yt' ∩ A → f W Yt = f W' Yt'
def goodStateMeanForgetsStatement : Prop :=
  ForAllPoints fun Λ _ _ X₀ S => X₀ ≤ S.scaleCoupling → ∀ (d n : ℕ) [NeZero n], d < S.logIndex → n = S.levelSide (S.lastSeparated + d + 1) →
    ∀ (V : TorusFields.TorusField n) (Y : Finset (TorusFields.TorusSite n)) (ω : Y → (S.tower.stage (S.lastSeparated + d + 1)).labels.Ω),
    S.IsGoodConfig (S.lastSeparated + d + 1) n V Y →
    PositiveCoarseImage (S.tower.stage (S.lastSeparated + d)).toStepSetup V ⟨Y, ω⟩ →
    ∀ (f : TorusFields.TorusField (n * Λ.stepParams.side) → Finset (TorusFields.TorusSite (n * Λ.stepParams.side)) → ℝ) (M : ℝ),
    ReadsBasedGaugeInvariantly
      (ResponseInTheExpansion.supBall (S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side)) (8 * S.rangeSq)) M f →
    |WeightedResponses.caseMean (S.tower.stage (S.lastSeparated + d)).toStepSetup
          (StepSettings.hotCoreSites (S.tower.stage (S.lastSeparated + d)).toStepSetup V) V ⟨Y, ω⟩ (fun W Yt _ _ _ => f W Yt) -
        coldExpectation (S.tower.stage (S.lastSeparated + d)).toStepSetup (S.smoothedField (S.lastSeparated + d + 1) n V)
          (fun η => f ((coldSettingOver (S.tower.stage (S.lastSeparated + d)).toStepSetup
            (S.smoothedField (S.lastSeparated + d + 1) n V)).field η) ∅)| ≤
      M * Real.exp (-(S.scaleCoupling ^ ((1 : ℝ) / 200)))

open TorusFields WeightedResponses
def SupportFormMomentBound {Λ : MomentParameters} (S : MomentPoint Λ) (C : ℝ) (i : Fin Λ.k) : Prop :=
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (X X' : Ω → ColourForm (S.levelSide S.lastSeparated))
      (q : ENNReal), 1 ≤ q → Measurable X → Measurable X' →
      eLpNorm (fun e => colourEval (S.supportForm S.lastSeparated (S.levelSide S.lastSeparated) i) (X e) (X' e))
          q μ ≤
        ENNReal.ofReal (C * (S.range : ℝ) ^ 4) *
          weightedCurvatureNorm μ (S.distanceWeight S.lastSeparated (S.levelSide S.lastSeparated)) (2 * q) X *
          weightedCurvatureNorm μ (S.distanceWeight S.lastSeparated (S.levelSide S.lastSeparated)) (2 * q) X'
def supportFormCurvatureKernelStatement : Prop := ForAllPoints fun _ C _ _ S => ∀ i, SupportFormMomentBound S (C 0) i

open ResponseInTheExpansion BlockAverages
abbrev MomentPoint.HasCutoffBounds {Λ : MomentParameters} (S : MomentPoint Λ) (u n : ℕ)
    [NeZero n] (W : TorusField n) : Prop :=
    (∀ c : TorusBond n, c.1 ∈ supBall (S.originSite u n) (2 * S.rangeSq) →
      c.1 + TorusFields.unitStep n c.2 ∈ supBall (S.originSite u n) (2 * S.rangeSq) →
      ‖(axialCoords Λ.stepParams W (S.originSite u n) c : Quaternion ℝ)‖ ≤
        4 * ((TorusFields.supDist c.1 (S.originSite u n) : ℝ) + 1) * S.localCurvature u n W) ∧
    (∀ p : OrientedPlaquette n, curlNorm (S.cutoffColourForm u n W) p.1 ≤ 60 * S.localCurvature u n W) ∧
    (∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∀ (x : TorusSite n) (μ ν : Fin 4), μ < ν →
      curvature (expField v (S.cutoffLie u n W)) x μ ν ≤ 64 * S.localCurvature u n W) ∧
    ∃ g : TorusSite n → UnitQuaternion, g 0 = 1 ∧ ∀ c : TorusBond n, c.1 ∈ supBall (S.originSite u n) S.rangeSq →
      c.1 + TorusFields.unitStep n c.2 ∈ supBall (S.originSite u n) S.rangeSq →
      S.smoothedField u n W c.1 c.2 = gaugeTransform g W c
def goodConfigCutoffStatement : Prop := ForAllPoints fun Λ _ _ X₀ S => X₀ ≤ S.scaleCoupling → ∀ u, S.lastSeparated ≤ u →
    u ≤ S.lastSeparated + 2 * S.logIndex + 3 → ∀ (n : ℕ) [NeZero n], n = S.levelSide u →
    ∀ (W : TorusField n) (Y : Finset (TorusSite n)), S.IsGoodConfig u n W Y → S.HasCutoffBounds u n W
end

section
abbrev weightedResponseContraction (P : TorusLumps.StepParameters) (ρA K : ℝ) : Prop := ∀ (u n : ℕ) [NeZero n], 64 ≤
    n → ∀ (ω : TorusFields.TorusPlaquette (n * P.side) → ℝ) (ω' : TorusFields.TorusPlaquette n → ℝ), (∀ p, 0 < ω p) →
    (∀ p, 0 < ω' p) → IsSlowlyVaryingPair P.side (P.weightRate / 8) ω ω' → ∀ (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ColourForm n) (q : ENNReal), 1 ≤ q → Measurable X → weightedCurvatureNorm μ ω q
    (fun e => pushColours P.coupling ρA P.side u (X e)) ≤ ENNReal.ofReal K * weightedCurvatureNorm μ ω' q X

abbrev responseContractionAt (Λ : MomentParameters) : Prop := ∃ Cw : ℝ, 0 < Cw ∧
    Cw * (Λ.stepParams.side : ℝ) ^ (-(1 / 2) : ℝ) ≤ 2⁻¹ ^ 10 * (Λ.stepParams.side : ℝ) ^ (-(1 / 4) : ℝ) ∧
    weightedResponseContraction Λ.stepParams Λ.table.ρA (Cw * (Λ.stepParams.side : ℝ) ^ (-(1 / 2) : ℝ))

open TorusFields WeightedResponses

/-- A deterministic input needs only a one-point probability space. -/
theorem weightedResponseContraction.pointwise {P : TorusLumps.StepParameters} {ρA θ : ℝ}
    (h : weightedResponseContraction P ρA θ) (hθ : 0 ≤ θ) (u n : ℕ) [NeZero n] (hn : 64 ≤ n)
    {ω : TorusPlaquette (n * P.side) → ℝ} {ω' : TorusPlaquette n → ℝ} (hw : ∀ p, 0 < ω p) (hw' : ∀ p, 0 < ω' p)
    (hs : IsSlowlyVaryingPair P.side (P.weightRate / 8) ω ω') (X : ColourForm n) {K : ℝ} (hK : 0 ≤ K)
    (hX : ∀ p : OrientedPlaquette n, ω' p.1 * curlNorm X p.1 ≤ K) (p : OrientedPlaquette (n * P.side)) :
    ω p.1 * curlNorm (pushColours P.coupling ρA P.side u X) p.1 ≤ θ * K := by
  have hconst {m : ℕ} (Z : ColourForm m) (q : TorusPlaquette m) :
      eLpNorm (fun _ : Unit => curlNorm Z q) ⊤ (Measure.dirac ()) = ENNReal.ofReal (curlNorm Z q) := by
    rw [eLpNorm_exponent_top aestronglyMeasurable_const, eLpNormEssSup_const _ (by simp),
      Real.enorm_of_nonneg (show 0 ≤ curlNorm Z q from Real.sqrt_nonneg _)]
  have hb : weightedCurvatureNorm (Measure.dirac ()) ω' ⊤ (fun _ : Unit => X) ≤ ENNReal.ofReal K :=
    iSup_le fun q => by rw [hconst, ← ENNReal.ofReal_mul (hw' _).le]; exact ENNReal.ofReal_le_ofReal (hX q)
  have hr := h u n hn ω ω' hw hw' hs Unit (Measure.dirac ()) (fun _ => X) ⊤ le_top measurable_const
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hθ hK)).mp
  rw [ENNReal.ofReal_mul hθ]; refine le_trans ?_ (hr.trans (mul_le_mul_right hb _))
  refine le_trans (le_of_eq ?_) (le_iSup _ p); rw [hconst, ENNReal.ofReal_mul (hw _).le]

end

def forgetsRotatedFieldAt (T : RenormalizationStepParameters.ParameterAssignment) (y : ℝ) : Prop :=
  ∀ R : StepSettings.StepSetup, R.OnParameters T y → R.IsWellPosed → R.nextCoupling ≤ 1.01 * R.coupling →
    ∀ (n m : ℕ) [NeZero n] (V U : TorusFields.TorusField n)
      (q : StepSettings.CoarseState R n) (o : TorusFields.TorusSite n)
      (g : TorusFields.TorusSite n → BlockAverages.UnitQuaternion),
      TorusLumps.IsBlockTorusSide R.params n → TorusLumps.IsHullState R.params R.nextRange V q.1 →
      0 < StepSettings.coarseStateWeight R (StepSettings.hotCoreSites R V) V q →
      2 ^ 12 * R.range ≤ m → 8 * m ≤ n → Disjoint q.1 (ResponseInTheExpansion.supBall o m) →
      TorusFields.IsCold R.params.threshold U → TorusLumps.blockConstantGauge R.params.side g 0 = 1 →
      (∀ c : TorusFields.TorusBond n, c.1 ∈ ResponseInTheExpansion.supBall o m →
        c.1 + TorusFields.unitStep n c.2 ∈ ResponseInTheExpansion.supBall o m →
        U c.1 c.2 = ResponseInTheExpansion.gaugeTransform g V c) →
      ∀ (A : Finset (TorusFields.TorusSite (n * R.params.side))) (M : ℝ)
        (f : TorusFields.TorusField (n * R.params.side) → Finset (TorusFields.TorusSite (n * R.params.side)) → ℝ),
        (∀ z ∈ A, TorusFields.supDist z (StepSettings.fineSite R.params.side o 0 0) + 1 + R.params.side ≤
          R.params.side * (m / 8)) → ReadsBasedGaugeInvariantly A M f →
        |WeightedResponses.caseMean R (StepSettings.hotCoreSites R V) V q (fun W Yt _ _ _ => f W Yt) -
            coldExpectation R U (fun η => f ((coldSettingOver R U).field η) ∅)| ≤
          2 * M * Real.exp (-(T.rt * ((m - R.frameReach - 1 : ℕ) : ℝ) / 2 ^ 3)) +
            2 * M * (ResponseInTheExpansion.blocksNearFreeCores R.params.side R.range (ResponseInTheExpansion.supBall o m)).card *
              Real.exp (-(7 * T.gasRate * R.coupling))
def forgetsRotatedFieldStatement : Prop :=
  AtSmallStepRate fun T => ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → forgetsRotatedFieldAt T y

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open TorusFields TorusLumps ExponentialSums
section
variable {n : ℕ} [NeZero n]

-- Ordered Plaquettes
private abbrev orderedPlaquettes (n : ℕ) [NeZero n] : Finset (TorusPlaquette n) :=
  plaquettesIn (Finset.univ : Finset (TorusSite n))
-- Axial Gauge
private def distWeight (c : ℝ) (y : TorusSite n) : TorusSite n → ℝ := fun x => Real.exp (c * (TorusFields.supDist x y : ℝ))
private def pathFormMass (c : ℝ) (y : TorusSite n) (b : TorusBond n) : ℝ :=
  (36 * Real.exp c) * ((TorusFields.supDist b.1 y : ℝ) + 1) ^ 2 * distWeight c y b.1

private theorem weightedPathForm (c : ℝ) (hc : 0 ≤ c) (y : TorusSite n) : ∃ a : TorusBond n → TorusPlaquette n → ℝ,
      (∀ (X : TorusBond n → ℝ) (p : TorusPlaquette n),
        WeightedResponses.curl (fun b => ∑ q ∈ orderedPlaquettes n, a b q * WeightedResponses.curl X q) p =
          WeightedResponses.curl X p) ∧
      ∀ b, ∑ p ∈ orderedPlaquettes n, |a b p| * distWeight c y p.1 ≤ pathFormMass c y b := by
  classical
  obtain ⟨co, hmass, hsupp, hcurl⟩ := PathForms.pathFormCoefficients n y
  let a (b : TorusBond n) (p : TorusPlaquette n) : ℝ :=
    if hp : p.2.1 < p.2.2 then co b ⟨p, hp⟩ else 0
  have sum_oriented (f : TorusPlaquette n → ℝ) :
      ∑ p ∈ orderedPlaquettes n, f p = ∑ p : WeightedResponses.OrientedPlaquette n, f p.1 :=
    Finset.sum_subtype _ (by rintro ⟨x, i, j⟩; simp [orderedPlaquettes, plaquettesIn]) f
  have ha (b : TorusBond n) (p : WeightedResponses.OrientedPlaquette n) : a b p.1 = co b p := dif_pos p.2
  refine ⟨a, fun X p => ?_, fun b => ?_⟩
  · simpa only [sum_oriented, ha] using hcurl X p
  · simp only [sum_oriented, ha]
    have h := PathForms.weightedPathRow y b (co b) 0 hc (hmass b) (hsupp b); simp only [zero_add] at h
    refine h.trans_eq ?_
    simp only [pathFormMass, distWeight, mul_add, mul_one, Real.exp_add]; ring

private theorem sum_comm_four {α β : Type} (s : Finset α) (t : Finset β) (F : α → α → β → β → ℝ) :
    ∑ p ∈ s, ∑ p' ∈ s, ∑ b ∈ t, ∑ b' ∈ t, F p p' b b' = ∑ b ∈ t, ∑ b' ∈ t, ∑ p ∈ s, ∑ p' ∈ s, F p p' b b' := by
  calc _ = ∑ p ∈ s ×ˢ s, ∑ b ∈ t ×ˢ t, F p.1 p.2 b.1 b.2 := by simp only [Finset.sum_product]
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_product]
private theorem exists_curl_kernel {c : ℝ} (hc : 0 ≤ c) (y : TorusSite n) {q : BondBilinear n}
    (h : AnnihilatesClosedForms q) : ∃ κ : TorusPlaquette n → TorusPlaquette n → ℝ,
      (∀ X X' : TorusBond n → ℝ, bilinearEval q X X' = ∑ p ∈ orderedPlaquettes n, ∑ p' ∈ orderedPlaquettes n,
        κ p p' * WeightedResponses.curl X p * WeightedResponses.curl X' p') ∧
      ∑ p ∈ orderedPlaquettes n, ∑ p' ∈ orderedPlaquettes n, |κ p p'| * (distWeight c y p.1 * distWeight c y p'.1) ≤
        ∑ b : TorusBond n, ∑ b' : TorusBond n, pathFormMass c y b * |q b b'| * pathFormMass c y b' := by
  obtain ⟨a, hcurl, ha2⟩ := weightedPathForm c hc y
  let F (X : TorusBond n → ℝ) (b : TorusBond n) := ∑ p ∈ orderedPlaquettes n, a b p * WeightedResponses.curl X p
  refine ⟨fun p p' => ∑ b : TorusBond n, ∑ b' : TorusBond n, a b p * q b b' * a b' p', fun X X' => ?_, ?_⟩
  · have hl := (ClosedFormAnnihilation.bilinearEval_eq_of_curl_of_closed
      h (A := X) (A' := F X) (fun p => (hcurl X p).symm) X').1
    have hr := (ClosedFormAnnihilation.bilinearEval_eq_of_curl_of_closed
      h (A := X') (A' := F X') (fun p => (hcurl X' p).symm) (F X)).2
    rw [hl, hr]; simp only [bilinearEval, F, Finset.sum_mul]; rw [sum_comm_four]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p' _ => by ring
  · have hω (x) : 0 ≤ distWeight c y x := (Real.exp_pos _).le
    let w (b : TorusBond n) (p : TorusPlaquette n) := |a b p| * distWeight c y p.1
    have hw (b) : 0 ≤ ∑ p ∈ orderedPlaquettes n, w b p := Finset.sum_nonneg fun p _ => mul_nonneg (abs_nonneg _) (hω _)
    calc
      _ ≤ ∑ p ∈ orderedPlaquettes n, ∑ p' ∈ orderedPlaquettes n, ∑ b, ∑ b',
          w b p * |q b b'| * w b' p' := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ => ?_
        rw [← abs_of_nonneg (mul_nonneg (hω p.1) (hω p'.1)), ← abs_mul]; simp only [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b' _ => le_of_eq ?_)
        simp only [abs_mul, abs_of_nonneg (hω p.1), abs_of_nonneg (hω p'.1), w]; ring
      _ ≤ _ := by
        rw [sum_comm_four]; refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ => ?_
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (ha2 b) (abs_nonneg _)) (ha2 b') (hw b')
          (mul_nonneg ((hw b).trans (ha2 b)) (abs_nonneg _))
-- Double Sums
private def doubleSumConst (r : ℝ) : ℝ := (1 + 16 / r) ^ 4 * (4 * expLatticeSum (r / 4)) ^ 2
private theorem sq_add_one_le_exp {r : ℝ} (hr : 0 < r) {d : ℝ} (hd : 0 ≤ d) :
    (d + 1) ^ 2 ≤ (1 + 16 / r) ^ 2 * Real.exp (r / 8 * d) := by
  rw [add_comm d]
  have h := ExponentialPowerBounds.one_add_le_mul_exp_div hr (by norm_num : (0 : ℝ) < 16) hd
  refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul]; congr 2
  push_cast; ring
private theorem supDist_le_tripleDiam (y : TorusSite n) (b b' : TorusBond n) :
    TorusFields.supDist b.1 y ≤ tripleDiam y b b' ∧ TorusFields.supDist b'.1 y ≤ tripleDiam y b b' := by
  have h (i : Fin 2) : TorusFields.supDist y ((![b,b'] : Fin 2 → TorusBond n) i).1 ≤ tripleDiam y b b' :=
    le_max_of_le_left (Finset.le_sup (f := fun l : Fin 2 =>
      TorusFields.supDist y ((![b,b'] : Fin 2 → TorusBond n) l).1) (Finset.mem_univ i))
  exact ⟨(supDist_comm _ _).trans_le (h 0), (supDist_comm _ _).trans_le (h 1)⟩
private theorem abs_le_of_isDecayingAbout (ℓ : StepParameters) (hr : 0 < ℓ.weightRate) (y : TorusSite n) {sz : ℝ}
    (hsz : 0 ≤ sz) {q : BondBilinear n} (hq : IsDecayingAbout ℓ sz y q) (b b' : TorusBond n) :
    |q b b'| ≤ sz * (Real.exp (-(ℓ.weightRate / 2) * (TorusFields.supDist b.1 y : ℝ)) *
      Real.exp (-(ℓ.weightRate / 2) * (TorusFields.supDist b'.1 y : ℝ))) := (hq b b').trans (by
  set D : ℕ := tripleDiam y b b' with hD
  obtain ⟨h1, h2⟩ := supDist_le_tripleDiam y b b'
  have hw : Real.exp (ℓ.weightRate * (D : ℝ)) ≤ ℓ.weight D :=
    le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)
  have h3 : sz / ℓ.weight D ≤ sz * Real.exp (-(ℓ.weightRate * (D : ℝ))) := by
    rw [Real.exp_neg, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) hw) hsz
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ hsz)
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have h4 : (TorusFields.supDist b.1 y : ℝ) ≤ D := by exact_mod_cast h1
  have h5 : (TorusFields.supDist b'.1 y : ℝ) ≤ D := by exact_mod_cast h2
  linarith only [mul_le_mul_of_nonneg_left h4 hr.le, mul_le_mul_of_nonneg_left h5 hr.le])
private theorem doubleSum_le (ℓ : StepParameters) (hr : 0 < ℓ.weightRate) (y : TorusSite n) {sz : ℝ} (hsz : 0 ≤ sz)
    {q : BondBilinear n} (hq : IsDecayingAbout ℓ sz y q) (w : TorusBond n → ℝ) {E : ℝ} (hE : 0 ≤ E) (hw0 : ∀ b, 0 ≤ w b)
    (hw : ∀ b, w b ≤ E * ((TorusFields.supDist b.1 y : ℝ) + 1) ^ 2 * Real.exp (ℓ.weightRate / 8 * (TorusFields.supDist b.1 y : ℝ))) :
    ∑ b : TorusBond n, ∑ b' : TorusBond n, w b * |q b b'| * w b' ≤ E ^ 2 * doubleSumConst ℓ.weightRate * sz := by
  set r : ℝ := ℓ.weightRate with hrd
  set A : ℝ := (1 + 16 / r) ^ 2 with hA
  have hW (b : TorusBond n) : w b ≤ E * A * Real.exp (r / 4 * (TorusFields.supDist b.1 y : ℝ)) := by
    have hd : (0 : ℝ) ≤ TorusFields.supDist b.1 y := Nat.cast_nonneg _
    refine (hw b).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sq_add_one_le_exp hr hd) hE) (Real.exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc E, mul_assoc (E * A), ← Real.exp_add]; exact congrArg (fun z => E * A * Real.exp z) (by ring)
  set g : TorusBond n → ℝ := fun b => Real.exp (-(r / 4) * (TorusFields.supDist b.1 y : ℝ)) with hg
  have hterm (b b' : TorusBond n) : w b * |q b b'| * w b' ≤ (E * A) ^ 2 * sz * (g b * g b') := by
    have h1 := abs_le_of_isDecayingAbout ℓ hr y hsz hq b b'
    have pair (d : TorusBond n) : g d = Real.exp (r / 4 * (TorusFields.supDist d.1 y : ℝ)) *
        Real.exp (-(r / 2) * (TorusFields.supDist d.1 y : ℝ)) := by
      rw [hg, ← Real.exp_add]; apply congrArg Real.exp; ring
    refine (mul_le_mul (mul_le_mul (hW b) h1 (abs_nonneg _) (by positivity))
      (hW b') (hw0 _) (by positivity)).trans_eq ?_
    rw [pair b, pair b']; ring
  have hsum : ∑ b : TorusBond n, g b ≤ 4 * expLatticeSum (r / 4) := sum_bonds_exp_le (by positivity) y Finset.univ
  have hg0 : 0 ≤ ∑ b : TorusBond n, g b := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ => hterm b b').trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg0 hsum 2)
    (show 0 ≤ (E * A) ^ 2 * sz by positivity)).trans_eq ?_)
  · rw [sq (∑ b, g b), Finset.sum_mul_sum]; simp only [Finset.mul_sum]
  simp only [doubleSumConst, hA]; ring
-- The approximation error already has an inverse square-root coupling factor.
-- A linear growth bound on the field costs just two powers of the radius.
private theorem abs_colourEval_of_growth (ℓ : StepParameters) (hr : 0 < ℓ.weightRate)
    (y : TorusSite n) {sz : ℝ} (hsz : 0 ≤ sz) {q : BondBilinear n} (hq : IsDecayingAbout ℓ sz y q)
    (B : TorusBond n → BlockAverages.imaginaryQuaternions) (v R : ℝ) (hv : 0 ≤ v) (hR : 0 ≤ R)
    (hB : ∀ b, ‖B b‖ ≤ 4 * v * (R + 1 + (TorusFields.supDist b.1 y : ℝ))) :
    |colourEval q (toColourForm B) (toColourForm B)| ≤
      3 * 16 * doubleSumConst ℓ.weightRate * sz * (R + 1) ^ 2 * v ^ 2 := by
  let E := 4 * v * (R + 1)
  have hE : 0 ≤ E := by unfold E; positivity
  have hF (e : Fin 3) : |bilinearEval q (toColourForm B e) (toColourForm B e)| ≤
      E ^ 2 * doubleSumConst ℓ.weightRate * sz := by
    refine le_trans ?_ (doubleSum_le ℓ hr y hsz hq (fun b => |toColourForm B e b|) hE (fun _ => abs_nonneg _) ?_)
    · simp only [bilinearEval]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b' _ => by rw [abs_mul, abs_mul])
    · intro b; have hd : (0 : ℝ) ≤ TorusFields.supDist b.1 y := Nat.cast_nonneg _
      refine (BlockAverages.abs_imaginaryComponent_le e (B b)).trans ((hB b).trans ?_)
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
      unfold E; rw [mul_assoc (4 * v) (R + 1)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith [mul_nonneg hR hd, mul_nonneg hR (sq_nonneg (TorusFields.supDist b.1 y : ℝ))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ => hF e).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; unfold E
  push_cast; ring
end
-- Moment Point Bounds
theorem formsReadCurvature_proof : formsReadCurvatureStatement := by
  unfold formsReadCurvatureStatement ForAllPoints
  refine forAllParameters_iff.mpr ?_; filter_upwards [eventually_momentConditions] with Λ cond
  have hr : 0 < Λ.stepParams.weightRate := div_pos cond.table.rt_pos (by positivity)
  let E := 36 * Real.exp (Λ.stepParams.weightRate / 8)
  let C := doubleSumConst Λ.stepParams.weightRate
  refine ⟨fun i => if i = 0 then E ^ 2 * C else 3 * 16 * C, 1, Λ.floor, one_pos, le_rfl,
    fun S u hu n _ hn y sz q hsz hq => ⟨fun hK => ?_, ?_⟩⟩
  · obtain ⟨κ, k1, k2⟩ := exists_curl_kernel (show 0 ≤ Λ.stepParams.weightRate / 8 by positivity) y hK
    refine ⟨κ, k1, ?_⟩
    have h := doubleSum_le Λ.stepParams hr y hsz.le hq (pathFormMass (Λ.stepParams.weightRate / 8) y)
      (E := E) (by unfold E; positivity)
      (fun b => by unfold pathFormMass distWeight; positivity) (fun b => le_rfl)
    simp only [mul_add, Real.exp_add]; exact k2.trans h
  · exact abs_colourEval_of_growth Λ.stepParams hr y hsz.le hq
end
end YangMills.Construction.MomentLaw
open MeasureTheory Filter
namespace YangMills.Construction.ConditionalMomentBounds

theorem le_scaled_square_add_inv (a : ℝ) {ε : ℝ} (hε : 0 < ε) : a ≤ ε / 2 * a ^ 2 + 1 / (2 * ε) := by
  have h := two_mul_le_add_mul_sq (a := a) (b := 1) hε; rw [one_pow, mul_one, mul_one] at h
  rw [show 1 / (2 * ε) = ε⁻¹ / 2 by ring]; linarith

theorem abs_sub_ite_le {p : Prop} [Decidable p] {a b C z M : ℝ} (hz : 0 ≤ z) (ha : |a| ≤ M)
    (hon : p → |a - b| ≤ C * z) :
    |a - (if p then b else 0)| ≤ |C| * (if p then z else 0) + M * (if p then 0 else 1) := by
  by_cases hp : p
  · simpa [hp] using (hon hp).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hz)
  · simpa [hp] using ha

theorem abs_sub_le_step_sum (D d : ℕ → ℝ) (N : ℕ) (h : ∀ i < N, |D i - D (i + 1)| ≤ d i) :
    |D 0 - D N| ≤ ∑ i ∈ Finset.range N, d i := by
  rw [← Finset.sum_range_sub' D N]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => h i (Finset.mem_range.1 hi))

end YangMills.Construction.ConditionalMomentBounds
end
noncomputable section
open MeasureTheory
namespace YangMills.Construction.MomentLaw
open scoped Classical
variable {Λ : MomentParameters}
namespace MomentPoint
variable (S : MomentPoint Λ)
def goodCaseForms (u d n : ℕ) [NeZero n] (B : Finset (Fin Λ.k)) :
    WeightedResponses.CaseFunction (S.tower.stage u).toStepSetup n :=
  fun W Yt _ _ _ => if S.IsGoodConfig u (n * Λ.stepParams.side) W Yt then
    S.formProductMean d (n * Λ.stepParams.side) B (S.cutoffColourForm u (n * Λ.stepParams.side) W) else 0
end MomentPoint
def notGoodIndicator (u : ℕ) (S : MomentPoint Λ) (w : S.Draw u) : ℝ :=
  if S.IsGoodConfig u (S.levelSide u) (S.atStage u w).1 (S.atStage u w).2.1 then 0 else 1
def goodCurvaturePower (u power : ℕ) (S : MomentPoint Λ) (w : S.Draw u) : ℝ :=
  if S.IsGoodConfig u (S.levelSide u) (S.atStage u w).1 (S.atStage u w).2.1 then
    (1 + S.scaleCoupling ^ ((1 : ℝ) / 2) * S.localCurvature u (S.levelSide u) (S.atStage u w).1) ^ power else 0
def badResponseProduct (B : Finset (Fin Λ.k)) : SampleObservable Λ := fun S w =>
  if S.IsGoodConfig S.lastSeparated (S.levelSide S.lastSeparated)
      (S.atStage S.lastSeparated w).1
      (S.atStage S.lastSeparated w).2.1 then 0
  else ∏ i ∈ B, |S.supportTotal S.lastSeparated (S.levelSide S.lastSeparated) i
    (S.atStage S.lastSeparated w)|
def scoreSquare (B : Finset (Fin Λ.k)) : SampleObservable Λ := fun S w =>
  (∏ i ∈ B, S.meanScore S.lastSeparated (S.levelSide S.lastSeparated) i (S.atStage S.lastSeparated w)) ^ 2
end YangMills.Construction.MomentLaw
end
namespace YangMills.Construction.MomentLaw
open MeasureTheory ProbabilityTheory Filter
open TorusFields TorusLumps StepSettings RenormalizationStepParameters StepGas ClusterExpansionOfAStep WeightedResponses ResponseInTheExpansion BlockAverages
  LumpContours ColdStepAtMirrorFrames HullTrees ChainNoise MomentMethod LevelTestFunctions
section Chain
variable {ℓ : TorusLumps.StepParameters}
private theorem labelSize_nonneg (T : StageTower ℓ) {s₁ : ℝ} (h₁ : 0 ≤ s₁) :
    ∀ (t : ℕ) (w : (T.stage t).labels.Ω), 0 ≤ HullTrees.labelSize T s₁ t w
  | 0, _ => le_rfl
  | t + 1, w => _root_.YangMills.Construction.ResponseInTheExpansion.CoarseScore.coarseLabelScore_nonneg h₁ (labelSize_nonneg T h₁ t) w
theorem siteSize_nonneg (T : StageTower ℓ) {s₁ : ℝ} (h₁ : 0 ≤ s₁) (u n : ℕ) [NeZero n]
    (w : MarkedSample ℓ u n) (y : TorusSite n) : 0 ≤ HullTrees.siteSize T s₁ u n w y := by
  unfold HullTrees.siteSize siteScore; split_ifs
  · exact labelSize_nonneg T h₁ u _
  · exact le_rfl
end Chain

open FiniteProductMoments
theorem integrable_prod_means_and_integral_le {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (s : ι → Ω → ℝ) (hs : ∀ z w, 0 ≤ s z w) (hm : ∀ z, AEStronglyMeasurable (s z) μ) {p : ℕ} (hp : 1 ≤ p) {A : ℝ}
    (hA : 0 ≤ A) (hint : ∀ z, Integrable (fun w => s z w ^ p) μ) (hle : ∀ z, ∫ w, s z w ^ p ∂μ ≤ A)
    (B : Fin p → Finset ι) : Integrable (fun w => ∏ i, (1 + ((B i).card : ℝ)⁻¹ * ∑ y ∈ B i, s y w)) μ ∧
      ∫ w, ∏ i, (1 + ((B i).card : ℝ)⁻¹ * ∑ y ∈ B i, s y w) ∂μ ≤ 1 + 2 ^ p * (1 + A) := by
  have hp0 : p ≠ 0 := by omega
  let R := A ^ (p : ℝ)⁻¹
  have hR : 0 ≤ R := Real.rpow_nonneg hA _
  have hRp : R ^ p = A := Real.rpow_inv_natCast_pow hA hp0
  have hsite (z) : HasLpBound μ p (s z) R := by
    apply HasLpBound.of_moment hp0 (hm z) hR
    · simpa only [abs_of_nonneg (hs z _)] using hint z
    · simpa only [abs_of_nonneg (hs z _), hRp] using hle z
  let f (i : Fin p) (w : Ω) := 1 + ((B i).card : ℝ)⁻¹ * ∑ y ∈ B i, s y w
  have hf (i) : HasLpBound μ p (f i) (1 + R) := by
    have h := (HasLpBound.sum hp (B i) (F := s) (B := fun _ => R) (fun z _ => hsite z)).const_mul ((B i).card : ℝ)⁻¹
    refine HasLpBound.add hp (by simpa using HasLpBound.const (μ := μ) hp0 1) (h.congr_le (fun _ => rfl) ?_)
    rw [abs_of_nonneg (by positivity), Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_of_le_one_left hR inv_mul_le_one
  obtain ⟨hint, hprod⟩ := GaussianStepCumulant.moment_prod (J := Finset.univ) (f := f)
    (B := fun _ => 1 + R) (fun i _ => hf i) (by simp)
  refine ⟨hint, (le_abs_self _).trans (hprod.trans ?_)⟩
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hRp]
  exact (Estimates.one_add_pow_le_two_pow_mul hR p).trans (le_add_of_nonneg_left zero_le_one)
end YangMills.Construction.MomentLaw
