import YangMills.Moments.Correlations.CoordinatesOfTheGaussianChainProof
import YangMills.Moments.Correlations.FormPolynomialGrowth
namespace YangMills.Construction.MomentLaw
section
open MeasureTheory ProbabilityTheory WeightedResponses TorusFields
def FormMeansIntegralAtPoint {Λ : MomentParameters} (S : MomentPoint Λ) : Prop :=
  ∀ D : ℕ, S.lastSeparated + D = S.data.windowLevel →
    ∀ μ : Measure (LevelChain Λ.stepParams.side (S.lastSeparated + D) (S.data.period Λ.stepParams.side)),
    IsCanonicalGaussian (levelEnergy Λ.stepParams.coupling (S.lastSeparated + D) _) μ →
    CompletedForms.AdjacentLevelFactorization Λ.stepParams.coupling Λ.table.ρA μ →
    ∀ (B : Finset (Fin Λ.k)) (e d : ℕ) (h : e + d = D),
    let m := S.data.period Λ.stepParams.side
    let c := S.scaleCoupling ^ (-(1 / 2) : ℝ)
    let g := fun X => S.formProductMean e (fineSide Λ.stepParams.side d m) B
      (c • chainBottom d m (CompletedForms.truncateTop (L := Λ.stepParams.side) d (S.lastSeparated + D) m (by omega) X))
    Integrable g μ ∧ (∫ X, g X ∂μ) =
      ∫ X, S.formProduct S.lastSeparated _ B (c • chainTop S.lastSeparated _ (chainDescend S.lastSeparated D m X)) ∂μ
def formMeansStatement : Prop :=
  ForAllPoints fun Λ C _ _ S =>
    (∀ (d n : ℕ) [NeZero n], S.lastSeparated + d ≤ S.data.windowLevel → n = S.levelSide (S.lastSeparated + d) →
      weightedCurvatureNorm (fluctuationSampleLaw Λ.stepParams.coupling Λ.stepParams.side S.lastSeparated d n)
        (fun _ => 1) (8 * (Λ.k : ENNReal))
        (descendWithNoise Λ.stepParams.coupling Λ.table.ρA S.lastSeparated 1 d n 0) ≤ ENNReal.ofReal (C 0)) ∧
    (∀ (n : ℕ) [NeZero n] (B : Finset (Fin Λ.k)) (A : ColourForm n),
      S.formProductMean 0 n B A = S.formProduct S.lastSeparated n B A) ∧
    (∀ (d n : ℕ) [NeZero n] (B : Finset (Fin Λ.k)) (A : ColourForm n),
      S.formProductMean (d + 1) n B A = ∫ η, S.formProductMean d (n * Λ.stepParams.side) B
        (fun e b => pushColours Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side (S.lastSeparated + d) A e b +
          S.scaleCoupling ^ (-(1 / 2) : ℝ) * extendFluctuation η e b)
        ∂(fluctuationGaussian Λ.stepParams.coupling Λ.stepParams.side 1 (S.lastSeparated + d) n)) ∧
    FormMeansIntegralAtPoint S
end
section
variable {n : ℕ} [NeZero n]
open ColdStepAtMirrorFrames TorusFields in
/-- The exponent of the cold step in chord coordinates. -/
noncomputable def chartPotential (R : StepSettings.StepSetup) (u : ℕ) (V : TorusField n) :
    BondField (ChartBondIndex R.params.side u n) → ℝ :=
  stepExponent false R.params.coupling R.anchorRadius R.coupling R.frameReach (localFamilyOfDensity R.density) 1
    (readAtLevel (torusFrame R.params.side u n) (torusFrame R.params.side u n).top V)
end

open MeasureTheory ProbabilityTheory
namespace MomentPoint
open TorusFields TorusLumps WeightedResponses ResponseInTheExpansion BlockAverages
variable {Λ : MomentParameters} (S : MomentPoint Λ)
open Classical in
noncomputable def cutoffMean (d n : ℕ) [NeZero n] (B : Finset (Fin Λ.k)) (W : TorusField n) (Y : Finset (TorusSite n)) : ℝ :=
  if S.IsGoodConfig (S.lastSeparated + d) n W Y then
    S.formProductMean d n B (S.cutoffColourForm (S.lastSeparated + d) n W) else 0
end MomentPoint
def fluctuationMeanOfGoodStateStatement : Prop :=
  ForAllPoints fun Λ C _ X₀ S => X₀ ≤ S.scaleCoupling → ∀ (d n : ℕ) [NeZero n], d < S.logIndex → n = S.levelSide (S.lastSeparated + d + 1) →
    ∀ (V : TorusFields.TorusField n) (Y : Finset (TorusFields.TorusSite n)), S.IsGoodConfig (S.lastSeparated + d + 1) n V Y →
    n * Λ.stepParams.side = S.levelSide (S.lastSeparated + d) ∧ ∀ B : Finset (Fin Λ.k),
    |coldExpectation (S.tower.stage (S.lastSeparated + d)).toStepSetup (S.smoothedField (S.lastSeparated + d + 1) n V)
        (fun η => S.formProductMean d (n * Λ.stepParams.side) B (fun e b =>
          pushColours Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side (S.lastSeparated + d)
            (S.cutoffColourForm (S.lastSeparated + d + 1) n V) e b +
          freeCoordForm (coldSettingOver (S.tower.stage (S.lastSeparated + d)).toStepSetup
            (S.smoothedField (S.lastSeparated + d + 1) n V)) η e b)) -
        S.formProductMean (d + 1) n B (S.cutoffColourForm (S.lastSeparated + d + 1) n V)| ≤
      C 0 * (S.range : ℝ) ^ (4 * B.card + 1) * S.scaleCoupling ^ (-(1 / 2) : ℝ) *
        (1 + S.scaleCoupling ^ ((1 : ℝ) / 2) * S.localCurvature (S.lastSeparated + d + 1) n V) ^ (2 * B.card)

open TorusFields
section
open WeightedResponses ResponseInTheExpansion StepSettings
abbrev MomentPoint.FormProductMeanStepAt {Λ : MomentParameters} (S : MomentPoint Λ) (C : ℝ) : Prop :=
    ∀ (d n : ℕ) [NeZero n], d < S.logIndex → n = S.levelSide (S.lastSeparated + d + 1) →
    ∀ (V : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → (S.tower.stage (S.lastSeparated + d + 1)).labels.Ω),
      S.IsGoodConfig (S.lastSeparated + d + 1) n V Y →
    PositiveCoarseImage (S.tower.stage (S.lastSeparated + d)).toStepSetup V ⟨Y, ω⟩ → ∀ B : Finset (Fin Λ.k),
    |caseMean (S.tower.stage (S.lastSeparated + d)).toStepSetup
          (hotCoreSites (S.tower.stage (S.lastSeparated + d)).toStepSetup V) V ⟨Y, ω⟩ (fun W Yt _ _ _ =>
          open Classical in if S.IsGoodConfig (S.lastSeparated + d) (n * Λ.stepParams.side) W Yt then
            S.formProductMean d (n * Λ.stepParams.side) B
              (S.cutoffColourForm (S.lastSeparated + d) (n * Λ.stepParams.side) W) else 0) -
        S.formProductMean (d + 1) n B (S.cutoffColourForm (S.lastSeparated + d + 1) n V)| ≤
      C * (S.range : ℝ) ^ (4 * B.card + 4) * S.scaleCoupling ^ (-(1 / 2) : ℝ) *
        (1 + S.scaleCoupling ^ ((1 : ℝ) / 2) * S.localCurvature (S.lastSeparated + d + 1) n V) ^ (2 * B.card + 1)
def formProductMeanStepStatement : Prop :=
  ForAllPoints fun _ C _ X₀ S => X₀ ≤ S.scaleCoupling → S.FormProductMeanStepAt (C 0)
end
open TorusLumps TorusBalls WeightedResponses RenormalizationStepParameters
section Sites
variable {n : ℕ}
private theorem eq_of_supDist_eq_zero [NeZero n] {x y : TorusSite n} (h : TorusFields.supDist x y = 0) : x = y := funext fun i => by
  have h1 := (supDist_le_iff x y 0).1 h.le i
  exact sub_eq_zero.1 ((ZMod.valMinAbs_eq_zero _).1 (Int.natAbs_eq_zero.1 (Nat.le_zero.1 h1) : (x i - y i).valMinAbs = 0))
theorem _root_.YangMills.SharedProofs.supDist_parentBlock_le [NeZero n] {L : ℕ} [NeZero L] (hL : 2 ≤ L) (p q : TorusSite (n * L)) :
    TorusFields.supDist (parentBlock L p) (parentBlock L q) ≤ TorusFields.supDist p q := by
  rcases Nat.eq_zero_or_pos (TorusFields.supDist p q) with h | h
  · rw [eq_of_supDist_eq_zero h, supDist_self]; exact Nat.zero_le _
  · have h1 := supDist_parentBlock_le_div_add_one L p q
    have h2 : TorusFields.supDist p q / L ≤ TorusFields.supDist p q / 2 := Nat.div_le_div_left hL (by norm_num)
    omega
end Sites
-- Slow
variable {Λ : MomentParameters} (S : MomentPoint Λ) {n : ℕ} [NeZero n]
theorem isSlowlyVaryingPair_distanceWeight (hodd : Odd Λ.stepParams.side) (hL : 2 ≤ Λ.stepParams.side)
    (hr : 0 ≤ Λ.stepParams.weightRate / 8) (u : ℕ) : IsSlowlyVaryingPair Λ.stepParams.side (Λ.stepParams.weightRate / 8)
      (S.distanceWeight u (n * Λ.stepParams.side)) (S.distanceWeight (u + 1) n) := fun p p' => by
  let o := S.originSite u (n * Λ.stepParams.side)
  let o' := S.originSite (u + 1) n
  let q := parentBlock Λ.stepParams.side p.1
  have ht : (TorusFields.supDist p'.1 o' : ℝ) ≤ (TorusFields.supDist q p'.1 : ℝ) + (TorusFields.supDist p.1 o : ℝ) := by
    have h := SharedProofs.supDist_parentBlock_le hL p.1 (S.originSite u (n * Λ.stepParams.side))
    rw [S.parentBlock_originSite hodd] at h
    exact_mod_cast (TorusFields.supDist_triangle_left p'.1 q o').trans (Nat.add_le_add_left h _)
  have hdist : max 0 ((TorusFields.supDist p'.1 o' : ℝ) - S.radius) ≤
      1 + (TorusFields.supDist q p'.1 : ℝ) + max 0 ((TorusFields.supDist p.1 o : ℝ) - S.radius) := by
    refine max_le (by positivity) ?_; linarith [le_max_right 0 ((TorusFields.supDist p.1 o : ℝ) - S.radius)]
  dsimp only [q, o, o'] at hdist; unfold MomentPoint.distanceWeight
  rw [← Real.exp_add, Real.exp_le_exp]; linarith only [mul_le_mul_of_nonneg_left hdist hr]
end YangMills.Construction.MomentLaw
namespace YangMills.Construction.MomentLaw
open MeasureTheory ProbabilityTheory
def FormMeansAtWeight.WeightedMeanBounds {Λ : MomentParameters} (S : MomentPoint Λ) {d n : ℕ}
    [NeZero n] (B : Finset (Fin Λ.k)) (C : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (A A' : Ω → ColourForm n) (W : (Ω → ColourForm n) → ENNReal) : Prop :=
  let y := 1 + ENNReal.ofReal (S.scaleCoupling ^ ((1 : ℝ) / 2)) * (W A + W A')
  ∫⁻ w, ENNReal.ofReal |S.formProductMean d n B (A w)| ∂μ ≤
    ENNReal.ofReal (C * (S.range : ℝ) ^ (4 * B.card)) * y ^ (2 * B.card) ∧
  ∫⁻ w, ENNReal.ofReal |S.formProductMean d n B (A w) - S.formProductMean d n B 0| ∂μ ≤
    ENNReal.ofReal (C * (S.range : ℝ) ^ (4 * B.card) * (Λ.stepParams.side : ℝ) ^ (-(d : ℝ) / 4)) * y ^ (2 * B.card) ∧
  ∫⁻ w, ENNReal.ofReal |S.formProductMean d n B (A w) - S.formProductMean d n B (A' w)| ∂μ ≤
    ENNReal.ofReal (C * (S.range : ℝ) ^ (4 * B.card) * S.scaleCoupling ^ ((1 : ℝ) / 2)) *
      W (fun w => A w - A' w) * y ^ (2 * B.card - 1)
abbrev MomentPoint.FormMeanBoundsAt {Λ : MomentParameters} (S : MomentPoint Λ) (C : ℝ) : Prop :=
  ∀ (d n : ℕ) [NeZero n], d ≤ S.logIndex + 1 → n = S.levelSide (S.lastSeparated + d) →
    ∀ (B : Finset (Fin Λ.k)) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A A' : Ω → ColourForm n), Measurable A → Measurable A' → FormMeansAtWeight.WeightedMeanBounds
    (d := d) S B C μ A A' (weightedCurvatureNorm μ (S.distanceWeight (S.lastSeparated + d) n) (8 * (Λ.k : ENNReal)))
abbrev MomentPoint.FormMeanChainAt {Λ : MomentParameters} (S : MomentPoint Λ) (C : ℝ) : Prop :=
    ∀ (N d n : ℕ) [NeZero n], S.lastSeparated + d = S.data.windowLevel → N ≤ d → n = S.levelSide (S.lastSeparated + N) →
      ∀ μ : Measure (LevelChain Λ.stepParams.side (S.lastSeparated + d) (S.data.period Λ.stepParams.side)),
      IsCanonicalGaussian (levelEnergy Λ.stepParams.coupling (S.lastSeparated + d) (S.data.period Λ.stepParams.side)) μ →
      CompletedForms.AdjacentLevelFactorization Λ.stepParams.coupling Λ.table.ρA (n := S.data.period Λ.stepParams.side) μ →
      ∀ B : Finset (Fin Λ.k), |S.formProductMean N n B 0 - ∫ X, ∏ i ∈ B, S.halfForm d (S.data.period Λ.stepParams.side) i X ∂μ| ≤
        C * (S.range : ℝ) ^ (4 * B.card) * (Λ.stepParams.side : ℝ) ^ (-(N : ℝ) / 4)
def formMeansAtWeightStatement : Prop :=
  ForAllPoints fun _ C _ X₀ S => X₀ ≤ S.scaleCoupling → S.FormMeanBoundsAt (C 0) ∧ S.FormMeanChainAt (C 1)
end YangMills.Construction.MomentLaw

noncomputable section
namespace YangMills.Construction.MomentLaw
open YangMills.Construction.CyclicFormula (OrderedDirectionPair exteriorSquareMap inversionMatrix)
open YangMills.Construction.FourDimKernel (intVecNorm mixedSecondDiff)
open YangMills.Construction.TestFunctions (EuclideanFourSpace)
open YangMills.Construction.WeightedResponses (OrientedPlaquette)
open FreeKernel.HeatKernelGreen (greenHessian)
private theorem planePairEntry_sub_le {D D' : Fin 4 → Fin 4 → ℝ} {ε : ℝ} (h : ∀ i j, |D i j - D' i j| ≤ ε)
    (p q : OrderedDirectionPair) : |planePairEntry D p q - planePairEntry D' p q| ≤ 4 * ε := by
  have h0 : 0 ≤ ε := (abs_nonneg _).trans (h 0 0)
  have h1 := abs_le.1 (h p.1.1 q.1.1); have h2 := abs_le.1 (h p.1.1 q.1.2)
  have h3 := abs_le.1 (h p.1.2 q.1.1); have h4 := abs_le.1 (h p.1.2 q.1.2)
  simp only [planePairEntry]; rw [abs_le]
  split_ifs <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
private theorem planePairEntry_greenHessian (v : EuclideanFourSpace) (hv : v ≠ 0) (p q : OrderedDirectionPair) :
    (Real.pi ^ 2 * ‖v‖ ^ 4)⁻¹ * exteriorSquareMap (inversionMatrix v) p q =
      planePairEntry (greenHessian (fun a => v a) ‖v‖) p q := by
  have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [planePairEntry, greenHessian, exteriorSquareMap, inversionMatrix, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  split_ifs <;> field_simp <;> ring

open CyclicFormula
def radialWeight (v : EuclideanFourSpace) : ℝ := (Real.pi ^ 2 * ‖v‖ ^ 4)⁻¹
def linkKernel (α β : OrderedDirectionPair) (v : EuclideanFourSpace) : ℝ :=
  radialWeight v * exteriorSquareMap (inversionMatrix v) α β

def annulus (R d : ℝ) : Set EuclideanFourSpace := {v | d ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * R}

/-- On the support of a separated test product every link lies in this compact annulus.
There are only finitely many pairs of plaquette orientations. -/
theorem link_bounds (R : ℝ) {d : ℝ} (hd : 0 < d) : ∃ M : ℝ, 1 ≤ M ∧ ∀ a b, ∀ v ∈ annulus R d, |linkKernel a b v| ≤ M ∧
      ∀ w ∈ annulus R d, |linkKernel a b v - linkKernel a b w| ≤ M * ‖v - w‖ := by
  have hs : IsCompact (annulus R d) := by
    rw [annulus, Set.ofPred_and]
    refine (isCompact_closedBall (0 : EuclideanFourSpace) (4 * R)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) ?_
    exact fun v hv => Metric.mem_closedBall.mpr ((dist_zero_right v).trans_le hv.2)
  have one (p : OrderedDirectionPair × OrderedDirectionPair) : ∃ M : ℝ, ∀ v ∈ annulus R d, |linkKernel p.1 p.2 v| ≤ M ∧
        ∀ w ∈ annulus R d, |linkKernel p.1 p.2 v - linkKernel p.1 p.2 w| ≤ M * ‖v - w‖ := by
    have smooth (v) (hv : v ∈ annulus R d) : ContDiffAt ℝ 1 (linkKernel p.1 p.2) v := by
      have hv0 := norm_pos_iff.mp (hd.trans_le hv.1)
      have hnorm : ContDiffAt ℝ 1 (fun x : EuclideanFourSpace => ‖x‖) v := contDiffAt_norm ℝ hv0
      change ContDiffAt ℝ 1 (fun x => linkKernel p.1 p.2 x) v
      simp only [linkKernel, radialWeight, exteriorSquareMap, inversionMatrix, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
      fun_prop (disch := first | assumption | positivity)
    have loc : LocallyLipschitzOn (annulus R d) (linkKernel p.1 p.2) := by
      intro v hv; obtain ⟨K, t, ht, hK⟩ := (smooth v hv).exists_lipschitzOnWith
      exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
    obtain ⟨K,hK⟩ := loc.exists_lipschitzOnWith_of_compact hs
    obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn loc.continuousOn
    refine ⟨max B K, fun v hv => ⟨(hB v hv).trans (le_max_left ..), fun w hw => ?_⟩⟩
    rw [← Real.dist_eq, ← dist_eq_norm]
    exact (hK.dist_le_mul v hv w hw).trans (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)
  choose F hF using one
  obtain ⟨M,hM⟩ := Finite.exists_le F; refine ⟨max 1 M, le_max_left .., fun a b v hv => ?_⟩
  have hm := (hM (a,b)).trans (le_max_right 1 M); obtain ⟨hb, hl⟩ := hF (a,b) v hv
  exact ⟨hb.trans hm, fun w hw => (hl w hw).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))⟩
theorem radialWeight_smul {e : ℝ} (he : 0 < e) (v : EuclideanFourSpace) :
    radialWeight (e • v) = (e⁻¹) ^ 4 * radialWeight v := by
  simp only [radialWeight, norm_smul, Real.norm_of_nonneg he.le, mul_pow, mul_inv, inv_pow, mul_left_comm]
theorem linkKernel_smul {e : ℝ} (he : 0 < e) (α β : OrderedDirectionPair) (v : EuclideanFourSpace) :
    linkKernel α β (e • v) = (e⁻¹) ^ 4 * linkKernel α β v := by
  rw [linkKernel, linkKernel, radialWeight_smul he, CyclicFormula.inversionMatrix_properties.2.2.1 e v he.ne', mul_assoc]

theorem intBarycenter_eq_add (P : IntPlaquette) (a : Fin 4) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 / 2 ∧ intBarycenter P a = (P.1 a : ℝ) + s := by
  refine ⟨(if a = P.2.1.1 then 1 / 2 else 0) + (if a = P.2.1.2 then 1 / 2 else 0), ?_, ?_, ?_⟩
  · split_ifs <;> norm_num
  · have h := P.2.2
    split_ifs with h1 h2
    · exact absurd (h1 ▸ h2 ▸ h) (lt_irrefl _)
    all_goals norm_num
  · simp [intBarycenter, add_assoc]
private theorem abs_intBarycenter_sub_sub_le (P P' : IntPlaquette) (a : Fin 4) :
    |(intBarycenter P - intBarycenter P') a - (((P.1 - P'.1) a : ℤ) : ℝ)| ≤ 1 / 2 := by
  obtain ⟨s, h0, h1, e⟩ := intBarycenter_eq_add P a
  obtain ⟨s', h0', h1', e'⟩ := intBarycenter_eq_add P' a
  rw [PiLp.sub_apply, e, e', Pi.sub_apply, Int.cast_sub, abs_le]
  constructor <;> linarith
private theorem abs_torusCurvatureProjection_le_one {m : ℕ} [NeZero m] (p p' : OrientedPlaquette m) :
    |torusCurvatureProjection p p'| ≤ 1 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h1 := Submodule.norm_starProjection_apply_le (curvatureSubspace m) (EuclideanSpace.single p' (1 : ℝ))
  rw [PiLp.norm_single] at h1 ⊢; simpa using h1

/-- Compare the finite torus directly to the continuum kernel. The shift from the
plaquette corner to its center costs one additional inverse power of distance
by rescaling to a fixed compact annulus. -/
theorem curvatureKernelBoundsStatement_holds (h1 : torusCurvatureProjectionGreenStatement)
    (h3 : torusSecondDiffNearContinuumStatement) : curvatureKernelBoundsStatement := by
  obtain ⟨A, C, htor⟩ := h3
  obtain ⟨M, hM, hLip⟩ := link_bounds 1 (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨4 * |A| + 128 * |C| + M, by positivity, fun m _ => ⟨abs_torusCurvatureProjection_le_one, ?_⟩⟩
  intro p p' P P' hP hP' hs hR
  let u := intBarycenter P - intBarycenter P'; let w := P.1 - P'.1
  let v : EuclideanFourSpace := WithLp.toLp 2 (fun a => (w a : ℝ))
  let R := ‖u‖; change 2 ≤ R at hR
  have hm' : 2 ≤ m := by
    have hb : R ≤ 2 * ((m : ℝ)/4) := _root_.YangMills.Construction.TestFunctions.norm_le_two_mul_of_abs_le u _ hs
    exact_mod_cast (show (2 : ℝ) ≤ m by linarith)
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hm'
  have hw (a) : |(w a : ℝ)| ≤ (m : ℝ) / 2 := by
    have h := abs_sub_abs_le_abs_sub (w a : ℝ) (u a); rw [abs_sub_comm] at h
    exact (sub_le_iff_le_add.mp h).trans ((add_le_add (abs_intBarycenter_sub_sub_le P P' a) (hs a)).trans (by linarith))
  have close : ‖u - v‖ ≤ 1 :=
    (_root_.YangMills.Construction.TestFunctions.norm_le_two_mul_of_abs_le _ (1/2) (abs_intBarycenter_sub_sub_le P P')).trans_eq (by norm_num)
  have hv : ‖v‖ = intVecNorm w := by
    rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.real_norm_sq_eq]
    simp only [v, PiLp.toLp_apply, sq, intVecNorm, FourVector.euclidNorm, FourVector.inner4]
  obtain ⟨lo, hi⟩ := abs_le.mp ((abs_norm_sub_norm_le u v).trans close)
  have hv' : 1 ≤ intVecNorm w := by linarith
  have hR0 : 0 < R := by linarith
  have step : |linkKernel P.2 P'.2 u - linkKernel P.2 P'.2 v| ≤ M * (R^5)⁻¹ := by
    have hu : ‖R⁻¹ • u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (x := u) (norm_pos_iff.mp hR0)
    have hvv : ‖R⁻¹ • v‖ = R⁻¹ * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hl := (hLip P.2 P'.2 (R⁻¹ • u) ⟨by rw [hu]; norm_num, by rw [hu]; norm_num⟩).2
      (R⁻¹ • v) ⟨by rw [hvv, le_inv_mul_iff₀ hR0]; linarith,
        by rw [hvv, inv_mul_le_iff₀ hR0]; linarith⟩
    rw [linkKernel_smul (by positivity), linkKernel_smul (by positivity),
      inv_inv, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < R^4), ← smul_sub,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < R⁻¹)] at hl
    have h := hl.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) close) (by linarith))
    field_simp at h ⊢; linarith only [h]
  have scaled : (intVecNorm w ^ 5)⁻¹ ≤ 32 * (R ^ 5)⁻¹ := by
    have h := inv_anti₀ (by positivity : 0 < (R/2)^5)
      (pow_le_pow_left₀ (by positivity) (show R/2 ≤ intVecNorm w by linarith) 5)
    exact h.trans_eq (by field_simp; ring)
  let f := linkKernel P.2 P'.2
  have err : |torusCurvatureProjection p p' - f v| ≤ 4 * (A * ((m:ℝ)^4)⁻¹ + C * (intVecNorm w ^ 5)⁻¹) := by
    have h0 : v ≠ 0 := norm_pos_iff.mp (by linarith)
    dsimp only [f, linkKernel, radialWeight]
    rw [h1 m hm' p p' P P' hP hP', planePairEntry_greenHessian v h0, hv]
    exact planePairEntry_sub_le (fun i j => htor m hm' i j w hw hv') _ _
  change |torusCurvatureProjection p p' - f u| ≤ (4 * |A| + 128 * |C| + M) * ((R^5)⁻¹ + ((m : ℝ)^4)⁻¹)
  rw [abs_sub_comm] at step; refine ((abs_sub_le _ (f v) _).trans (add_le_add err step)).trans ?_
  have ha := mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity : 0 ≤ ((m:ℝ)^4)⁻¹)
  have hc := mul_le_mul (le_abs_self C) scaled (by positivity) (abs_nonneg _)
  linarith only [ha,hc, show 0 ≤ (128 * |C| + M) * ((m:ℝ)^4)⁻¹ by positivity,
    show 0 ≤ 4 * |A| * (R^5)⁻¹ by positivity]
end YangMills.Construction.MomentLaw
end

set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.MomentLaw.FormMeansAtWeight
open GaussianDescent TorusFields WeightedResponses CurvatureMoments
section Holder
variable {Ω : Type} [MeasurableSpace Ω]
private theorem lintegral_abs_prod_le {ι : Type} (B : Finset ι) (P : Measure Ω) [IsProbabilityMeasure P]
    (a : ι → Ω → ℝ) (ha : ∀ i ∈ B, Measurable (a i)) (U : ENNReal)
    (hU : ∀ i ∈ B, eLpNorm (a i) (B.card : ENNReal) P ≤ U) : ∫⁻ w, ENNReal.ofReal |∏ i ∈ B, a i w| ∂P ≤ U ^ B.card := by
  have h := FiniteProductMoments.lintegral_prod_le_eLpNorm P B le_rfl a (fun i hi => (ha i hi).aestronglyMeasurable)
  simpa only [Real.enorm_eq_ofReal_abs, Finset.abs_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _), Finset.prod_const] using h.trans (Finset.prod_le_prod hU)
private theorem lintegral_abs_prod_sub_le {ι : Type} (B : Finset ι) (P : Measure Ω) [IsProbabilityMeasure P]
    (a b : ι → Ω → ℝ) (ha : ∀ i ∈ B, Measurable (a i)) (hb : ∀ i ∈ B, Measurable (b i)) (U V : ENNReal)
    (hU : ∀ i ∈ B, eLpNorm (a i) (B.card : ENNReal) P ≤ U) (hU' : ∀ i ∈ B, eLpNorm (b i) (B.card : ENNReal) P ≤ U)
    (hV : ∀ i ∈ B, eLpNorm (fun w => a i w - b i w) (B.card : ENNReal) P ≤ V) :
    ∫⁻ w, ENNReal.ofReal |∏ i ∈ B, a i w - ∏ i ∈ B, b i w| ∂P ≤ (B.card : ENNReal) * (V * U ^ (B.card - 1)) := by
  classical
  let : LinearOrder B := LinearOrder.lift' (Fintype.equivFin B) (Fintype.equivFin B).injective
  let g (j i : B) (w : Ω) := if i < j then b i w else if i = j then a j w - b j w else a i w
  have hg (j i : B) : Measurable (g j i) := by
    unfold g; split_ifs
    · exact hb i i.property
    · exact (ha j j.property).sub (hb j j.property)
    · exact ha i i.property
  have hterm (j : B) : ∫⁻ w, ∏ i : B, ‖g j i w‖ₑ ∂P ≤ V * U ^ (B.card - 1) := by
    refine (FiniteProductMoments.lintegral_prod_le_eLpNorm P Finset.univ
      (m := B.card) (by simp) (g j) (fun i _ => (hg j i).aestronglyMeasurable)).trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have hj : eLpNorm (g j j) (B.card : ENNReal) P ≤ V := by simpa [g] using hV j j.property
    have hi (i : B) (hi : i ∈ Finset.univ.erase j) : eLpNorm (g j i) (B.card : ENNReal) P ≤ U := by
      simp only [g, if_neg (Finset.ne_of_mem_erase hi)]; split_ifs
      · exact hU' i i.property
      · exact hU i i.property
    exact (mul_le_mul' hj (Finset.prod_le_prod hi)).trans_eq (by simp)
  calc ∫⁻ w, ENNReal.ofReal |∏ i ∈ B, a i w - ∏ i ∈ B, b i w| ∂P
      ≤ ∫⁻ w, ∑ j : B, ∏ i : B, ‖g j i w‖ₑ ∂P := by
        refine lintegral_mono fun w => ?_
        rw [← Finset.prod_coe_sort B (fun i => a i w), ← Finset.prod_coe_sort B (fun i => b i w)]
        rw [FiniteProductEstimates.prod_sub_eq_sum_hybrid, ← Real.enorm_eq_ofReal_abs]
        refine (eNorm_sum_le _ _).trans_eq ?_
        simp only [g, Real.enorm_eq_ofReal_abs, Finset.abs_prod,
          ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)]
        refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
        split_ifs <;> rfl
    _ = ∑ j : B, ∫⁻ w, ∏ i : B, ‖g j i w‖ₑ ∂P := by
        exact lintegral_finsetSum _ fun j _ => Finset.measurable_prod _ fun i _ => (hg j i).enorm
    _ ≤ ∑ _j : B, V * U ^ (B.card - 1) := Finset.sum_le_sum fun j _ => hterm j
    _ = _ := by simp
end Holder
private theorem colourEval_sub {n : ℕ} [NeZero n] (q : BondBilinear n) (Z Z' : ColourForm n) :
    colourEval q Z Z - colourEval q Z' Z' =
      colourEval q (fun e b => Z e b - Z' e b) Z + colourEval q Z' (fun e b => Z e b - Z' e b) := by
  simp only [colourEval, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => RecursionLemmas.bilinear_sub_bilinear q (Z e) (Z e) (Z' e) (Z' e)
section Core
variable {Λ : MomentParameters} (S : MomentPoint Λ)
private theorem root_mul_inverse (hx : 0 < S.scaleCoupling) :
    ENNReal.ofReal (S.scaleCoupling ^ ((1 : ℝ) / 2)) * ENNReal.ofReal |S.scaleCoupling ^ (-(1 / 2) : ℝ)| = 1 := by
  rw [abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hx]; norm_num
private theorem formProduct_measurable {m : ℕ} [NeZero m] (B : Finset (Fin Λ.k)) {Ω : Type} [MeasurableSpace Ω]
    {Z : Ω → ColourForm m} (hZ : Measurable Z) : Measurable (fun w => S.formProduct S.lastSeparated m B (Z w)) := by
  simp only [MomentPoint.formProduct]
  exact Finset.measurable_prod _ fun i _ => (colourEval_measurable _ hZ hZ).const_mul _
private theorem mean_formProduct_bounds {m : ℕ} [NeZero m] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hx : 0 < S.scaleCoupling) (B : Finset (Fin Λ.k)) (κ : ENNReal)
    (Nr : (Ω → ColourForm m) → ENNReal) (hQ : ∀ i ∈ B, ∀ X X' : Ω → ColourForm m, Measurable X → Measurable X' →
      eLpNorm (fun w => colourEval (S.supportForm S.lastSeparated m i) (X w) (X' w)) (B.card : ENNReal) P ≤
        κ * Nr X * Nr X')
    {Z Z' : Ω → ColourForm m} (hZ : Measurable Z) (hZ' : Measurable Z') {Y D : ENNReal}
    (hY : ENNReal.ofReal (S.scaleCoupling ^ ((1 : ℝ) / 2)) * Nr Z ≤ Y)
    (hY' : ENNReal.ofReal (S.scaleCoupling ^ ((1 : ℝ) / 2)) * Nr Z' ≤ Y)
    (hD : ENNReal.ofReal (S.scaleCoupling ^ ((1 : ℝ) / 2)) * Nr (fun w e b => Z w e b - Z' w e b) ≤ D) :
    ∫⁻ w, ENNReal.ofReal |S.formProduct S.lastSeparated m B (Z w)| ∂P ≤ (κ * Y * Y) ^ B.card ∧
    ∫⁻ w, ENNReal.ofReal |S.formProduct S.lastSeparated m B (Z w) - S.formProduct S.lastSeparated m B (Z' w)| ∂P ≤
      (B.card : ENNReal) * ((κ * D * Y + κ * Y * D) * (κ * Y * Y) ^ (B.card - 1)) := by
  simp only [MomentPoint.formProduct]
  let s := ENNReal.ofReal (S.scaleCoupling ^ ((1 : ℝ) / 2))
  let Q (i : Fin Λ.k) (X Y : Ω → ColourForm m) (w : Ω) :=
    S.scaleCoupling / 2 * colourEval (S.supportForm S.lastSeparated m i) (X w) (Y w)
  have hm (i) {X Y : Ω → ColourForm m} (hX : Measurable X) (hY : Measurable Y) : Measurable (Q i X Y) :=
    (colourEval_measurable _ hX hY).const_mul _
  have bound {X Y : Ω → ColourForm m} {u v : ENNReal} (hX : Measurable X) (hY : Measurable Y) (hu : s * Nr X ≤ u)
    (hv : s * Nr Y ≤ v) (i) (hi : i ∈ B) : eLpNorm (Q i X Y) (B.card : ENNReal) P ≤ κ * u * v := by
    have hhalf : ‖S.scaleCoupling / 2‖ₑ ≤ s * s := by
      unfold s
      rw [Real.enorm_eq_ofReal_abs, abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add hx, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    let f := fun w => colourEval (S.supportForm S.lastSeparated m i) (X w) (Y w)
    change eLpNorm ((S.scaleCoupling / 2) • f) (B.card : ENNReal) P ≤ _
    rw [eLpNorm_const_smul]; refine (mul_le_mul' hhalf (hQ i hi X Y hX hY)).trans ?_
    calc s * s * (κ * Nr X * Nr Y) = κ * (s * Nr X) * (s * Nr Y) := by ring
      _ ≤ κ * u * v := by gcongr
  have hU := bound hZ hZ hY hY
  refine ⟨lintegral_abs_prod_le B P (fun i => Q i Z Z) (fun i _ => hm i hZ hZ) _ hU, ?_⟩
  refine lintegral_abs_prod_sub_le B P (fun i => Q i Z Z) (fun i => Q i Z' Z')
    (fun i _ => hm i hZ hZ) (fun i _ => hm i hZ' hZ') _ _ hU (bound hZ' hZ' hY' hY') (@fun i hi => ?_)
  let Δ : Ω → ColourForm m := fun w e b => Z w e b - Z' w e b; have hΔ : Measurable Δ := hZ.sub hZ'
  have e : (fun w => Q i Z Z w - Q i Z' Z' w) = Q i Δ Z + Q i Z' Δ := funext fun w => by
    simp only [Q, Δ, Pi.add_apply, ← mul_sub, colourEval_sub, mul_add]
  rw [e]
  have hc : (1 : ENNReal) ≤ (B.card : ENNReal) := by exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
  exact (eLpNorm_add_le hc).trans (add_le_add (bound hΔ hZ hD hY i hi) (bound hZ' hΔ hY' hD i hi))
end Core
private theorem mean_abs_le {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure ν] {f : Ω × Ξ → ℝ} (hf : Measurable f) :
    ∫⁻ w, ENNReal.ofReal |∫ t, f (w, t) ∂ν| ∂μ ≤ ∫⁻ z, ENNReal.ofReal |f z| ∂(μ.prod ν) := by
  rw [lintegral_prod _ hf.abs.ennreal_ofReal.aemeasurable]; refine lintegral_mono fun w => ?_
  simp only [← Real.enorm_eq_ofReal_abs]; exact enorm_integral_le_lintegral_enorm _
theorem curvNorm_zero {m : ℕ} [NeZero m] {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (ω : TorusPlaquette m → ℝ) (q : ENNReal) : weightedCurvatureNorm μ ω q (fun _ : Ω => (0 : ColourForm m)) = 0 := by
  simp [weightedCurvatureNorm, curlNorm_zero]
-- Only finitely many subproducts occur. Take a common bound for the product
-- and its telescoping differences, without inflating every power to order k.
private def productCost (c u : ℝ) (b : ℕ) : ℝ := max (c ^ b * u ^ (2 * b)) ((b : ℝ) * 2 * c ^ b * u ^ (2 * b - 1))
private theorem first_bound {c k₁ R C₀ : ℝ} (hc : 0 ≤ c) (hk₁ : 1 ≤ k₁) (hR : 0 ≤ R) {b : ℕ}
    (hC : c ^ b * k₁ ^ (2 * b) ≤ C₀) (y : ENNReal) : (ENNReal.ofReal (c * R) *
    (ENNReal.ofReal k₁ * y) * (ENNReal.ofReal k₁ * y)) ^ b ≤ ENNReal.ofReal (C₀ * R ^ b) * y ^ (2 * b) := by
  have hcR := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (pow_nonneg hR b))
  refine le_of_eq_of_le ?_ (mul_le_mul' hcR le_rfl)
  simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow]; ring
private theorem second_bound {c k₁ R C₀ : ℝ} (hc : 0 ≤ c) (hk₁ : 1 ≤ k₁) (hR : 0 ≤ R) {b : ℕ} (hb : 1 ≤ b)
    (hC : (b : ℝ) * 2 * c ^ b * k₁ ^ (2 * b - 1) ≤ C₀) (y D : ENNReal) : (b : ENNReal) *
    ((ENNReal.ofReal (c * R) * D * (ENNReal.ofReal k₁ * y) + ENNReal.ofReal (c * R) * (ENNReal.ofReal k₁ * y) * D) *
    (ENNReal.ofReal (c * R) * (ENNReal.ofReal k₁ * y) * (ENNReal.ofReal k₁ * y)) ^ (b - 1)) ≤
    ENNReal.ofReal (C₀ * R ^ b) * D * y ^ (2 * b - 1) := by
  have hcR := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (pow_nonneg hR b))
  refine le_of_eq_of_le ?_ (mul_le_mul' (mul_le_mul' hcR le_rfl) le_rfl)
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [show 2 * (b' + 1) - 1 = 2 * b' + 1 by omega, Nat.add_sub_cancel]
  simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ENNReal.ofReal_natCast,
    show ENNReal.ofReal 2 = 2 by simp]
  ring
private theorem three_bounds {Λ : MomentParameters} (S : MomentPoint Λ) {d n : ℕ} [NeZero n]
    (hx : 0 < S.scaleCoupling) (B : Finset (Fin Λ.k)) {q : ENNReal} (hq : 1 ≤ q)
    (ω₁ : TorusPlaquette (fineSide Λ.stepParams.side d n) → ℝ) (ω₂ : TorusPlaquette n → ℝ) {th cξ : ENNReal}
    {c k₁ C₀ : ℝ} (hc : 0 ≤ c) (hk₁ : 1 ≤ k₁) (hC₁ : c ^ B.card * k₁ ^ (2 * B.card) ≤ C₀)
    (hC₂ : (B.card : ℝ) * 2 * c ^ B.card * k₁ ^ (2 * B.card - 1) ≤ C₀)
    (hC₀ : 0 ≤ C₀) (hth : th ≤ 1) (hthL : th ≤ ENNReal.ofReal ((Λ.stepParams.side : ℝ) ^ (-(d : ℝ) / 4)))
    (hcK : cξ ≤ ENNReal.ofReal k₁)
    (hQ : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P], ∀ i ∈ B,
      ∀ X X' : Ω → ColourForm (fineSide Λ.stepParams.side d n), Measurable X → Measurable X' →
      eLpNorm (fun w => colourEval (S.supportForm S.lastSeparated (fineSide Λ.stepParams.side d n) i) (X w) (X' w))
          (B.card : ENNReal) P ≤
        ENNReal.ofReal (c * (S.range : ℝ) ^ 4) * weightedCurvatureNorm P ω₁ q X * weightedCurvatureNorm P ω₁ q X')
    (hξ : weightedCurvatureNorm (fluctuationSampleLaw Λ.stepParams.coupling Λ.stepParams.side S.lastSeparated d n) ω₁ q
      (descendWithNoise Λ.stepParams.coupling Λ.table.ρA S.lastSeparated 1 d n 0) ≤ cξ)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hCn : ∀ X : Ω → ColourForm n, Measurable X → weightedCurvatureNorm μ ω₁ q
        (fun w => descend (L := Λ.stepParams.side) Λ.stepParams.coupling Λ.table.ρA S.lastSeparated d n (X w)) ≤
        th * weightedCurvatureNorm μ ω₂ q X)
    {A A' : Ω → ColourForm n} (hA : Measurable A) (hA' : Measurable A') :
    WeightedMeanBounds (d := d) S B C₀ μ A A' (weightedCurvatureNorm μ ω₂ q) := by
  let s := ENNReal.ofReal (S.scaleCoupling ^ ((1 : ℝ) / 2))
  let W := weightedCurvatureNorm μ ω₂ q
  let y (X X' : Ω → ColourForm n) := 1 + s * (W X + W X')
  let R : ℝ := (S.range : ℝ) ^ 4
  let T := C₀ * R ^ B.card
  have hT : 0 ≤ T := by dsimp [T, R]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hpow : (S.range : ℝ) ^ (4 * B.card) = R ^ B.card := pow_mul ..
  have hK : (1 : ENNReal) ≤ ENNReal.ofReal k₁ := by simpa using ENNReal.ofReal_le_ofReal hk₁
  let κ := ENNReal.ofReal (c * R); let K := ENNReal.ofReal k₁
  let U (X X' : Ω → ColourForm n) := K * y X X'
  let D (X X' : Ω → ColourForm n) := th * (s * W (fun w => X w - X' w))
  have raw (X X' : Ω → ColourForm n) (hX : Measurable X) (hX' : Measurable X') :
      ∫⁻ w, ENNReal.ofReal |S.formProductMean d n B (X w)| ∂μ ≤ (κ * U X X' * U X X') ^ B.card ∧
      ∫⁻ w, ENNReal.ofReal |S.formProductMean d n B (X w) - S.formProductMean d n B (X' w)| ∂μ ≤
        (B.card : ENNReal) * ((κ * D X X' * U X X' + κ * U X X' * D X X') * (κ * U X X' * U X X') ^ (B.card - 1)) := by
    have hprob := fluctuationSampleLaw_prob Λ.stepParams.coupling Λ.stepParams.side S.lastSeparated d n
    obtain ⟨hnoise, -⟩ := descended_noise_gaussian Λ.stepParams.coupling Λ.table.ρA
      Λ.stepParams.side S.lastSeparated 1 d n
    set scale := S.scaleCoupling ^ (-(1 / 2) : ℝ)
    let ν := fluctuationSampleLaw Λ.stepParams.coupling Λ.stepParams.side S.lastSeparated d n
    let P := μ.prod ν
    let Z (A : Ω → ColourForm n) (z : Ω × FluctuationSample Λ.stepParams.side S.lastSeparated d n) :=
      descendWithNoise Λ.stepParams.coupling Λ.table.ρA S.lastSeparated scale d n (A z.1) z.2
    let L := descend (L := Λ.stepParams.side) Λ.stepParams.coupling Λ.table.ρA S.lastSeparated d n
    let ξ := descendWithNoise (L := Λ.stepParams.side) Λ.stepParams.coupling Λ.table.ρA S.lastSeparated 1 d n
      (0 : ColourForm n)
    have splitZ (A) : Z A = fun z => L (A z.1) + scale • ξ z.2 := funext fun z =>
      GaussianDescent.descendWithNoise_eq Λ.stepParams.coupling Λ.table.ρA S.lastSeparated d n scale (A z.1) z.2
    have hL : Measurable L := L.continuous.measurable
    have bound (A : Ω → ColourForm n) (hm : Measurable A) (h : W A ≤ W X + W X') :
        s * weightedCurvatureNorm P ω₁ q (Z A) ≤ U X X' := by
      rw [splitZ]
      have hi := CurvatureMoments.prod_add_smul_le μ ν ω₁ hq (hL.comp hm) hnoise scale
      calc s * _ ≤ s * (th * W A + ENNReal.ofReal |scale| * cξ) :=
              mul_le_mul' le_rfl (hi.trans (add_le_add (hCn A hm) (mul_le_mul' le_rfl hξ)))
        _ = th * (s * W A) + (s * ENNReal.ofReal |scale|) * cξ := by ring
        _ ≤ K * (s * (W X + W X')) + K := by
          rw [root_mul_inverse S hx, one_mul]
          exact add_le_add (mul_le_mul' (hth.trans hK) (mul_le_mul' le_rfl h)) hcK
        _ = U X X' := by unfold U y; ring
    have hsub : s * weightedCurvatureNorm P ω₁ q (fun z => Z X z - Z X' z) ≤ D X X' := by
      have hd : Measurable (fun w => X w - X' w) := hX.sub hX'
      have e : (fun z => Z X z - Z X' z) = fun z => L (X z.1 - X' z.1) := by
        rw [splitZ, splitZ]; funext z; rw [add_sub_add_right_eq_sub, map_sub]
      have hLD : Measurable (fun w => L (X w - X' w)) := hL.comp hd
      rw [e, curvNorm_comp μ P measurePreserving_fst ω₁ q hLD]
      exact (mul_le_mul' le_rfl (hCn _ hd)).trans_eq (mul_left_comm _ _ _)
    have measurableZ (A : Ω → ColourForm n) (hA : Measurable A) : Measurable (Z A) := by
      rw [splitZ]; exact ((hL.comp hA).comp measurable_fst).add ((hnoise.comp measurable_snd).const_smul scale)
    have hZ := measurableZ X hX; have hZ' := measurableZ X' hX'
    have h := mean_formProduct_bounds S P hx B κ (weightedCurvatureNorm P ω₁ q) (hQ _ P) hZ hZ'
      (bound X hX le_self_add) (bound X' hX' le_add_self) hsub
    have hF := formProduct_measurable S B hZ; refine ⟨(mean_abs_le μ ν hF).trans h.1, ?_⟩
    have hInt := ((FormPolynomials.polyGrowth_formProduct S S.lastSeparated _ B).descend_facts
      (a := Λ.stepParams.coupling) (ρA := Λ.table.ρA) (L := Λ.stepParams.side) (t := S.lastSeparated)
      (d := d) (n := n) scale).1
    refine le_trans ?_ ((mean_abs_le μ ν (hF.sub (formProduct_measurable S B hZ'))).trans h.2)
    refine lintegral_mono fun w => le_of_eq ?_
    exact congrArg (fun z : ℝ => ENNReal.ofReal |z|) (integral_sub (hInt (X w)) (hInt (X' w))).symm
  have difference (X X' : Ω → ColourForm n) (hX : Measurable X) (hX' : Measurable X') :
      ∫⁻ w, ENNReal.ofReal |S.formProductMean d n B (X w) - S.formProductMean d n B (X' w)| ∂μ ≤
        ENNReal.ofReal T * (th * (s * W (fun w => X w - X' w))) * (y X X') ^ (2 * B.card - 1) := by
    have h := (raw X X' hX hX').2
    rcases Nat.eq_zero_or_pos B.card with hz | hp
    · exact h.trans (by simp [hz])
    · exact h.trans (second_bound hc hk₁ hR hp hC₂ _ _)
  unfold WeightedMeanBounds; dsimp only; rw [hpow]
  refine ⟨(raw A A' hA hA').1.trans (first_bound hc hk₁ hR hC₁ _), ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos B.card with hz | hp
    · simp [(Finset.card_eq_zero.mp hz : B = ∅), MomentPoint.formProductMean, MomentPoint.formProduct]
    have h := difference A (fun _ => 0) hA measurable_const; simp only [sub_zero] at h
    have hY : y A (fun _ => 0) ≤ y A A' := by
      simp only [y, W, curvNorm_zero, add_zero]; exact add_le_add le_rfl (mul_le_mul' le_rfl le_self_add)
    have hW : s * W A ≤ y A A' := (mul_le_mul' le_rfl le_self_add).trans le_add_self
    refine h.trans ?_; rw [ENNReal.ofReal_mul hT]
    calc ENNReal.ofReal T * (th * (s * W A)) * (y A fun _ => 0) ^ (2 * B.card - 1)
        ≤ ENNReal.ofReal T * (ENNReal.ofReal ((Λ.stepParams.side : ℝ) ^ (-(d : ℝ) / 4)) * y A A') *
            (y A A') ^ (2 * B.card - 1) := by gcongr
      _ = _ := by
        rw [← mul_assoc (ENNReal.ofReal T), mul_assoc _ (y A A'), ← pow_succ',
          Nat.sub_add_cancel (by omega : 1 ≤ 2 * B.card)]
  · refine (difference A A' hA hA').trans ?_; rw [ENNReal.ofReal_mul hT]
    change ENNReal.ofReal T * (th * (s * W (fun w => A w - A' w))) * (y A A') ^ (2 * B.card - 1) ≤
      ENNReal.ofReal T * s * W (fun w => A w - A' w) * (y A A') ^ (2 * B.card - 1)
    rw [mul_assoc (ENNReal.ofReal T) s]
    exact mul_le_mul' (mul_le_mul' le_rfl (mul_le_of_le_one_left' hth)) le_rfl
-- Expectation
private theorem mean_against_integral {Ω : Type} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g f : Ω → ℝ) (p₀ : ℝ) (hint : Integrable g μ) (hmean : (∫ w, g w ∂μ) = ∫ w, f w ∂μ) (bound : ENNReal)
    (hb : ∫⁻ w, ENNReal.ofReal |g w - p₀| ∂μ ≤ bound) : ENNReal.ofReal |p₀ - ∫ w, f w ∂μ| ≤ bound := by
  have h := eNorm_integral_le_lintegral_eNorm (μ := μ) (fun w => g w - p₀)
  simp only [Real.enorm_eq_ofReal_abs, integral_sub hint (integrable_const _), integral_const,
    probReal_univ, one_smul, hmean] at h
  rw [abs_sub_comm]; exact h.trans hb
section Assembly
variable {Λ : MomentParameters} (S : MomentPoint Λ)
private theorem supportForm_bound {c CQ : ℝ} (hcQ : CQ ≤ c) (hQ3 : ∀ i, SupportFormMomentBound S CQ i)
    {m : ℕ} [NeZero m] (hm : m = S.levelSide S.lastSeparated) (B : Finset (Fin Λ.k))
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    ∀ i ∈ B, ∀ X X' : Ω → ColourForm m, Measurable X → Measurable X' →
      eLpNorm (fun w => colourEval (S.supportForm S.lastSeparated m i) (X w) (X' w)) (B.card : ENNReal) P ≤
        ENNReal.ofReal (c * (S.range : ℝ) ^ 4) *
          weightedCurvatureNorm P (S.distanceWeight S.lastSeparated m) (8 * (Λ.k : ENNReal)) X *
          weightedCurvatureNorm P (S.distanceWeight S.lastSeparated m) (8 * (Λ.k : ENNReal)) X' := by
  subst hm; intro i hi X X' hX hX'; have hb : 1 ≤ B.card := Finset.card_pos.mpr ⟨i, hi⟩
  have hbk : B.card ≤ Λ.k := by simpa using Finset.card_le_univ B
  refine (hQ3 i Ω P X X' B.card (by exact_mod_cast hb) hX hX').trans ?_
  have hq : 2 * (B.card : ENNReal) ≤ 8 * (Λ.k : ENNReal) := mul_le_mul' (by norm_num) (by exact_mod_cast hbk)
  have hr : ENNReal.ofReal (CQ * (S.range : ℝ) ^ 4) ≤ ENNReal.ofReal (c * (S.range : ℝ) ^ 4) := by gcongr
  exact mul_le_mul' (mul_le_mul' hr (CurvatureMoments.curvNorm_exponent_mono P _ hq X))
    (CurvatureMoments.curvNorm_exponent_mono P _ hq X')
private theorem core_bounds (hD : Λ.table.Admissible) (hx : 0 < S.scaleCoupling) {CQ θ CM : ℝ}
    (hQ3 : ∀ i, SupportFormMomentBound S CQ i)
    (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 2⁻¹ ^ 10 * (Λ.stepParams.side : ℝ) ^ (-(1 / 4) : ℝ))
    (hC : weightedResponseContraction Λ.stepParams Λ.table.ρA θ)
    (hM : ∀ (d n : ℕ) [NeZero n], S.lastSeparated + d ≤ S.data.windowLevel → n = S.levelSide (S.lastSeparated + d) →
      weightedCurvatureNorm (fluctuationSampleLaw Λ.stepParams.coupling Λ.stepParams.side S.lastSeparated d n)
        (fun _ => 1) (8 * (Λ.k : ENNReal))
        (descendWithNoise Λ.stepParams.coupling Λ.table.ρA S.lastSeparated 1 d n 0) ≤ ENNReal.ofReal CM)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hB : ∀ B : Finset (Fin Λ.k), productCost (max CQ 0) (max 1 CM) B.card ≤ C₀)
    (d n : ℕ) [NeZero n] (hd : S.lastSeparated + d ≤ S.data.windowLevel)
    (hn : n = S.levelSide (S.lastSeparated + d)) (B : Finset (Fin Λ.k))
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {A A' : Ω → ColourForm n}
    (hA : Measurable A) (hA' : Measurable A') :
    WeightedMeanBounds (d := d) S B C₀ μ A A'
      (weightedCurvatureNorm μ (S.distanceWeight (S.lastSeparated + d) n) (8 * (Λ.k : ENNReal))) := by
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp (hB B)
  have hL : (1 : ℝ) ≤ (Λ.stepParams.side : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Λ.stepParams.side)
  have hLq : (Λ.stepParams.side : ℝ) ^ (-(1 / 4) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hθL : θ ≤ (Λ.stepParams.side : ℝ) ^ (-(1 / 4) : ℝ) :=
    hθ.trans (mul_le_of_le_one_left (by positivity) (by norm_num))
  have hth : ENNReal.ofReal (θ ^ d) ≤ 1 := ENNReal.ofReal_le_one.mpr (pow_le_one₀ hθ₀ (hθL.trans hLq))
  have hthL : ENNReal.ofReal (θ ^ d) ≤ ENNReal.ofReal ((Λ.stepParams.side : ℝ) ^ (-(d : ℝ) / 4)) := by
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hθ₀ hθL d).trans (le_of_eq ?_))
    rw [← Real.rpow_mul_natCast (by positivity), show -(1 / 4 : ℝ) * d = -(d : ℝ) / 4 by ring]
  have hq1 : (1 : ENNReal) ≤ 8 * (Λ.k : ENNReal) := by
    exact_mod_cast (Nat.mul_pos (by decide : 0 < 8) (NeZero.pos Λ.k) : 1 ≤ 8 * Λ.k)
  have hm : fineSide Λ.stepParams.side d n = S.levelSide S.lastSeparated := by
    subst hn
    rw [fineSide_eq]; exact S.data.sideAt_mul_pow Λ.stepParams.side S.lastSeparated d hd
  have h64 : 64 ≤ n := (by decide : 64 ≤ 4096).trans (hD.n₀_ge.trans ((S.n₀_le_levelSide _).trans_eq hn.symm))
  have hcK : ENNReal.ofReal CM ≤ ENNReal.ofReal (max 1 CM) := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  refine three_bounds S hx B hq1 (S.distanceWeight S.lastSeparated _) (S.distanceWeight (S.lastSeparated + d) n)
    (le_max_right _ _) (le_max_left _ _)
    h₁ h₂ hC₀ hth hthL hcK (fun Ω _ P _ => supportForm_bound S (le_max_left CQ 0) hQ3 hm B Ω P)
    ((curvNorm_weight_mono _ (fun p => S.distanceWeight_le_one hD.rt_pos.le _ _ p) _ _).trans (hM d n hd hn)) μ
    ?_ hA hA'
  intro X hX; rw [ENNReal.ofReal_pow hθ₀]
  refine curvNorm_descend_le (a := Λ.stepParams.coupling) (ρA := Λ.table.ρA) (L := Λ.stepParams.side)
    (fun u n _ => S.distanceWeight u n) S.lastSeparated μ (fun u m _ hm Y hY => ?_) d n h64 X hX
  have hL2 : 2 ≤ Λ.stepParams.side := le_trans (by norm_num) hD.L_ge; have hr := hD.rt_pos
  have hslow := isSlowlyVaryingPair_distanceWeight S (n := m) hD.L_odd hL2
    (show 0 ≤ Λ.table.rt / 2 ^ 10 / 8 by positivity) u
  exact hC u m hm _ _ (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _) hslow Ω μ Y _ hq1 hY
end Assembly
theorem formMeansAtWeightStatement_holds (hW : scaleWindowStatement) (hQ : supportFormCurvatureKernelStatement)
    (hC : ForAllParameters responseContractionAt) (hM : formMeansStatement) : formMeansAtWeightStatement := by
  unfold formMeansAtWeightStatement ForAllPoints
  refine forAllParameters_iff.mpr ?_
  filter_upwards [eventually_momentConditions, ForAllPoints.eventually hW, ForAllPoints.eventually hQ,
    forAllParameters_iff.mp hC, ForAllPoints.eventually hM, forAllParameters_iff.mp gaussianChainCoordinates] with
    Λ cond ⟨CW, _, XW, _, hXW, hWS⟩ ⟨CQ, _, _, _, _, hQS⟩ ⟨_, hθ₀, hθ, hlast⟩
    ⟨CM, _, _, _, _, hMS⟩ hGS
  have hD := cond.table; have hy : 1 ≤ Λ.floor := (hD.fits _ cond.floor).y₁_ge
  have hk : 1 ≤ Λ.k := le_trans (by decide) cond.min_order; let C₂ := (2 * Λ.table.coercivity)⁻¹
  have hC₂ : 0 ≤ C₂ := inv_nonneg.mpr (mul_nonneg (by norm_num) hD.cK_pos.le)
  let G₀ := 3 * (Real.sqrt C₂ * StepGradients.stdGaussianNorm (8 * Λ.k))
  have hG₀0 : 0 ≤ G₀ := by unfold G₀; positivity [StepGradients.stdGaussianNorm_nonneg (8 * Λ.k)]
  let cost := productCost (max (CQ 0) 0) (max 1 (CM 0))
  obtain ⟨C₀, hcost⟩ := (Set.finite_range fun B : Finset (Fin Λ.k) => cost B.card).bddAbove
  have hB (B : Finset (Fin Λ.k)) : cost B.card ≤ C₀ := hcost ⟨B, rfl⟩
  have hC₀ : 0 ≤ C₀ := le_trans (by norm_num [cost, productCost]) (hB ∅)
  let C (i : ℕ) := if i = 0 then C₀ else C₀ * (1 + G₀) ^ (2 * Λ.k)
  refine ⟨C, 1, max XW Λ.floor, one_pos, le_max_right _ _, fun S hX => ?_⟩
  have hxs : 1 ≤ S.scaleCoupling := hy.trans ((le_max_right _ _).trans hX); have hx := zero_lt_one.trans_le hxs
  obtain ⟨_, _, _, hwin, _⟩ := hWS S ((le_max_left _ _).trans hX); obtain ⟨hξ, _, _, hcond⟩ := hMS S
  have hL0 : 0 ≤ (Λ.stepParams.side : ℝ) ^ (-(1 / 2) : ℝ) := by positivity
  have hcore := core_bounds S hD hx (hQS S) (mul_nonneg hθ₀.le hL0) hθ hlast hξ hC₀ hB
  refine ⟨?_, ?_⟩
  · exact fun d n _ hd hn B Ω _ μ _ A A' hA hA' => hcore d n (by omega) hn B μ hA hA'
  · intro N d n _ hK hN hn μ hμ hdown B; obtain ⟨e, rfl⟩ : ∃ e, d = N + e := ⟨d - N, by omega⟩
    have hK' : S.lastSeparated + N + e = S.data.windowLevel := by omega
    have hnn : n = fineSide Λ.stepParams.side e (S.data.period Λ.stepParams.side) := hn.trans (S.fineSide_period hK').symm
    subst hnn; have := hμ.isProbabilityMeasure
    let top := S.data.period Λ.stepParams.side
    let L := Λ.stepParams.side; let K := S.lastSeparated + (N + e)
    let c := S.scaleCoupling ^ (-(1 / 2) : ℝ)
    let ω := S.distanceWeight (S.lastSeparated + N) (fineSide L e top); let q := 8 * (Λ.k : ENNReal)
    have heK : e ≤ K := by unfold K; omega
    let A := fun X : LevelChain L K top => chainBottom e top (CompletedForms.truncateTop e K top heK X)
    have hA : Measurable A := (measurable_chainBottom (L := L) e top).comp
      (ChainDownward.measurable_truncateTop e K top heK)
    have hcurv (k : ℕ) (he : S.lastSeparated + N + e = k)
        (ν : Measure (LevelChain L k top)) (hc : IsCanonicalGaussian (levelEnergy Λ.stepParams.coupling k top) ν) :
        weightedCurvatureNorm ν ω q (fun X =>
          chainBottom e top (CompletedForms.truncateTop e k top (by omega) X)) ≤ ENNReal.ofReal G₀ := by
      subst k; simp only [CompletedForms.chainBottom_truncateTop]
      let u := S.lastSeparated + N
      have hKin := GaussianChainCoordinates.coordinates_of_hyps hGS u e top S.n₀_le_period
      have h := curvNorm_of_field ν (levelFieldLinear (L := L) u e top)
        ((measurable_chainTop (L := L) u _).comp (measurable_chainDescend (L := L) u e top))
        ω (fun p => S.distanceWeight_le_one hD.rt_pos.le _ _ p)
        hC₂ le_rfl hKin hc (by omega : 1 ≤ 8 * Λ.k)
      rwa [Nat.cast_mul, Nat.cast_ofNat] at h
    obtain ⟨hint, hmean⟩ := hcond (N + e) hK μ hμ hdown B N e rfl
    have hf (X) : S.formProduct S.lastSeparated _ B (c • chainTop S.lastSeparated _
      (chainDescend S.lastSeparated (N + e) top X)) = ∏ i ∈ B, S.halfForm (N + e) top i X := by
      unfold MomentPoint.formProduct MomentPoint.halfForm
      refine Finset.prod_congr rfl fun i _ => ?_; unfold c
      rw [colourEval_scale, ← Real.rpow_add hx, show (-(1 / 2) + -(1 / 2) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      field_simp
    have hAG : Measurable (fun X => c • A X) := (measurable_const_smul c).comp hA
    have hb := hcore N _ (by omega) (S.fineSide_period hK') B μ (A' := fun _ => 0) hAG measurable_const
    have key := mean_against_integral μ _ _ (S.formProductMean N _ B 0) hint hmean _ hb.2.1
    set s := ENNReal.ofReal (S.scaleCoupling ^ ((1 : ℝ) / 2))
    have hy : (1 + s * (weightedCurvatureNorm μ ω q (fun X => c • A X) +
        weightedCurvatureNorm μ ω q (fun _ => 0))) ≤ ENNReal.ofReal (1 + G₀) := by
      rw [curvNorm_zero, add_zero, ENNReal.ofReal_add zero_le_one hG₀0, ENNReal.ofReal_one]
      refine add_le_add le_rfl ((mul_le_mul_right (curvNorm_const_mul_le μ ω q c A) s).trans ?_)
      unfold s c; rw [← mul_assoc, root_mul_inverse S hx, one_mul]
      exact hcurv K (by unfold K; omega) μ hμ
    have hT : 0 ≤ C₀ * (S.range : ℝ) ^ (4 * B.card) * (Λ.stepParams.side : ℝ) ^ (-(N : ℝ) / 4) := by positivity
    have fin := key.trans (mul_le_mul' le_rfl (pow_le_pow_left' hy (2 * B.card)))
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hT,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at fin
    have hbk : B.card ≤ Λ.k := by simpa using Finset.card_le_univ B
    have hp : (1 + G₀) ^ (2 * B.card) ≤ (1 + G₀) ^ (2 * Λ.k) := pow_le_pow_right₀ (by linarith) (by omega)
    simp only [C, one_ne_zero, if_false]
    calc
      _ ≤ C₀ * (1 + G₀) ^ (2 * B.card) * (S.range : ℝ) ^ (4 * B.card) *
          (Λ.stepParams.side : ℝ) ^ (-(N : ℝ) / 4) := by rw [← funext hf]; exact fin.trans_eq (by ring)
      _ ≤ _ := by gcongr
end YangMills.Construction.MomentLaw.FormMeansAtWeight
