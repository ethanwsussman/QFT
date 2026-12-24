import YangMills.Polymers.Contours.LocalSharesAndCosts
import YangMills.Polymers.Frames.IntegrandOfTheColdStep
noncomputable section
open scoped Quaternion
open MeasureTheory

namespace YangMills.Construction.StepSettings
open BlockAverages LumpContours ColdStepAtMirrorFrames StepCosts TorusFields TorusLumps
structure StepSetup where
  params : StepParameters
  depth : ℕ
  coupling : ℝ
  nextCoupling : ℝ
  functional : TorusFunctional
  density : LocalDensity
  labels : LabelSpace
  labelWeight : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → labels.Ω) → ℝ
  clusterFactor : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → labels.Ω) → Finset (TorusSite n) → ℝ
  siteDensity : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → labels.Ω) → ℝ
  anchorRadius : ℝ
  barrierFn : ℝ → ℝ
variable (R : StepSetup)
def StepSetup.range : ℕ := clusterRange R.coupling
def StepSetup.frameReach : ℕ := R.range / 2 ^ 11
def StepSetup.ballRadius : ℝ := R.params.threshold / 64
theorem StepSetup.ballRadius_pos_of_threshold (h : 0 < R.params.threshold) : 0 < R.ballRadius := div_pos h (by norm_num)
variable {n : ℕ}
def StepSetup.nextRange (R : StepSetup) : ℕ := clusterRange R.nextCoupling
abbrev FreeCoords (free : Finset (TorusBond n)) : Type := free → EuclideanSpace ℝ (Fin 3)
structure ChartSetting (n : ℕ) where
  coarse : TorusField n
  region : Finset (TorusSite n)
  fine : TorusField (n * R.params.side)
  support : Finset (TorusSite (n * R.params.side))
  labelling : support → R.labels.Ω
  bases : BaseChoice R.params.side n
  free : Finset (TorusBond (n * R.params.side))
  bad : Finset (TorusBond (n * R.params.side))
variable {R}
def gaugeAt (W : TorusField (n * R.params.side)) (x : TorusSite (n * R.params.side)) : UnitQuaternion := axialGauge 1
    (readAtLevel (stepBlockFrame R.params.side n) 0 W) (torusSiteInFrame (stepBlockFrame R.params.side n) 0 x)
open Classical in
def chartLink (s : ChartSetting R n) (x : TorusSite (n * R.params.side)) (i : Fin 4)
    (w : imaginaryQuaternions) : UnitQuaternion :=
  (gaugeAt s.fine x)⁻¹ * (if IsCrossingBond (F := stepBlockFrame R.params.side n)
        (torusSiteInFrame (stepBlockFrame R.params.side n) 0 x, i)
      then expUnit w * s.coarse (parentBlock R.params.side x) i else expUnit w) *
    gaugeAt s.fine (x + TorusFields.unitStep (n * R.params.side) i)
def ChartSetting.frame (s : ChartSetting R n) (b : TorusBond (n * R.params.side)) : imaginaryQuaternions :=
  frameCoord R.params R.anchorRadius R.depth R.frameReach s.coarse b
open Classical in
def ChartSetting.field (s : ChartSetting R n) (η : FreeCoords s.free) : TorusField (n * R.params.side) :=
  fun x i =>
    if h : (x, i) ∈ s.free then chartLink s x i (s.frame (x, i) + toImaginary (η ⟨(x, i), h⟩))
    else s.fine x i
def coordNorm (v : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖(toImaginary v : ℍ[ℝ])‖
def ChartSetting.InBalls (s : ChartSetting R n) (η : FreeCoords s.free) : Prop := ∀ b, coordNorm (η b) ≤ R.ballRadius
def bondBlock (b : TorusBond (n * R.params.side)) : TorusSite n := parentBlock R.params.side b.1
def toCoords (w : imaginaryQuaternions) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(w : ℍ[ℝ]).imI, (w : ℍ[ℝ]).imJ, (w : ℍ[ℝ]).imK]
open Classical in
def ChartSetting.logJacobian [NeZero n] (s : ChartSetting R n) (W : TorusField (n * R.params.side))
    (η : FreeCoords s.free) (Y : TorusSite n) : ℝ :=
  ∑ i : Fin 4, logPartitionGap (R.params.coupling * R.coupling * meanNorm R.params W s.bases (Y, i)) +
    ∑ b : s.free, if bondBlock (R := R) b.1 = Y then
      Real.log (haarLogDensity (toCoords (s.frame b.1) + η b)) else 0
def ChartSetting.blockDensity [NeZero n] [NeZero (n * R.params.side)] (s : ChartSetting R n)
    (W : TorusField (n * R.params.side)) (Y : TorusSite n) : ℝ :=
  ∑ y ∈ sitesInBlocks R.params.side {Y}, R.siteDensity (n * R.params.side) y W s.support s.labelling
def ChartSetting.potential [NeZero n] (s : ChartSetting R n) (η : FreeCoords s.free) : ℝ :=
  ∑ Y : TorusSite n, (R.coupling * blockCost R.params R.depth (s.field η) s.coarse s.bases Y -
    s.blockDensity (s.field η) Y - s.logJacobian (s.field η) η Y)
structure ChartSetting.IsAdmissible [NeZero n] (s : ChartSetting R n) : Prop where
  subset_chart : s.free ⊆ chartBonds R.params.side n
  isHull : ∀ η, s.InBalls η → IsHullState R.params R.range (s.field η) s.support
  hotLumps_eq : ∀ η, s.InBalls η → torusHotLumps R.params (s.field η) = torusHotLumps R.params s.fine
  factor_ne_zero : ∀ η, s.InBalls η → ∀ X ∈ chainComponents R.range s.support,
    R.clusterFactor (n * R.params.side) (s.field η) s.support s.labelling X ≠ 0
  far_from_support : ∀ b ∈ s.free, ∀ z ∈ s.support ∪ torusHotSites R.params s.fine,
    4 * R.range ≤ supDist b.1 z + R.params.side + 1
  curvature_lt : ∀ η, s.InBalls η → ∀ b ∈ s.free, ∀ (x : TorusSite (n * R.params.side)) (μ ν : Fin 4), μ < ν →
    supDist x b.1 ≤ 3 * R.range → curvature (s.field η) x μ ν < R.params.threshold / 4
  region_spec : (s.region = Finset.univ ∧ IsCold (9 / 8 * R.params.threshold) s.coarse) ∨ (IsBlockTorusSide R.params n ∧
      s.region = Finset.univ \ thickening lumpRange (torusHotSites R.params s.coarse) ∧
      ∀ b ∈ s.free, ∀ z : TorusSite (n * R.params.side),
        parentBlock R.params.side z ∈ thickening (2 * R.nextRange) (torusHotSites R.params s.coarse) →
        4 * R.range ≤ supDist b.1 z + R.params.side + 1)
  near_frame : ∀ b ∈ s.free, ∀ b' ∈ chartBonds R.params.side n, b' ∉ s.free → supDist b.1 b'.1 ≤ 3 * R.range →
    ‖((chartCoord R.params s.coarse s.fine b' : imaginaryQuaternions) : ℍ[ℝ]) -
      ((s.frame b' : imaginaryQuaternions) : ℍ[ℝ])‖ ≤ R.ballRadius
  isBaseChoice : IsBaseChoice R.params.baseDepth (stepHotLumps R.params s.fine) s.bases
  cutoff_ne_zero : ∀ b ∈ chartBonds R.params.side n, b ∉ s.free → b ∉ s.bad → cutoffFactor R.ballRadius R.barrierFn
      ‖((chartCoord R.params s.coarse s.fine b : imaginaryQuaternions) : ℍ[ℝ]) -
        ((s.frame b : imaginaryQuaternions) : ℍ[ℝ])‖ ≠ 0
  half_le_meanNorm : ∀ η, s.InBalls η → ∀ b ∈ s.free, ∀ c : TorusBond n,
    supDist (parentBlock R.params.side b.1) c.1 ≤ 16 → 1 / 2 ≤ meanNorm R.params (s.field η) s.bases c
def bondBlockDist (b b' : TorusBond (n * R.params.side)) : ℕ := supDist (bondBlock (R := R) b) (bondBlock (R := R) b')
def StepSetup.HasExpansions (R : StepSetup) : Prop := ColdExpansion R.params R.depth R.coupling R.functional R.density ∧
    HullExpansion R.params R.depth R.coupling R.functional R.density R.labels R.labelWeight
      R.clusterFactor R.siteDensity
def ChartSetting.partPotential [NeZero n] (s : ChartSetting R n) (ν : ℝ) (η : FreeCoords s.free) : ℝ :=
  ∑ Y : TorusSite n, (R.coupling * blockCost R.params R.depth (s.field η) s.coarse s.bases Y -
    ν * s.blockDensity (s.field η) Y - s.logJacobian (s.field η) η Y)
open Classical in
def ChartSetting.restrictTo (s : ChartSetting R n) (X : Finset s.free) (η : FreeCoords s.free) : FreeCoords s.free :=
  fun b => if b ∈ X then η b else 0
theorem ChartSetting.continuous_field (s : ChartSetting R n) : Continuous s.field := by
  classical
  refine continuous_pi fun x => continuous_pi fun i => ?_
  unfold ChartSetting.field; by_cases hf : (x, i) ∈ s.free
  · simp only [dif_pos hf]; unfold chartLink
    have he : Continuous fun η : FreeCoords s.free => expUnit (s.frame (x, i) + toImaginary (η ⟨(x, i), hf⟩)) :=
      continuous_expUnit.comp (continuous_const.add (StepCostLocality.continuous_toImaginary.comp (continuous_apply _)))
    split_ifs
    · exact ((he.mul_const _).const_mul _).mul_const _
    · exact (he.const_mul _).mul_const _
  · simp only [dif_neg hf]; exact continuous_const
theorem _root_.YangMills.Construction.ClusterExpansionOfAStep.ChartSetting.measurable_field {R : StepSetup} {n : ℕ} (s : StepSettings.ChartSetting R n) :
    Measurable s.field :=
  measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun i =>
    ((continuous_apply i).comp ((continuous_apply x).comp s.continuous_field)).measurable
end YangMills.Construction.StepSettings

namespace YangMills.Construction.StepSettings
open BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps StepCosts
variable (R : StepSetup) {n : ℕ}
def hotCoreSites [NeZero n] (V : TorusField n) : Finset (TorusSite n) :=
  thickening (2 * R.nextRange) (torusHotSites R.params V)
def bondMark (V : TorusField n) (W : TorusField (n * R.params.side)) (b : TorusBond (n * R.params.side)) :
    ℝ := cutoffFactor R.ballRadius R.barrierFn ‖((chartCoord R.params V W b : imaginaryQuaternions) : ℍ[ℝ]) -
    ((frameCoord R.params R.anchorRadius R.depth R.frameReach V b : imaginaryQuaternions) : ℍ[ℝ])‖
section Offsets
variable {L : ℕ}
def blockSite (y : TorusSite n) (o : BlockOffset L) : TorusSite (n * L) :=
  siteOfInt fun i => (L : ℤ) * ((y i).cast : ℤ) + (((o i : ℕ) : ℤ) - ((L : ℤ) - 1) / 2)
def siteOffset [NeZero L] (x : TorusSite (n * L)) : BlockOffset L :=
  fun i => Fin.ofNat L (((((x i).cast : ℤ) + ((L : ℤ) - 1) / 2) % (L : ℤ)).toNat)
end Offsets
variable [NeZero n]
def markedBonds (C : Finset (TorusSite n)) : Finset (TorusBond (n * R.params.side)) :=
  open Classical in (chartBonds R.params.side n).filter fun b => parentBlock R.params.side b.1 ∉ C
def markProduct (C : Finset (TorusSite n)) (V : TorusField n) (W : TorusField (n * R.params.side))
    (bad : Finset (TorusBond (n * R.params.side))) : ℝ :=
  open Classical in
  ∏ b ∈ markedBonds R C, if b ∈ bad then 1 - bondMark R V W b else bondMark R V W b
def baseOffset (b : BaseChoice R.params.side n) (y : TorusSite n) : BlockOffset R.params.side :=
  siteOffset (toTorusSite (n * R.params.side) (b (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y)))
def blockConfigAt (C Z : Finset (TorusSite n)) (W : TorusField (n * R.params.side))
    (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω)
    (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n) (y : TorusSite n) :
    BlockLabels R.labels.Ω R.params.side :=
  open Classical in
  { isCore := decide (y ∈ C)
    badBond := fun q => decide ((blockSite y q.1, q.2) ∈ bad)
    siteLabel := fun o => if h : blockSite y o ∈ Yt then Sum.inr (ωt ⟨_, h⟩) else Sum.inl ()
    basePoint := baseOffset R b y
    linkValue := fun q =>
      if parentBlock R.params.side (blockSite (L := R.params.side) y q.1 + TorusFields.unitStep (n * R.params.side) q.2) ∈ Z
      then Sum.inr (W (blockSite y q.1) q.2) else Sum.inl () }
abbrev CoarseState (n : ℕ) : Type := Σ Y : Finset (TorusSite n), (Y → CoarseLabel R.labels.Ω R.params.side)
def coarseStateOf (C : Finset (TorusSite n)) (W : TorusField (n * R.params.side))
    (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω)
    (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n) : CoarseState R n :=
  open Classical in
  ⟨coarseHull R.params.side R.range R.nextRange bad Yt C, fun y =>
    if (y : TorusSite n) ∈ storedBlocks R.params.side R.range bad Yt C then
      Sum.inr (blockConfigAt R C (storedBlocks R.params.side R.range bad Yt C) W Yt ωt bad b y)
    else Sum.inl ()⟩
variable {R}
def CoarseState.markAt (q : CoarseState R n) (y : TorusSite n) : Option (BlockLabels R.labels.Ω R.params.side) :=
  open Classical in
  if h : y ∈ q.1 then (match q.2 ⟨y, h⟩ with
    | Sum.inr s => some s
    | Sum.inl _ => none) else none
def CoarseState.fieldWithStoredLinks (q : CoarseState R n) (W : TorusField (n * R.params.side)) :
    TorusField (n * R.params.side) := fun x i =>
  match q.markAt (parentBlock R.params.side x) with
  | some s => (match s.linkValue (siteOffset x, i) with
    | Sum.inr g => g
    | Sum.inl _ => W x i)
  | none => W x i
def CoarseState.labelAt (q : CoarseState R n) (z : TorusSite (n * R.params.side)) : WithNone R.labels.Ω :=
  match q.markAt (parentBlock R.params.side z) with
  | some s => s.siteLabel (siteOffset z)
  | none => Sum.inl ()
open Classical in
def CoarseState.unlabelled (q : CoarseState R n) (Yt : Finset (TorusSite (n * R.params.side))) :
    Finset (TorusSite (n * R.params.side)) := Yt.filter fun z => q.labelAt z = Sum.inl ()
def CoarseState.fillLabels (q : CoarseState R n) (Yt : Finset (TorusSite (n * R.params.side)))
    (ν : q.unlabelled Yt → R.labels.Ω) : Yt → R.labels.Ω :=
  open Classical in fun z =>
    match hz : q.labelAt (z : TorusSite (n * R.params.side)) with
    | Sum.inr a => a
    | Sum.inl _ => ν ⟨z, Finset.mem_filter.mpr ⟨z.2, by rw [hz]⟩⟩
def baseLaw (W : TorusField (n * R.params.side)) (b : BaseChoice R.params.side n) : ℝ :=
  open Classical in
  if b ∈ baseChoices R.params (readAtLevel (stepBlockFrame R.params.side n) 0 W)
  then 1 / ((baseChoices R.params (readAtLevel (stepBlockFrame R.params.side n) 0 W)).card : ℝ) else 0
theorem _root_.YangMills.Construction.ClusterExpansionOfAStep.SmoothOffHull.baseLaw_nonneg_of_field
    (W : TorusField (n * R.params.side)) (b : BaseChoice R.params.side n) : 0 ≤ baseLaw (R := R) W b :=
  ite_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) le_rfl
variable (R)
def stepWeight (C : Finset (TorusSite n)) (V : TorusField n) (W : TorusField (n * R.params.side))
    (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω)
    (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n) : ℝ :=
  R.labelWeight (n * R.params.side) W Yt ωt * baseLaw W b * (∏ c : (stepBlockFrame R.params.side n).Cell × Fin 4,
      bondKernel R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 W)
        (readAtLevel (stepBlockFrame R.params.side n) 1 V) b c) *
    markProduct R C V W bad
open Classical in
theorem _root_.YangMills.Construction.ClusterExpansionOfAStep.prod_marks_bounds
    (hc : ColdStepAtMirrorFrames.IsCutoff R.ballRadius R.barrierFn) (V : TorusField n)
    (W : TorusField (n * R.params.side)) (M bad : Finset (TorusBond (n * R.params.side))) :
    let p := ∏ b ∈ M, (if b ∈ bad then 1 - bondMark R V W b else bondMark R V W b)
    0 ≤ p ∧ p ≤ 1 := by
  have h (b) : 0 ≤ (if b ∈ bad then 1 - bondMark R V W b else bondMark R V W b) ∧
      (if b ∈ bad then 1 - bondMark R V W b else bondMark R V W b) ≤ 1 := by
    have hb : 0 ≤ bondMark R V W b ∧ bondMark R V W b ≤ 1 := hc.cutoffFactor_nonneg_le_one (norm_nonneg _)
    split_ifs
    · exact ⟨sub_nonneg.mpr hb.2, sub_le_self _ hb.1⟩
    · exact hb
  exact ⟨Finset.prod_nonneg fun b _ => (h b).1, Finset.prod_le_one₀ (fun b _ => (h b).1) fun b _ => (h b).2⟩
theorem StepSetup.markProduct_nonneg_of_cutoff (hcut : IsCutoff R.ballRadius R.barrierFn) (C : Finset (TorusSite n))
    (V : TorusField n) (W : TorusField (n * R.params.side)) (bad : Finset (TorusBond (n * R.params.side))) :
    0 ≤ markProduct R C V W bad := (ClusterExpansionOfAStep.prod_marks_bounds R hcut V W (markedBonds R C) bad).1
theorem StepSetup.bondKernelProduct_nonneg (V : TorusField n) (W : TorusField (n * R.params.side))
    (b : BaseChoice R.params.side n) : 0 ≤ ∏ c : (stepBlockFrame R.params.side n).Cell × Fin 4,
      bondKernel R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 W)
        (readAtLevel (stepBlockFrame R.params.side n) 1 V) b c :=
  Finset.prod_nonneg fun _ _ => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
theorem StepSetup.stepWeight_nonneg_of_labelWeight_nonneg (hcut : IsCutoff R.ballRadius R.barrierFn)
    (C : Finset (TorusSite n)) (V : TorusField n) {W : TorusField (n * R.params.side)}
    {Yt : Finset (TorusSite (n * R.params.side))} {ωt : Yt → R.labels.Ω}
    (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n)
    (hlabel : 0 ≤ R.labelWeight (n * R.params.side) W Yt ωt) : 0 ≤ stepWeight R C V W Yt ωt bad b :=
  mul_nonneg (mul_nonneg (mul_nonneg hlabel
    (ClusterExpansionOfAStep.SmoothOffHull.baseLaw_nonneg_of_field (R := R) W b))
    (R.bondKernelProduct_nonneg V W b)) (R.markProduct_nonneg_of_cutoff hcut C V W bad)
open Classical in
def coarseStateMass (C : Finset (TorusSite n)) (V : TorusField n) (q : CoarseState R n) : ENNReal :=
  ∑ bad ∈ (markedBonds R C).powerset, ∑ Yt : Finset (TorusSite (n * R.params.side)),
    ∑ b : BaseChoice R.params.side n, ∫⁻ W, ∫⁻ ν : q.unlabelled Yt → R.labels.Ω,
      (if IsHullState R.params R.range (q.fieldWithStoredLinks W) Yt ∧
          coarseStateOf R C (q.fieldWithStoredLinks W) Yt (q.fillLabels Yt ν) bad b = q then
        ENNReal.ofReal (stepWeight R C V (q.fieldWithStoredLinks W) Yt (q.fillLabels Yt ν) bad b) else 0)
      ∂(Measure.pi fun _ => R.labels.μ) ∂(fieldHaar (n * R.params.side))
def coarseStateWeight (C : Finset (TorusSite n)) (V : TorusField n) (q : CoarseState R n) : ℝ :=
  (coarseStateMass R C V q).toReal
end YangMills.Construction.StepSettings

namespace YangMills.Construction.StepSettings
def StepSetup.IsStep (R : StepSetup) : Prop :=
  R.HasExpansions ∧ R.coupling ≤ 1.01 * R.nextCoupling ∧ R.range ≤ R.nextRange + 1
end YangMills.Construction.StepSettings
