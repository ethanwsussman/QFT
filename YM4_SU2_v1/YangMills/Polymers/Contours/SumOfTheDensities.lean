import YangMills.Polymers.Contours.ConvexityOfASetting
import YangMills.Polymers.Contours.MarkedIntegralsOfAStep
import YangMills.Polymers.Contours.BallsAndBlocksOfATorusForm
noncomputable section
open scoped Quaternion
namespace YangMills.Construction
open MeasureTheory TorusFields TorusLumps RenormalizationStepParameters

abbrev RenormalizationStepParameters.AtSmallRateAndLargeCoupling
    (P : ParameterAssignment → StepSettings.StepSetup → Prop) : Prop :=
  AtSmallStepRate fun T => ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSettings.StepSetup, R.OnParameters T y → P T R

namespace StepSettings
namespace StepSetup.OnParameters
variable {R : StepSetup} {T : RenormalizationStepParameters.ParameterAssignment} {y : ℝ}
theorem coupling_eq (h : R.OnParameters T y) : R.params.coupling = T.coupling :=
  congrArg TorusLumps.StepParameters.coupling h.params_eq
theorem E_eq (h : R.OnParameters T y) : R.params.E = T.E := congrArg TorusLumps.StepParameters.E h.params_eq
theorem rt_eq (h : R.OnParameters T y) : R.params.rt = T.rt := congrArg TorusLumps.StepParameters.rt h.params_eq
theorem n₀_eq (h : R.OnParameters T y) : R.params.n₀ = T.n₀ := congrArg TorusLumps.StepParameters.n₀ h.params_eq
theorem chainConstants (h : R.OnParameters T y) (hT : T.Admissible) :
    ColdChain.ColdChainConstants R.params.coupling T.δ₁ R.params.side T.lam R.anchorRadius T.σA T.cg T.N := by
  rw [h.params_eq, h.anchorRadius_eq]; exact hT.chain
end StepSetup.OnParameters

theorem StepSetup.chartRadius_bounds {R : StepSetup} {T : ParameterAssignment} {y : ℝ}
    (hT : T.Admissible) (hp : R.params = T.stepParameters y) (ha : R.anchorRadius = T.ρA) :
    0 ≤ R.anchorRadius ∧ R.anchorRadius + R.ballRadius ≤ 3 / 2 := by
  rw [ha, StepSetup.ballRadius, hp]; change 0 ≤ T.ρA ∧ T.ρA + T.threshold / 64 ≤ 3 / 2
  exact ⟨hT.chain.2.2.2.1.le, by linarith [hT.chain.2.2.2.2.1, hT.σ_one]⟩

def ColdChartSettingIsAdmissible : Prop := ∀ T : ParameterAssignment, T.Admissible →
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n →
    ∀ V : TorusFields.TorusField n, TorusFields.IsCold (9 / 8 * T.threshold) V → (coldChartSetting R V).IsAdmissible

def ColdChartSettingIsCold : Prop := ∀ T : ParameterAssignment, T.Admissible →
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → ∀ (n : ℕ) [NeZero n], T.n₀ ≤
    n → ∀ V : TorusField n, IsCold (9 / 8 * T.threshold) V → ∀ η : FreeCoords (coldChartSetting R V).free,
    (coldChartSetting R V).InBalls η → IsCold (T.threshold / 4) ((coldChartSetting R V).field η)

open BlockAverages LumpContours
def StepSetup.MarkedIntegralStable (R : StepSetup) (ch : ℝ) : Prop := ∀ n [NeZero n], R.params.n₀ ≤
    n → ∀ V : TorusField n, IsCold (9 / 8 * R.params.threshold) V → ∀ (A : Finset (TorusSite n))
    (Y : TorusSite n), 0 < R.markedIntegral A V ∧ (1 - Real.exp (-(7 * ch * R.coupling))) *
    R.markedIntegral A V ≤ R.markedIntegral (insert Y A) V ∧ R.markedIntegral (insert Y A) V ≤ R.markedIntegral A V
def StepSetup.DensitiesLocal (R : StepSetup) (ch : ℝ) : Prop :=
  ∀ n n' [NeZero n] [NeZero n'], R.params.n₀ ≤ n → R.params.n₀ ≤ n' → ∀ (V : TorusField n) (V' : TorusField n')
    (Y : TorusSite n) (Y' : TorusSite n') (m : ℕ), 16 * R.frameReach ≤ m → 2 * m + 2 < n → 2 * m + 2 < n' →
    IsCold (9 / 8 * R.params.threshold) V → IsCold (9 / 8 * R.params.threshold) V' → FieldsAgreeNear V V' Y Y' m →
    |R.blockDensity n Y V - R.blockDensity n' Y' V'| ≤ Real.exp (-(ch * R.coupling) - R.params.rt * m / 2 ^ 8)
def StepSetup.MarkedIntegralInvariant (R : StepSetup) : Prop := ∀ n [NeZero n], R.params.n₀ ≤
    n → ∀ (V : TorusField n) (A : Finset (TorusSite n)), IsCold (9 / 8 * R.params.threshold) V →
    (∀ g : TorusSite n → UnitQuaternion, R.markedIntegral A (gaugeTransform g V) = R.markedIntegral A V) ∧
    ∀ u : TorusSite n, R.markedIntegral A (TorusFields.translate u V) = R.markedIntegral (A.image (· + u)) V
def StepSetup.LogMarkedIntegralSmooth (R : StepSetup) (C : ℝ) : Prop := ∀ n [NeZero n], R.params.n₀ ≤
    n → ∀ (A : Finset (TorusSite n)) (V : TorusField n) (k : ℕ) (c : Fin k → TorusBond n)
    (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ), IsCold (9 / 8 * R.params.threshold) (perturb c X τ V) →
    ContDiffAt ℝ 40 (fun τ' => Real.log (R.markedIntegral A (perturb c X τ' V))) τ ∧ (k ≤ 3 → AreUnitVectors X →
    ‖iteratedFDeriv ℝ 40 (fun τ' => Real.log (R.markedIntegral A (perturb c X τ' V))) τ‖ ≤ R.coupling ^ C)

open ColdStepAtMirrorFrames StepCosts
def DensitySumNearComponentsBoundAt (T : ParameterAssignment) (R : StepSetup) (CE : ℝ) : Prop :=
    ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ (s : ChartSetting R n) (c : SettingCore R n), s.IsAdmissible →
      s.IsCoreOf c → ∀ 𝒦 ⊆ s.storedComponents c, 0 < s.localIntegral (blocksNear R.params.side R.range (𝒦.biUnion id)) ∧
        |∑ Y ∈ blocksNear R.params.side R.range (𝒦.biUnion id), s.blockActivity T.lam Y -
            Real.log (s.localIntegral (blocksNear R.params.side R.range (𝒦.biUnion id)))| ≤
          CE * (R.range : ℝ) ^ 4 * Real.log R.coupling * ((blocksNear R.params.side R.range (𝒦.biUnion id)).card : ℝ)
def DensitySumNearComponentsBound : Prop := AtSmallStepRate fun T => ∃ CE y₀ : ℝ, 0 <
    CE ∧ ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → DensitySumNearComponentsBoundAt T R CE
def totalDensityPieceBound : Prop := ∀ T : ParameterAssignment, T.Admissible →
    ∃ C y₀ : ℝ, 0 < C ∧ ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y →
    ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ s : ChartSetting R n, s.IsAdmissible → s.IsPotentialPiece s.totalDensity C
def farBlockDensityVariationBound : Prop :=
  ∀ T : ParameterAssignment, T.Admissible → ∃ CE y₀ : ℝ, 0 < CE ∧ ∀ y : ℝ, y₀ ≤ y →
    ∀ R : StepSetup, R.OnParameters T y → ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ s : ChartSetting R n, s.IsAdmissible →
      ∀ (N : Finset (TorusSite n)) (ζ : s.freeNear N → EuclideanSpace ℝ (Fin 3)), s.InBalls (s.extendByZero N ζ) →
        |∑ Y ∈ Finset.univ \ N, (s.blockDensity (s.field (s.extendByZero N ζ)) Y - s.blockDensity (s.field 0) Y)| +
          |∑ Y ∈ Finset.univ \ N, (s.logJacobian (s.field (s.extendByZero N ζ)) (s.extendByZero N ζ) Y -
            s.logJacobian (s.field 0) 0 Y)| ≤ CE * (R.range : ℝ) ^ 4 * Real.log R.coupling * (N.card : ℝ)

variable {R : StepSetup} {n n' : ℕ}
theorem ChartSetting.norm_frame_perturbed_le (s : ChartSetting R n) (hρ : 0 ≤ R.anchorRadius)
    {η : FreeCoords s.free} (hη : s.InBalls η) (b : s.free) : ‖s.frame b.1 +
    toImaginary (η b)‖ ≤ R.anchorRadius + R.ballRadius := (norm_add_le _ _).trans
    (add_le_add (StepCosts.frameCoord_norm_le R.params hρ R.depth R.frameReach s.coarse b.1) (hη b))

def ChartSetting.AwayFromCore [NeZero n] (s : ChartSetting R n) (c : SettingCore R n) (Y : TorusSite n) : Prop :=
  ∀ Z ∈ s.storedBlockSet c, R.range < 8 * (R.params.side * TorusFields.supDist Y Z)
def ChartSetting.costSum [NeZero n] (s : ChartSetting R n) (η : FreeCoords s.free) : ℝ :=
  ∑ Y : TorusSite n, blockCost R.params R.depth (s.field η) s.coarse s.bases Y
def ChartSetting.HasFrameSlope [NeZero n] (s : ChartSetting R n) : Prop :=
  ∀ (K : SettingCore R n) (Y : TorusSite n), s.IsCoreOf K → s.AwayFromCore K Y →
    ∀ (b : s.free) (X : EuclideanSpace ℝ (Fin 3)), ‖X‖ = 1 →
      (16 * R.params.side : ℝ) * supDist (bondBlock (R := R) b.1) Y ≤ R.range →
      R.coupling * |fderiv ℝ s.totalCost 0 (Pi.single b X)| ≤ 1
structure ChartSetting.HasCostDecay [NeZero n] (s : ChartSetting R n) (lam C : ℝ) : Prop
    extends s.DecayBounds s.costSum (lam / 2) (lam / 16) C where
  frameSlope : s.HasFrameSlope
abbrev ChartSetting.mass [NeZero n] (s : ChartSetting R n) : ℝ := ∫ η, s.cutoffProduct η * Real.exp (-s.potential η)

open scoped Classical
-- Pieces
variable [NeZero n] (s : ChartSetting R n) (c : SettingCore R n)
/-- Both free and attached pieces are unions of stored components. Inside the
core they also contain every neighbouring core block of a selected block. -/
def ChartSetting.IsPiece (K : Finset (TorusSite (n * R.params.side))) : Prop := (∃ P ⊆ s.storedComponents c,
    P.biUnion id = K) ∧ ∀ u ∈ K, parentBlock R.params.side u ∈ c.core → ∀ v, parentBlock R.params.side v ∈
    c.core → TorusFields.supDist (parentBlock R.params.side u) (parentBlock R.params.side v) ≤ R.nextRange → v ∈ K
def ChartSetting.lumpsInPiece (K : Finset (TorusSite (n * R.params.side))) :
    Finset (Finset (TorusSite (n * R.params.side))) := (torusHotLumps R.params s.fine).filter (· ⊆ K)
def ChartSetting.coarseLumpsInPiece (K : Finset (TorusSite (n * R.params.side))) : Finset (Finset (TorusSite n)) :=
  (torusHotLumps R.params s.coarse).filter fun l => l ⊆ c.core ∧ sitesInBlocks R.params.side l ⊆ K
def ChartSetting.energyNear (N : Finset (TorusSite n)) (η : FreeCoords s.free) : ℝ :=
  ∑ Y ∈ N, s.blockCostAt Y (s.extendByZero N fun b => η b.1) +
    ∑ Y ∈ Finset.univ \ N, (s.blockCostAt Y (s.extendByZero N fun b => η b.1) - s.blockCostAt Y 0)
end StepSettings

open StepSettings StepCosts
def StepGas.ColdGasBounds : Prop := AtSmallRateAndLargeCoupling fun T R => R.IsSymmetricWeight →
    R.MarkedIntegralStable T.gasRate ∧ R.DensitiesLocal T.gasRate ∧ ∀ (n : ℕ) [NeZero n], T.n₀ ≤
    n → ∀ V : TorusField n, IsCold (9 / 8 * T.threshold) V → R.markedIntegral Finset.univ V = coldImageIntegral R V
def StepInvariance.MarkedIntegralInvariance : Prop :=
  AtSmallRateAndLargeCoupling fun T R => R.IsSymmetricWeight → R.MarkedIntegralInvariant

open BlockAverages LumpContours ColdStepAtMirrorFrames StepMarks in
def StepEnergy.EnergyNearPieceAt (R : StepSetup) (cE : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n] (s : ChartSetting R n) (st : SettingCore R n) (K : Finset (TorusSite (n * R.params.side)))
    (η : FreeCoords s.free), R.params.n₀ ≤ n → s.IsAdmissible → s.IsCoreOf st → s.IsPiece st K → s.InBalls η →
    (∀ b ∈ st.badBonds, b.1 ∈ K → b ∈ chartBonds R.params.side n ∧ 5 * R.ballRadius / 8 ≤
        ‖(frameDeviation R.params R.anchorRadius R.depth R.frameReach s.coarse s.fine b : ℍ[ℝ])‖) →
    R.coupling * (∑ Y ∈ blocksNear R.params.side R.range K,
          levelShare R.params.coupling R.params.side (R.depth + 1) s.region Y s.coarse +
        6 * R.params.κ * R.params.threshold ^ 2 * ((s.coarseLumpsInPiece st K).card : ℝ) +
        R.params.κ / 4 * R.params.threshold ^ 2 * ((s.lumpsInPiece K).card : ℝ) +
        cE * ((badBlocksOff R.params.side st.badBonds st.core K).card : ℝ)) -
      ((blocksNear R.params.side R.range K).card : ℝ) ≤
    R.coupling * (s.energyNear (blocksNear R.params.side R.range K) η +
      R.params.κ * R.params.threshold ^ 2 * ((s.lumpsInPiece K).card : ℝ))

def StepLocality.DensityLocality : Prop :=
  AtSmallRateAndLargeCoupling fun T R => ∀ (n n' : ℕ) [NeZero n] [NeZero n'], T.n₀ ≤ n → T.n₀ ≤ n' →
    ∀ (s : ChartSetting R n) (s' : ChartSetting R n') (Y : TorusSite n) (Y' : TorusSite n') (m : ℕ),
      s.IsAdmissible → s'.IsAdmissible → ((R.range : ℝ) / (4 * R.params.side) ≤ m → SettingsAgreeNear s s' Y Y' m →
        |s.blockActivity T.lam Y - s'.blockActivity T.lam Y'| ≤ Real.exp (-(T.rt * m / 2 ^ 5))) ∧
      (16 * R.frameReach ≤ m → SettingsAgreeAwayFromFrames s s' Y Y' m →
        |s.blockActivity T.lam Y - s'.blockActivity T.lam Y'| ≤ Real.exp (-(T.rt * ((m : ℝ) - R.frameReach) / 2 ^ 5)) ∧
        Real.exp (-(T.rt * ((m : ℝ) - R.frameReach) / 2 ^ 5)) ≤ Real.exp (-(15 / 16 * T.rt * m / 2 ^ 5)))

namespace ClusterExpansionOfAStep
def ContourMeanAtColdField : Prop := ∀ T : ParameterAssignment, T.Admissible → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤
    y → ∀ R : StepSetup, R.OnParameters T y → ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ V : TorusField n, IsCold
    (9 / 8 * T.threshold) V → ∀ η : FreeCoords (coldChartSetting R V).free, (coldChartSetting R V).InBalls η →
    ∀ c : TorusBond n, 1 / 2 ≤ meanNorm R.params ((coldChartSetting R V).field η) (coldChartSetting R V).bases c
def HotFactorization : Prop := AtSmallRateAndLargeCoupling fun T R => R.IsSymmetricWeight → IsSmallDensity R.params
    (Real.exp (-(T.gasRate * R.coupling / 2))) R.blockDensity ∧ ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ V : TorusField n,
    IsCold T.threshold V → 0 < coldImageIntegral R V ∧ 0 < kernelImage R.params R.coupling R.functional n V ∧ Real.log
    (kernelImage R.params R.coupling R.functional n V) = Real.log (coldImageIntegral R V) + ∑ Y, R.blockDensity n Y V
def LogMarkedIntegralDerivativesBounded : Prop := AtSmallStepRate fun T => ∃ C y₀ : ℝ, 0 ≤
    C ∧ ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → R.IsSymmetricWeight → R.LogMarkedIntegralSmooth C

def NearPotentialLeEnergyAt (T : ParameterAssignment) (R : StepSetup) (CE : ℝ) : Prop :=
    ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ (s : ChartSetting R n) (c : SettingCore R n), s.IsAdmissible → s.IsCoreOf c →
      ∀ 𝒦 ⊆ s.storedComponents c, ∀ Yk : Finset (TorusSite (n * R.params.side)), Yk ⊆ s.support → Yk ⊆ 𝒦.biUnion id →
        (∀ z ∈ s.support \ Yk, ∀ y ∈ sitesInBlocks R.params.side (blocksNear R.params.side R.range (𝒦.biUnion id)),
          (R.range : ℝ) / 4 ≤ supDist y z) →
        ∀ η : FreeCoords s.free, s.InBalls η →
          -(s.localPotential (blocksNear R.params.side R.range (𝒦.biUnion id)) fun b => η b.1) ≤
            -(R.coupling * s.energyNear (blocksNear R.params.side R.range (𝒦.biUnion id)) η) +
              ∑ z ∈ nearSites R.range Yk, R.siteDensity (n * R.params.side) z (s.field 0) s.support s.labelling +
              CE * (R.range : ℝ) ^ 4 * Real.log R.coupling *
                ((blocksNear R.params.side R.range (𝒦.biUnion id)).card : ℝ)
def NearPotentialLeEnergy : Prop := ∀ T : ParameterAssignment, T.Admissible → ∃ CE y₀ : ℝ, 0 < CE ∧ ∀ y : ℝ, y₀ ≤ y →
    ∀ R : StepSetup, R.OnParameters T y → NearPotentialLeEnergyAt T R CE

def LogJacobianBound : Prop := ∀ T : ParameterAssignment, T.Admissible → ∃ C y₀ : ℝ, 0 < C ∧ ∀ (y : ℝ) (R : StepSetup),
    R.params = T.stepParameters y → R.anchorRadius = T.ρA →
    y₀ ≤ R.coupling → ∀ (n : ℕ) [NeZero n] (s : ChartSetting R n) (Y : TorusSite n) (η : FreeCoords s.free),
      s.InBalls η → |s.logJacobianAt Y η| ≤ C * Real.log R.coupling

def LogJacobianIsPotentialPiece : Prop := ∀ T : ParameterAssignment, T.Admissible → ∃ C y₀ : ℝ, 0 < C ∧ ∀ y : ℝ,
    y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ s : ChartSetting R n,
    s.IsAdmissible → s.IsPotentialPiece (fun η => ∑ Y : TorusSite n, s.logJacobian (s.field η) η Y) C
def LevelShareBounded : Prop := ∀ T : ParameterAssignment, T.Admissible → ∃ A : ℝ, 0 < A ∧ ∀ (y : ℝ) (R : StepSetup),
    T.floorMin ≤ y → R.params = T.stepParameters y → ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ s : ChartSetting R n,
    s.IsAdmissible → ∀ Y : TorusSite n, 0 ≤ levelShare R.params.coupling R.params.side (R.depth +
    1) s.region Y s.coarse ∧ levelShare R.params.coupling R.params.side (R.depth + 1) s.region Y s.coarse ≤ A
def ActivityNearLevelShare : Prop :=
  AtSmallStepRate fun T =>
    ∃ C y₀ : ℝ, 0 < C ∧ ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y →
      ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ s : ChartSetting R n, s.IsAdmissible →
        (∀ (c : SettingCore R n) (Y : TorusSite n), s.IsCoreOf c → s.AwayFromCore c Y → |s.blockActivity T.lam Y +
              R.coupling * levelShare R.params.coupling R.params.side (R.depth + 1) s.region Y s.coarse| ≤
            C * Real.log R.coupling ∧
          ∀ X : Finset s.free, s.freeBondsOf Y ⊆ X → |(s.restrictedSplit T.lam X).activity T.lam Y +
                R.coupling * levelShare R.params.coupling R.params.side (R.depth + 1) s.region Y s.coarse| ≤
              C * Real.log R.coupling) ∧
        (s.IsCoreOf ⟨∅, ∅⟩ → s.coarse = trivialField n → s.support = ∅ →
          ∀ Y : TorusSite n, |s.blockActivity T.lam Y| ≤ C * Real.log R.coupling)

structure PairedSettings {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n']
    (sa sb : ChartSetting R n) (sa' sb' : ChartSetting R n') (H : Finset (Fin 4 → ℤ))
    (Y : TorusSite n) (Y' : TorusSite n') (d m : ℕ) : Prop where
  agree_away : ∀ (y : TorusSite n) (k : ℕ), (∀ h ∈ H, k + 2 ≤ supDist y (Y + siteOfInt h)) →
    SettingsAgreeNear sa sb y y k
  agree_away' : ∀ (y : TorusSite n') (k : ℕ), (∀ h ∈ H, k + 2 ≤ supDist y (Y' + siteOfInt h)) →
    SettingsAgreeNear sa' sb' y y k
  left_agree_near : ∀ h ∈ H, ∀ g, OffsetInBox (d - 1) g →
    SettingsAgreeNear sa sa' (Y + siteOfInt (h + g)) (Y' + siteOfInt (h + g)) m
  right_agree_near : ∀ h ∈ H, ∀ g, OffsetInBox (d - 1) g →
    SettingsAgreeNear sb sb' (Y + siteOfInt (h + g)) (Y' + siteOfInt (h + g)) m
  offsets_injective : ∀ h ∈ H, ∀ h₂ ∈ H, ∀ g g₂, OffsetInBox (d - 1) g → OffsetInBox (d - 1) g₂ →
    (Y + siteOfInt (h + g) = Y + siteOfInt (h₂ + g₂) ↔ h + g = h₂ + g₂)
  offsets_injective' : ∀ h ∈ H, ∀ h₂ ∈ H, ∀ g g₂, OffsetInBox (d - 1) g → OffsetInBox (d - 1) g₂ →
    (Y' + siteOfInt (h + g) = Y' + siteOfInt (h₂ + g₂) ↔ h + g = h₂ + g₂)
def LogMassRatiosClose : Prop := AtSmallRateAndLargeCoupling fun T R => ∀ (n n' : ℕ) [NeZero n] [NeZero n'],
    T.n₀ ≤ n → T.n₀ ≤ n' → ∀ (sa sb : ChartSetting R n) (sa' sb' : ChartSetting R n')
      (H : Finset (Fin 4 → ℤ)) (Y : TorusSite n) (Y' : TorusSite n') (d m : ℕ),
      sa.IsAdmissible → sb.IsAdmissible → sa'.IsAdmissible → sb'.IsAdmissible → H.Nonempty → 2 ≤ d →
      (R.range : ℝ) / (4 * R.params.side) ≤ (d : ℝ) - 2 → (R.range : ℝ) / (4 * R.params.side) ≤ m →
      PairedSettings sa sb sa' sb' H Y Y' d m →
      |(Real.log sb.mass - Real.log sa.mass) - (Real.log sb'.mass - Real.log sa'.mass)| ≤
        (H.card : ℝ) * (2 * (d : ℝ) + 1) ^ 4 * (2 * Real.exp (-(T.rt / 2 ^ 5 * m))) +
          2 * (H.card : ℝ) * (Real.exp (2 * (T.rt / 2 ^ 5)) * Real.exp (-(3 / 4 * (T.rt / 2 ^ 5) * d)) *
            (2 / (1 - Real.exp (-(T.rt / 2 ^ 5 / 16)))) ^ 4)

def GainMeanLogBound : Prop :=
  AtSmallStepRate fun T =>
    ∃ C y₀ : ℝ, 0 < C ∧ ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y →
      ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ s : ChartSetting R n, s.IsAdmissible →
        ∀ (c : SettingCore R n) (Y : TorusSite n), s.IsCoreOf c → s.AwayFromCore c Y →
          ∀ X : Finset s.free, s.freeBondsOf Y ⊆ X → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
            |weightedMean ((s.restrictedSplit T.lam X).interpolatedDensity T.lam τ)
              (fun η => (s.restrictedSplit T.lam X).interaction Y η - gaussianPart T.lam Y η)| ≤ C * Real.log R.coupling

def FrameCostAt (R : StepSetup) : Prop :=
  ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n → ∀ s : ChartSetting R n, s.IsAdmissible →
    ∀ (K : SettingCore R n) (Y : TorusSite n), s.IsCoreOf K → s.AwayFromCore K Y → R.coupling *
        |s.blockCostAt Y 0 - levelShare R.params.coupling R.params.side (R.depth + 1) s.region Y s.coarse| ≤ 1
def EnergyAndFrameBounds : Prop := ∀ T : ParameterAssignment, T.Admissible → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
    ∀ R : StepSetup, R.OnParameters T y → StepEnergy.EnergyNearPieceAt R T.cE ∧ FrameCostAt R

def DensitySplitRegular : Prop := AtSmallRateAndLargeCoupling fun T R => ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n →
    ∀ s : ChartSetting R n, s.IsAdmissible → s.densitySplit.IsRegular

def LogIntegralEqSumActivity : Prop :=
  AtSmallRateAndLargeCoupling fun T R => ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ s : ChartSetting R n, s.IsAdmissible →
      Real.log (∫ η, s.cutoffProduct η * Real.exp (-s.potential η)) = ∑ Y : TorusSite n, s.blockActivity T.lam Y

theorem logIntegralEqSumActivity (hsum : SumActivitiesEqLogIntegral)
    (hreg : DensitySplitRegular) : LogIntegralEqSumActivity := by
  obtain ⟨rt₀, hrt₀, h⟩ := hreg; refine ⟨rt₀, hrt₀, fun T hT hrt => ?_⟩
  obtain ⟨y₁, h1⟩ := h T hT hrt; refine ⟨max y₁ 1, fun y hy R hR n _ hn s hs => ?_⟩
  obtain ⟨hy1, hy2⟩ := max_le_iff.mp hy; have hx : 0 < R.coupling := by linarith [hR.le_coupling]
  have hpos : 0 < R.ballRadius := hR.step_ballRadius_eq.symm ▸ hT.ballRadius_pos
  exact hsum R n s.free s.densitySplit T.lam hx hT.chain.2.2.1 hpos (hR.cutoff_at_ball hT) (h1 y hy1 R hR n hn s hs)

def CostHessianFloor : Prop := AtSmallStepRate fun T => ∃ C y₀ : ℝ, 0 < C ∧ ∀ y : ℝ, y₀ ≤
    y → ∀ R : StepSetup, R.OnParameters T y → ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n →
    ∀ s : ChartSetting R n, s.IsAdmissible → s.HasCostDecay T.lam C

open StepLocality in
theorem logMassRatiosClose_of_locality (hLoc : DensityLocality) (hSum : LogIntegralEqSumActivity) :
    LogMassRatiosClose := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hLoc hSum) ?_; rintro T hT ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
  refine ⟨max y₁ y₂, fun y hy R hR n n' _ _ hn hn' sa sb sa' sb' H Y Y' d m ha hb ha' hb' hH hd hdr hmr hP => ?_⟩
  obtain ⟨hyy₁, hyy₂⟩ := max_le_iff.mp hy
  have hc : 0 < T.rt / 2 ^ 5 := div_pos hT.rt_pos (by norm_num)
  have L := hy₁ y hyy₁ R hR; have S := hy₂ y hyy₂ R hR
  have ha1 := S n hn sa ha; have hb1 := S n hn sb hb
  have ha2 := S n' hn' sa' ha'; have hb2 := S n' hn' sb' hb'
  have hfar : ∀ (p : ℕ) [NeZero p] (s₁ s₂ : ChartSetting R p) (Z : TorusSite p), T.n₀ ≤ p → s₁.IsAdmissible →
      s₂.IsAdmissible → (∀ (z : TorusSite p) (k : ℕ), (∀ h ∈ H, k + 2 ≤ supDist z (Z + siteOfInt h)) →
        SettingsAgreeNear s₁ s₂ z z k) →
      ∀ (z : TorusSite p) (D : ℕ), d ≤ D → (∀ h ∈ H, D ≤ supDist z (Z + siteOfInt h)) →
        |s₂.blockActivity T.lam z - s₁.blockActivity T.lam z| ≤ Real.exp (-(T.rt / 2 ^ 5 * ((D : ℝ) - 2))) := by
    intro p _ s₁ s₂ Z hp hs₁ hs₂ hfa z D hD' hall; have hD2 : 2 ≤ D := hd.trans hD'
    have hcast : ((D - 2 : ℕ) : ℝ) = (D : ℝ) - 2 := by simp [Nat.cast_sub hD2]
    have hag := hfa z (D - 2) fun h hh => (Nat.sub_add_cancel hD2).trans_le (hall h hh)
    have hge : (R.range : ℝ) / (4 * R.params.side) ≤ ((D - 2 : ℕ) : ℝ) := by
      rw [hcast]; exact hdr.trans (sub_le_sub (Nat.cast_le.mpr hD') le_rfl)
    rw [abs_sub_comm]
    simpa only [hcast, div_mul_eq_mul_div] using (L p p hp hp s₁ s₂ z z (D - 2) hs₁ hs₂).1 hge hag
  have hnear (h) (hh : h ∈ H) (g) (hg : OffsetInBox (d - 1) g) :
      |(sb.blockActivity T.lam (Y + siteOfInt (h + g)) - sa.blockActivity T.lam (Y + siteOfInt (h + g))) -
        (sb'.blockActivity T.lam (Y' + siteOfInt (h + g)) - sa'.blockActivity T.lam (Y' + siteOfInt (h + g)))| ≤
      2 * Real.exp (-(T.rt / 2 ^ 5 * m)) := by
    have e1 := (L n n' hn hn' sa sa' _ _ m ha ha').1 hmr (hP.left_agree_near h hh g hg)
    have e2 := (L n n' hn hn' sb sb' _ _ m hb hb').1 hmr (hP.right_agree_near h hh g hg)
    rw [sub_sub_sub_comm, two_mul, div_mul_eq_mul_div]; exact (abs_sub _ _).trans (add_le_add e2 e1)
  have key := TorusSums.twoTorusSumsBound n n' (fun z => sb.blockActivity T.lam z - sa.blockActivity T.lam z)
    (fun z => sb'.blockActivity T.lam z - sa'.blockActivity T.lam z) H Y Y' d (T.rt / 2 ^ 5)
    (2 * Real.exp (-(T.rt / 2 ^ 5 * m))) 1 hc (by positivity) zero_le_one (by omega) hH hP.offsets_injective
    hP.offsets_injective'
    (by simpa only [one_mul] using hfar n sa sb Y hn ha hb hP.agree_away)
    (by simpa only [one_mul] using hfar n' sa' sb' Y' hn' ha' hb' hP.agree_away') hnear
  simp only [one_mul] at key
  rwa [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← ha1, ← hb1, ← ha2, ← hb2] at key
end ClusterExpansionOfAStep
end YangMills.Construction
end
