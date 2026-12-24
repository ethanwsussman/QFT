import YangMills.Response.Observables.MeansOfTheSmoothMoves
import YangMills.Response.Bounds.MeanInTheLaw
import YangMills.Polymers.Contours.HaarOfFieldsIsKept
import YangMills.Response.Observables.ScoredPriceReturnsProof
import YangMills.Response.Observables.TwoGroundsAtOscillationsProof
import YangMills.Response.Contours.ColdIntegralIsTheMarkedIntegralOfAllBlocksProof
import YangMills.Response.Observables.SubtractingACurvatureFamily
import YangMills.Response.Bounds.NumbersOfFamilies
noncomputable section
namespace YangMills.Construction.WeightedResponses
open MeasureTheory
open StepSettings StepGas TorusFields TorusLumps StepCosts MarkedIntegrals BlockAverages
open scoped Classical
def kernelProduct (ℓ : TorusLumps.StepParameters) (x : ℝ) {n : ℕ} [NeZero n] (W : TorusField (n * ℓ.side))
    (V : TorusField n) (b : BaseChoice ℓ.side n) : ℝ := ∏ c : (stepBlockFrame ℓ.side n).Cell × Fin 4,
    bondKernel ℓ x (readAtLevel (stepBlockFrame ℓ.side n) 0 W) (readAtLevel (stepBlockFrame ℓ.side n) 1 V) b c
def centreBases (L n : ℕ) : BaseChoice L n := fun y => cellCentre (F := stepBlockFrame L n) 0 y
def emptyLabeling (R : StepSetup) {m : ℕ} : (↥(∅ : Finset (TorusSite m))) → R.labels.Ω :=
  fun z => absurd z.2 (Finset.notMem_empty _)
variable (R : StepSetup) {n : ℕ} [NeZero n]
abbrev fieldLabelMeasure (n : ℕ) [NeZero n] (Yt : Finset (TorusSite (n * R.params.side))) : Measure (TorusField
    (n * R.params.side) × (Yt → R.labels.Ω)) := (fieldHaar (n * R.params.side)).prod (Measure.pi fun _ => R.labels.μ)
def hullBaseDensity (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n)
    (p : TorusField (n * R.params.side) × (Yt → R.labels.Ω)) : ℝ :=
  if IsHullState R.params R.range p.1 Yt then R.labelWeight (n * R.params.side) p.1 Yt p.2 * baseLaw p.1 b else 0
abbrev ConfigFunction (R : StepSetup) (n : ℕ) : Type := (Yt : Finset (TorusSite (n * R.params.side))) →
    BaseChoice R.params.side n → TorusField (n * R.params.side) × (Yt → R.labels.Ω) → ℝ
def coldIntegrand (V : TorusField n) (f : ConfigFunction R n) (Yt : Finset (TorusSite (n * R.params.side)))
    (b : BaseChoice R.params.side n) (p : TorusField (n * R.params.side) × (Yt → R.labels.Ω)) : ℝ :=
  f Yt b p * (hullBaseDensity R Yt b p * kernelProduct R.params R.coupling p.1 V b)
def coldWeightedIntegral (V : TorusField n) (f : ConfigFunction R n) : ℝ := ∑ Yt : Finset (TorusSite
    (n * R.params.side)), ∑ b : BaseChoice R.params.side n, ∫ p, coldIntegrand R V f Yt b p ∂fieldLabelMeasure R n Yt
def coldExpectation (V : TorusField n) (f : ConfigFunction R n) : ℝ :=
  coldWeightedIntegral R V f / coldWeightedIntegral R V fun _ _ _ => 1
def fullyMarkedExpectation (V : TorusField n) (g : TorusField (n * R.params.side) → ℝ) : ℝ :=
  (∫ W, R.avoidingPart Finset.univ W *
      (g W * averagedKernel R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 W)
        (readAtLevel (stepBlockFrame R.params.side n) 1 V)) *
      ∏ b ∈ chartBondsInBlocks R.params.side (Finset.univ : Finset (TorusSite n)), R.bondMark V W b
      ∂(fieldHaar (n * R.params.side))) /
    R.markedIntegral Finset.univ V
variable {R}
def liveCenteredResponse (A : ResponseSetup R) (y : TorusSite (n * R.params.side))
    (h : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side)))
    (Yt : Finset (TorusSite (n * R.params.side))) (p : TorusField (n * R.params.side) × (Yt → R.labels.Ω)) : ℝ :=
  if IsLiveState R.params R.coupling R.labelWeight p.1 Yt p.2 then
    centeredHullResponse A.cold A.hull (n * R.params.side) y p.1 Yt p.2 h
  else 0

def isometriesPreserveScoresStatement : Prop :=
  ∀ (R : StepSetup), R.params.Admissible → ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n → ∀ g : TorusIsometry,
    (∀ z : TorusSite (n * R.params.side),
      parentBlock R.params.side ((g.scaledLift R.params.side).mapSite z) = g.mapSite (parentBlock R.params.side z)) ∧
    ∃ e : BaseChoice R.params.side n ≃ BaseChoice R.params.side n,
      ∀ (W W' : TorusField (n * R.params.side)) (V V' : TorusField n),
      (g.scaledLift R.params.side).Transports W W' → g.Transports V V' → ∀ b : BaseChoice R.params.side n,
      baseLaw (R := R) W' (e b) * (∏ c : (stepBlockFrame R.params.side n).Cell × Fin 4,
          bondKernel R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 W')
            (readAtLevel (stepBlockFrame R.params.side n) 1 V') (e b) c) =
        baseLaw (R := R) W b * (∏ c : (stepBlockFrame R.params.side n).Cell × Fin 4,
          bondKernel R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 W)
            (readAtLevel (stepBlockFrame R.params.side n) 1 V) b c) ∧
      (baseLaw (R := R) W b ≠ 0 → ∀ Y : TorusSite n,
        blockBondScores (R := R) W' V' (e b) (g.mapSite Y) = blockBondScores (R := R) W V b Y)
end YangMills.Construction.WeightedResponses
end

namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages TorusFields TorusLumps StepCosts WeightedResponses
structure KernelProductBounds {k n : ℕ} [NeZero n] (ℓ : StepParameters) (x : ℝ)
    (W : TorusField (n * ℓ.side)) (b : BaseChoice ℓ.side n) (Vt : (Fin k → ℝ) → TorusField n)
    (P κ Q : ℝ) : Prop where
  contDiff : ContDiff ℝ 40 (fun τ => kernelProduct ℓ x W (Vt τ) b)
  pos : ∀ τ, 0 < kernelProduct ℓ x W (Vt τ) b
  jets_le : ∀ τ, ∀ i ≤ 40, ‖iteratedFDeriv ℝ i (fun τ' => kernelProduct ℓ x W (Vt τ') b) τ‖ ≤
    P ^ i * kernelProduct ℓ x W (Vt τ) b
  ratio_le : ∀ τ τ', kernelProduct ℓ x W (Vt τ) b ≤ κ * kernelProduct ℓ x W (Vt τ') b
  score : ∀ c₀ : TorusBond n, ContDiff ℝ 40 (fun τ => bondScore ℓ x W (Vt τ) b c₀) ∧
    ∀ τ, ∀ i ≤ 40, ‖iteratedFDeriv ℝ i (fun τ' => bondScore ℓ x W (Vt τ') b c₀) τ‖ ≤ Q ^ i * 2

def KernelProductAlongPerturbation : Prop := ∃ Cp : ℝ, 1 ≤ Cp ∧ ∀ (ℓ : StepParameters) (x : ℝ), ℓ.Admissible →
    1 ≤ ℓ.coupling → 1 ≤ x → ∀ (n : ℕ) [NeZero n] (W : TorusField (n * ℓ.side)) (V : TorusField n)
    (b : BaseChoice ℓ.side n) (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (S : ℝ),
    1 ≤ S → ∑ l, ‖X l‖ ≤ S → KernelProductBounds ℓ x W b (fun τ => perturb c X τ V)
    (Cp * (ℓ.coupling * x) * ((k : ℝ) + 1) ^ 2 * S) (Real.exp (2 * (ℓ.coupling * x) * k)) (Cp * S)

namespace BlockResponseIntegralInvariance
open MeasureTheory StepSettings LumpContours
variable {n : ℕ}
theorem blockResponseIntegral_isometry_invariant (hH : FieldHaar.HaarInvariantUnderSymmetries)
    (hI : WeightedResponses.isometriesPreserveScoresStatement) :
    ResponseInTheExpansion.blockResponseIntegralIsometryInvariantStatement := by
  intro R A hR hA n _ hn g y V V' hV
  have hL1 : 1 ≤ R.params.side := Nat.one_le_iff_ne_zero.mpr (NeZero.ne R.params.side)
  have hnL : R.params.n₀ ≤ n * R.params.side := hn.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hblock : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn
  obtain ⟨hparent, e, he⟩ := hI R hR.admissible n hn g
  obtain ⟨Ψ, hΨ, hc⟩ := (hH (n * R.params.side)).2 (g.scaledLift R.params.side)
  unfold blockResponseIntegral
  rw [← hΨ.integral_comp (TorusIsometry.measurableEmbedding_of_transports hΨ.measurable hc)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  show fieldBlockResponse A V' (g.mapSite y) (Ψ W) = fieldBlockResponse A V y W
  refine (Fintype.sum_equiv e _ _ fun b => ?_).symm
  obtain ⟨h1, h2⟩ := he W (Ψ W) V V' (hc W) hV b
  have mass := TorusLumps.sum_sitesInBlocks_equiv (g.scaledLift R.params.side).siteEquiv g.siteEquiv hparent y
    (fun z => responseMass R.params R.depth R.coupling R.labels R.labelWeight A.hull (n * R.params.side) z (Ψ W))
  have moved := mass.trans (Finset.sum_congr rfl fun z _ =>
    hA.bounds.mass_carried (n * R.params.side) hblock (g.scaledLift R.params.side) z W (Ψ W) (hc W))
  rw [show g.siteEquiv y = g.mapSite y from rfl] at moved
  rw [h1, moved, (hR.functional_spec (n * R.params.side) hnL).2.2.2 _ W (Ψ W) (hc W)]
  by_cases hb : baseLaw (R := R) W b = 0
  · simp [hb]
  · rw [h2 hb y]
end BlockResponseIntegralInvariance

open MeasureTheory StepSettings StepGas
def GasShiftsAreColdExpectations : Prop :=
  AtEveryControlledStep fun _ R A => R.IsSymmetricWeight → ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n →
    ∀ V : TorusField n, IsCold (9 / 8 * R.params.threshold) V →
    (∀ Yt b, Integrable (coldIntegrand R V (fun _ _ _ => 1) Yt b) (fieldLabelMeasure R n Yt)) ∧
    0 < coldWeightedIntegral R V (fun _ _ _ => 1) ∧
    (∀ (y : TorusSite (n * R.params.side)) (h : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side))),
      (∀ Yt b, Integrable (coldIntegrand R V (fun Yt _ p => liveCenteredResponse A y h Yt p) Yt b)
        (fieldLabelMeasure R n Yt)) ∧
      coldWeightedIntegral R V (fun Yt _ p => |liveCenteredResponse A y h Yt p|) ≤
        (A.responseParams.C₀ + 1) * weightNorm R.params.side R.depth h * coldWeightedIntegral R V (fun _ _ _ => 1) ∧
      gasResponseShift A (coldCaseGround R V) y h =
        coldExpectation R V (fun Yt _ p => liveCenteredResponse A y h Yt p) -
          fullyMarkedExpectation R V (fun W => liveCenteredResponse A y h ∅ (W, emptyLabeling R))) ∧
    ∀ c : TorusBond n,
      (∀ Yt b, Integrable (coldIntegrand R V (fun _ b p => bondScore R.params R.coupling p.1 V b c) Yt b)
        (fieldLabelMeasure R n Yt)) ∧
      gasBondScoreShift (coldCaseGround R V) c =
        coldExpectation R V (fun _ b p => bondScore R.params R.coupling p.1 V b c) -
          fullyMarkedExpectation R V (fun W => bondScore R.params R.coupling W V (centreBases R.params.side n) c)

def FullyMarkedExpectationsSmooth (R : StepSetup) (C : ℝ) : Prop := ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n →
    ∀ (g : TorusField n → TorusField (n * R.params.side) → ℝ) (B : ℝ), 0 ≤ B → (∀ V', Measurable (g V')) →
    (∀ (k' : ℕ) (c' : Fin k' → TorusBond n) (X' : Fin k' → imaginaryQuaternions), AreUnitVectors X' →
      ∀ (V' : TorusField n) (W : TorusField (n * R.params.side)),
      ContDiff ℝ 40 (fun τ => g (perturb c' X' τ V') W) ∧
      ∀ τ, ∀ i ≤ 40, ‖iteratedFDeriv ℝ i (fun τ' => g (perturb c' X' τ' V') W) τ‖ ≤ ((k' : ℝ) + 1) ^ i * B) →
    ∀ (V : TorusField n) (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ),
      IsCold (9 / 8 * R.params.threshold) (perturb c X τ V) → ContDiffAt ℝ 40
        (fun τ' => fullyMarkedExpectation R (perturb c X τ' V) (g (perturb c X τ' V))) τ ∧
      (k ≤ 3 → AreUnitVectors X → ‖iteratedFDeriv ℝ 40
          (fun τ' => fullyMarkedExpectation R (perturb c X τ' V) (g (perturb c X τ' V))) τ‖ ≤ R.coupling ^ C * B)
def FullyMarkedExpectationAlongPerturbation : Prop := AtSmallStepRate fun T => ∃ C y₀ : ℝ, 0 ≤ C ∧
    ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → R.IsSymmetricWeight → FullyMarkedExpectationsSmooth R C
end YangMills.Construction.ResponseInTheExpansion
namespace YangMills.Construction.WeightedResponses
open MeasureTheory
open StepSettings TorusFields TorusLumps StepGas BlockAverages RenormalizationStepParameters
theorem _root_.YangMills.Construction.StepSettings.StepSetup.OnParameters.coldChainFits {R : StepSetup}
    {T : ParameterAssignment} {y : ℝ} (h : R.OnParameters T y) (hT : T.Admissible) : R.ColdChainFits := by
  rw [StepSetup.ColdChainFits, h.params_eq, h.anchorRadius_eq]
  exact ⟨T.δ₁, T.lam, T.σA, T.cg, T.N, hT.chain, hT.σ_le, hT.σ_one⟩
theorem weightLipschitz_succ {L t m : ℕ} (hL : 0 < L) (h : PlaquetteWeight m) :
    weightLipschitz L (t + 1) h = (L : ℝ) * weightLipschitz L t h := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  unfold weightLipschitz; rw [Real.mul_iSup_of_nonneg hL'.le]
  refine congrArg _ (funext fun pp => ?_)
  have e : barycentreDist L (t + 1) pp.1.1 pp.2.1 = barycentreDist L t pp.1.1 pp.2.1 / L := by
    unfold barycentreDist; rw [pow_succ]; field_simp
  rw [e, div_div_eq_mul_div]; ring
theorem bondFrom_origin {n : ℕ} [NeZero n] (Y : TorusSite n) (i : Fin 4) :
    bondFrom Y ((0 : Fin 4 → ℤ), i) = (Y, i) := by
  have hz : (siteOfInt (0 : Fin 4 → ℤ) : TorusSite n) = 0 := funext fun _ => by simp [siteOfInt]
  simp [bondFrom, hz]
theorem bondFrom_predecessor {n : ℕ} [NeZero n] (Y : TorusSite n) (i : Fin 4) :
    bondFrom Y (-(Pi.single i 1 : Fin 4 → ℤ), i) = (Y - TorusFields.unitStep n i, i) := by
  have e : (siteOfInt (-(Pi.single i 1 : Fin 4 → ℤ)) : TorusSite n) = - TorusFields.unitStep n i := funext fun j => by
    by_cases hj : j = i <;> simp [siteOfInt, TorusFields.unitStep, hj]
  simp only [bondFrom]; rw [e, sub_eq_add_neg]
def ChartResponsesClose {S : StepSetup} (P : ResponseSetup S) {n n' : ℕ} [NeZero n] [NeZero n']
    (c : ChartSetting S n) (c' : ChartSetting S n') (Y : TorusSite n) (Y' : TorusSite n') (err : ℝ) : Prop :=
  (∀ (o : Fin 4 → ℤ), o ∈ centredCube S.params.side → ∀ (w : PlaquetteWeight (fineSide S.params.side S.depth (n * S.params.side)))
    (w' : PlaquetteWeight (fineSide S.params.side S.depth (n' * S.params.side))),
    WeightsAgreeAt S.params.side S.depth (fineSite S.params.side Y 0 o) (fineSite S.params.side Y' 0 o) w w' →
    |chartResponse P c (fineSite S.params.side Y 0 o) w - chartResponse P c' (fineSite S.params.side Y' 0 o) w'| ≤
      (1 + chartSiteScore P c (fineSite S.params.side Y 0 o)) * err * weightNorm S.params.side S.depth w) ∧
  ∀ b : (Fin 4 → ℤ) × Fin 4, IsBondAtOrigin b →
    |chartBondScore c (bondFrom Y b) - chartBondScore c' (bondFrom Y' b)| ≤ err
def ChartResponseComparisonAt (S : StepSetup) (P : ResponseSetup S) : Prop :=
    (∀ (n : ℕ) [NeZero n] (c : ChartSetting S n), S.params.n₀ ≤ n → c.IsAdmissible → ∀ (y : TorusSite (n * S.params.side))
      (w : PlaquetteWeight (fineSide S.params.side S.depth (n * S.params.side))),
      |chartResponse P c y w| ≤ (P.responseParams.C₀ + chartSiteScore P c y) * weightNorm S.params.side S.depth w) ∧
    ∀ (n n' : ℕ) [NeZero n] [NeZero n'] (c : ChartSetting S n) (c' : ChartSetting S n') (Y : TorusSite n) (Y' : TorusSite n')
      (m : ℕ), S.params.n₀ ≤ n → S.params.n₀ ≤ n' → c.IsAdmissible → c'.IsAdmissible →
      (SettingsAgreeNear c c' Y Y' m → (S.range : ℝ) / (4 * S.params.side) ≤ m →
        ChartResponsesClose P c c' Y Y' (Real.exp (-(S.params.rt * m / 2 ^ 5)))) ∧
      (SettingsAgreeAwayFromFrames c c' Y Y' m → 16 * S.frameReach ≤ m →
        ChartResponsesClose P c c' Y Y' (Real.exp (-(15 / 16 * S.params.rt * m / 2 ^ 5))))

def ChartResponseComparison : Prop := AtEveryControlledStep fun _ => ChartResponseComparisonAt

variable {R : StepSetup}
def ResponseSetup.GasTermsSmooth (A : ResponseSetup R) (C : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n → ∀ (V : TorusField n) (k : ℕ) (c : Fin k → TorusBond n)
    (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ),
    IsCold (9 / 8 * R.params.threshold) (perturb c X τ V) →
    (∀ (y : TorusSite (n * R.params.side)) (h : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side))),
      ContDiffAt ℝ 40 (fun τ' => gasResponseShift A (coldCaseGround R (perturb c X τ' V)) y h) τ ∧
      (k ≤ 3 → AreUnitVectors X →
        ‖iteratedFDeriv ℝ 40 (fun τ' => gasResponseShift A (coldCaseGround R (perturb c X τ' V)) y h) τ‖ ≤
          R.coupling ^ C * weightNorm R.params.side R.depth h)) ∧
    ∀ b : TorusBond n, ContDiffAt ℝ 40 (fun τ' => gasBondScoreShift (coldCaseGround R (perturb c X τ' V)) b) τ ∧
      (k ≤ 3 → AreUnitVectors X →
        ‖iteratedFDeriv ℝ 40 (fun τ' => gasBondScoreShift (coldCaseGround R (perturb c X τ' V)) b) τ‖ ≤ R.coupling ^ C)
def GasTermsOfResponseSmooth : Prop := AtSmallStepRate fun T => ∀ K : ResponseParameters,
    ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y : ℝ, y₀ ≤ y → ∀ (R : StepSetup) (A : ResponseSetup R),
    A.responseParams = K → ControlledStep T y A → R.IsSymmetricWeight → A.GasTermsSmooth C

noncomputable section
open StepCosts
variable {n : ℕ} [NeZero n]
def IsGaugeInvariantCase (F : CaseFunction R n) : Prop :=
  ∀ (W : TorusField (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side)))
    (ω : Yt → R.labels.Ω) (bad : Finset (TorusBond (n * R.params.side)))
    (b : BaseChoice R.params.side n) (u : TorusSite (n * R.params.side) → UnitQuaternion),
    IsLiveState R.params R.coupling R.labelWeight W Yt ω → (∀ c, u (toTorusSite (n * R.params.side) (b c)) = 1) →
    (∀ y : TorusSite n, u (blockSite y fun _ => ⟨(R.params.side - 1) / 2, by
      have := NeZero.pos R.params.side
      omega⟩) = 1) →
    F (gaugeTransform u W) Yt (R.labels.act Yt u ω) bad b = F W Yt ω bad b
def gasExpectationOfCase (G : GasGround R n) (F : CaseFunction R n) : ℝ := G.expectation ∅ fun σ =>
    weightedMean (chartDensity (configSetting G σ)) fun η => F ((configSetting G σ).field η)
    (configSetting G σ).support (configSetting G σ).labelling (G.badBondsOf σ) (configSetting G σ).bases

def gasBlockMean (A : ResponseSetup R) (G : GasGround R n) (Y : TorusSite n) (f : PlaquetteWeight
    (fineSide R.params.side (R.depth + 1) n)) : ℝ := ∑ y ∈ sitesInBlocks R.params.side {Y}, G.expectation ∅
    (fun ξ => chartResponse A (configSetting G ξ) y f) + R.params.coupling / 2 * A.coeff * blockMean R.params.side
    (R.depth + 1) n Y f * ∑ i : Fin 4, (G.expectation ∅ (fun ξ => chartBondScore (configSetting G ξ) (Y, i)) +
    G.expectation ∅ (fun ξ => chartBondScore (configSetting G ξ) (Y - TorusFields.unitStep n i, i)))
def coldStepIntegralEqGasMean : Prop := AtEveryControlledStep fun _ R A => ∀ (n : ℕ) [NeZero n] (G : GasGround R n),
    G.IsCanonicalGround → ∀ (Y : TorusSite n) (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)),
    CaseIntegrable R G.cut G.coarse G.state (caseResponse A G.coarse Y f) ∧
    caseMean R G.cut G.coarse G.state (caseResponse A G.coarse Y f) = gasBlockMean A G Y f +
    ∑ y ∈ sitesInBlocks R.params.side {Y}, A.cold (n * R.params.side) y (trivialField (n * R.params.side)) f

def gasTermAtBlock (A : ResponseSetup R) (G : StepGas.GasGround R n) (Y : TorusFields.TorusSite n)
    (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) : ℝ := ∑ y ∈ TorusLumps.sitesInBlocks R.params.side
    {Y}, gasResponseShift A G y h + R.params.coupling / 2 * A.coeff * blockMean R.params.side (R.depth + 1) n Y h *
    ∑ i : Fin 4, (gasBondScoreShift G (Y, i) + gasBondScoreShift G (Y - TorusFields.unitStep n i, i))
def GasTermAtColdFields : Prop := AtEveryControlledStep fun T R A => R.IsSymmetricWeight →
    (∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n → ∀ (Y : TorusFields.TorusSite n) (V : TorusFields.TorusField n),
      TorusFields.IsCold R.params.threshold V → ∀ h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n),
        TorusFields.ContDiffThreeAt
            (fun V' : TorusFields.TorusField n => gasTermAtBlock A (StepGas.coldCaseGround R V') Y h) V ∧
        ∀ (k : ℕ) (c : Fin k → TorusFields.TorusBond n) (X : Fin k → BlockAverages.imaginaryQuaternions),
          1 ≤ k → k ≤ 3 → BlockAverages.AreUnitVectors X → |TorusFields.mixedDeriv
              (fun V' : TorusFields.TorusField n => gasTermAtBlock A (StepGas.coldCaseGround R V') Y h) V c X| ≤
            Real.exp (-(T.gasRate * R.coupling / 2)) * weightNorm R.params.side R.depth h /
              R.params.weight (TorusFields.supportDiam Y c)) ∧
    ∀ (n n' : ℕ) [NeZero n] [NeZero n'], R.params.n₀ ≤ n → R.params.n₀ ≤ n' →
      ∀ (Y : TorusFields.TorusSite n) (Y' : TorusFields.TorusSite n') (V : TorusFields.TorusField n)
        (V' : TorusFields.TorusField n') (m : ℕ), 2 * m + 2 < n → 2 * m + 2 < n' →
        TorusFields.IsCold R.params.threshold V → TorusFields.IsCold R.params.threshold V' →
        TorusLumps.FieldsAgreeNear V V' Y Y' m → ∀ (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n))
          (h' : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n')),
          WeightsAgreeAt R.params.side (R.depth + 1) Y Y' h h' →
          weightNorm R.params.side R.depth h' ≤ weightNorm R.params.side R.depth h →
          ∀ (k : ℕ) (b : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → BlockAverages.imaginaryQuaternions), k ≤ 2 →
            (∀ l, TorusFields.BondOffsetInBox m (b l)) → BlockAverages.AreUnitVectors X →
            |TorusFields.mixedDeriv (fun U : TorusFields.TorusField n => gasTermAtBlock A (StepGas.coldCaseGround R U) Y h)
                  V (fun l => TorusLumps.bondFrom Y (b l)) X -
                TorusFields.mixedDeriv
                  (fun U : TorusFields.TorusField n' => gasTermAtBlock A (StepGas.coldCaseGround R U) Y' h')
                  V' (fun l => TorusLumps.bondFrom Y' (b l)) X| ≤
              Real.exp (-(T.gasRate * R.coupling / 2)) * weightNorm R.params.side R.depth h / R.params.weight m
end

section
open BlockPlaces
open scoped Classical
variable {n : ℕ} [NeZero n]

theorem recordedSiteScore_eq_label (A : ResponseSetup R) (G : GasGround R n) (z : TorusSite (n * R.params.side)) :
    recordedSiteScore A G z = Sum.elim (fun _ => 0) A.score (G.state.labelAt z) := by
  unfold recordedSiteScore siteScore; by_cases h : z ∈ G.recordedSites
  · rw [dif_pos h]
    have e : Sum.inr (G.recordedLabel ⟨z, h⟩) = G.state.labelAt z := Sum.inr_getRight _ _
    exact congrArg (Sum.elim (fun _ => 0) A.score) e
  · rw [dif_neg h]
    cases e : G.state.labelAt z with
    | inl u => rfl
    | inr a =>
      exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩)

theorem recordedSiteScore_cold (A : ResponseSetup R) (V : TorusField n) (y : TorusSite (n * R.params.side)) :
    recordedSiteScore A (coldCaseGround R V) y = 0 := by
  simp [recordedSiteScore_eq_label, coldCaseGround, emptyCoarseState, CoarseState.labelAt, CoarseState.markAt]

theorem coldCaseGround_agree {n' : ℕ} [NeZero n'] (V : TorusField n) (V' : TorusField n')
    (Y : TorusSite n) (Y' : TorusSite n')
    (m : ℕ) (hs : 2 * m + 2 < n) (hs' : 2 * m + 2 < n') (hag : FieldsAgreeNear V V' Y Y' m) :
    GroundsAgreeNear (coldCaseGround R V) (coldCaseGround R V') Y Y' m :=
  ⟨hs, hs', hag, fun _ _ => by simp [coldCaseGround],
    fun _ _ => by simp [coldCaseGround, emptyCoarseState, CoarseState.markAt]⟩

/-- Each occupied coarse site pays its fixed price plus exactly the
fine-site scores recorded in the block. -/
theorem coarseScore_eq_block (A : ResponseSetup R) (G : GasGround R n) (Y : TorusSite n) :
    siteScore (coarseLabelScore A.responseParams.s₁ A.score) G.state.1 G.state.2 Y =
      (if Y ∈ G.state.1 then A.responseParams.s₁ else 0) +
      ∑ z ∈ sitesInBlocks R.params.side {Y}, recordedSiteScore A G z := by
  rw [← sum_blockOffset_eq_sum_sitesInBlocks Y (recordedSiteScore A G)]
  simp only [recordedSiteScore_eq_label, CoarseState.labelAt, parentBlock_blockSite, siteOffset_blockSite,
    CoarseState.markAt, siteScore]
  by_cases h : Y ∈ G.state.1
  · simp only [dif_pos h, if_pos h]
    cases e : G.state.2 ⟨Y, h⟩ <;> simp [e, coarseLabelScore]
  · simp [h]
end

def GasResponseAt {S : StepSetup} (P : ResponseSetup S) (ch : ℝ) : Prop :=
    (∀ (n : ℕ) [NeZero n] (G : GasGround S n), G.IsCanonicalGround →
      (∀ (y : TorusSite (n * S.params.side)) (w : PlaquetteWeight (fineSide S.params.side S.depth (n * S.params.side))),
        |gasResponseShift P G y w| ≤
          (1 + recordedSiteScore P G y) * Real.exp (-(6 * ch * S.coupling)) * weightNorm S.params.side S.depth w ∧
        |G.expectation ∅ fun σ => chartResponse P (configSetting G σ) y w| ≤
          (P.responseParams.C₀ + recordedSiteScore P G y + Real.exp (-(6 * ch * S.coupling))) * weightNorm S.params.side S.depth w) ∧
      ∀ b : TorusBond n, |gasBondScoreShift G b| ≤ Real.exp (-(6 * ch * S.coupling)) ∧
        |G.expectation ∅ fun σ => chartBondScore (configSetting G σ) b| ≤ 2 + Real.exp (-(6 * ch * S.coupling))) ∧
    ∀ (n n' : ℕ) [NeZero n] [NeZero n'] (G : GasGround S n) (G' : GasGround S n') (Y : TorusSite n) (Y' : TorusSite n') (m : ℕ),
      G.IsCanonicalGround → G'.IsCanonicalGround → GroundsAgreeNear G G' Y Y' m → 16 * S.frameReach ≤ m →
      (∀ (o : Fin 4 → ℤ), o ∈ centredCube S.params.side → ∀ (w : PlaquetteWeight (fineSide S.params.side S.depth (n * S.params.side)))
        (w' : PlaquetteWeight (fineSide S.params.side S.depth (n' * S.params.side))),
        WeightsAgreeAt S.params.side S.depth (fineSite S.params.side Y 0 o) (fineSite S.params.side Y' 0 o) w w' →
        |gasResponseShift P G (fineSite S.params.side Y 0 o) w - gasResponseShift P G' (fineSite S.params.side Y' 0 o) w'| ≤
          (1 + recordedSiteScore P G (fineSite S.params.side Y 0 o)) *
            Real.exp (-(2 * ch * S.coupling) - S.params.rt * m / 2 ^ 8) * weightNorm S.params.side S.depth w ∧
        |G.expectation ∅ (fun σ => chartResponse P (configSetting G σ) (fineSite S.params.side Y 0 o) w) -
          G'.expectation ∅ (fun σ => chartResponse P (configSetting G' σ) (fineSite S.params.side Y' 0 o) w')| ≤
          (1 + recordedSiteScore P G (fineSite S.params.side Y 0 o)) *
            (Real.exp (-(15 / 16 * S.params.rt * m / 2 ^ 5)) +
              Real.exp (-(2 * ch * S.coupling) - S.params.rt * m / 2 ^ 8)) * weightNorm S.params.side S.depth w) ∧
      ∀ b : (Fin 4 → ℤ) × Fin 4, IsBondAtOrigin b →
        |gasBondScoreShift G (bondFrom Y b) - gasBondScoreShift G' (bondFrom Y' b)| ≤
          Real.exp (-(2 * ch * S.coupling) - S.params.rt * m / 2 ^ 8) ∧
        |G.expectation ∅ (fun σ => chartBondScore (configSetting G σ) (bondFrom Y b)) -
          G'.expectation ∅ (fun σ => chartBondScore (configSetting G' σ) (bondFrom Y' b))| ≤
          Real.exp (-(15 / 16 * S.params.rt * m / 2 ^ 5)) + Real.exp (-(2 * ch * S.coupling) - S.params.rt * m / 2 ^ 8)
def GasResponseBounds : Prop := AtEveryControlledStep fun T _ P => GasResponseAt P T.gasRate

def StepDecayAndSize : Prop := AtEveryControlledStep fun _ R A => R.IsWellPosed → ∀ hL, StepShapeBounds A hL →
    StepDecayBounds A hL ∧ (coldStepSizeBound A → StepSizeBounds A hL)
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction.ResponseInTheExpansion
open MeasureTheory Dobrushin StepGas TorusLumps WeightedResponses
def SpinScoreIntegralBound {R : StepSettings.StepSetup} {n : ℕ} [NeZero n] (A : ResponseSetup R) (G : GasGround R n)
    (z : G.GasSpin → ℝ) : Prop := ∀ (i : G.GasSpin) (σ : G.Config), G.pairConstraint.IsAdmissible σ →
    ∫⁻ v in {G.pairConstraint.vacant i}ᶜ, ENNReal.ofReal (Real.exp (spinScore A i v)) *
    G.pairConstraint.weightDensity G.weight (Function.update σ i v) ∂(G.referenceMeasure ∅ i) ≤
    ENNReal.ofReal (z i) * G.pairConstraint.weightDensity G.weight (Function.update σ i (G.pairConstraint.vacant i))
theorem SpinScoreIntegralBound.lintegral_le {R : StepSettings.StepSetup} {n : ℕ} [NeZero n]
    {A : ResponseSetup R} {G : GasGround R n} {z : G.GasSpin → ℝ} (h : SpinScoreIntegralBound A G z)
    (i : G.GasSpin) {σ : G.Config} (hσ : G.pairConstraint.IsAdmissible σ) {D : ℝ} {f : G.SpinValue i → ENNReal}
    (hf : ∀ v, f v ≤ ENNReal.ofReal D * (ENNReal.ofReal (Real.exp (spinScore A i v)) *
      G.pairConstraint.weightDensity G.weight (Function.update σ i v))) :
    ∫⁻ v in {G.pairConstraint.vacant i}ᶜ, f v ∂(G.referenceMeasure ∅ i) ≤ ENNReal.ofReal D *
      (ENNReal.ofReal (z i) * G.pairConstraint.weightDensity G.weight (Function.update σ i (G.pairConstraint.vacant i))) := by
  refine (lintegral_mono hf).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr
  exact h i σ hσ
def clusterScoreIntegralBound : Prop :=
  AtEveryControlledStep fun T R A => ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround →
    SpinScoreIntegralBound A G fun i => clusterWeight R.params.side T.gasRate R.coupling R.range i.1

open WeightedResponses StepSettings
def ResponseShapeStatement : Prop := AtEveryControlledStep fun _ R A => R.IsWellPosed → ∀ hL, StepShapeBounds A hL
end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction.WeightedResponses
open StepSettings TorusFields TorusLumps StepGas BlockAverages RenormalizationStepParameters ClusterExpansionOfAStep
def StepResponseGaugeInvariant : Prop := AtEveryControlledStep fun _ S P => S.IsWellPosed → ∀ hL : CoarseLabelFacts S,
    (∀ n [NeZero n], S.params.n₀ ≤ n → ∀ (y : TorusSite n) (g : TorusSite n → UnitQuaternion) (V : TorusField n), IsCold S.params.threshold V →
      ∀ w : PlaquetteWeight (fineSide S.params.side (S.depth + 1) n), P.coldStep n y (gaugeTransform g V) w = P.coldStep n y V w) ∧
    ∀ n [NeZero n], IsBlockTorusSide S.params n → ∀ (y : TorusSite n) (g : TorusSite n → UnitQuaternion) (V : TorusField n)
      (Y : Finset (TorusSite n)) (ω : Y → (coarseLabelSpace S hL).Ω),
      IsLiveState S.params S.nextCoupling (coarseWeightExpansion S) V Y ω → ∀ w : PlaquetteWeight (fineSide S.params.side (S.depth + 1) n),
      P.hullStep n y (gaugeTransform g V) Y ((coarseLabelSpace S hL).act Y g ω) w = P.hullStep n y V Y ω w

open MeasureTheory
def StepResponseIsometryInvariant : Prop :=
  AtEveryControlledStep fun _ S P => ∀ hL : CoarseLabelFacts S, S.IsSymmetricWeight →
    (∀ (n : ℕ) [NeZero n], IsBlockTorusSide S.params n → ∀ (g : TorusIsometry) (y : TorusSite n) (V V' : TorusField n),
      g.Transports V V' →
      responseMass S.params (S.depth + 1) S.nextCoupling (coarseLabelSpace S hL) (coarseWeightExpansion S) P.hullStep n (g.mapSite y) V' =
        responseMass S.params (S.depth + 1) S.nextCoupling (coarseLabelSpace S hL) (coarseWeightExpansion S) P.hullStep n y V) ∧
    ∀ (n : ℕ) [NeZero n], S.params.n₀ ≤ n → ∀ (g : TorusIsometry) (y : TorusSite n) (V V' : TorusField n),
      IsCold S.params.threshold V → g.Transports V V' →
      P.coldStep n (g.mapSite y) V' (constOneWeight _) = P.coldStep n y V (constOneWeight _)

open StepCosts
abbrev IsMeasurableCaseFunction {R : StepSetup} {n : ℕ} [NeZero n] (F : CaseFunction R n) : Prop := ∀ (Yt : Finset
    (TorusSite (n * R.params.side))) (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n),
    Measurable fun p : TorusField (n * R.params.side) × (Yt → R.labels.Ω) => F p.1 Yt p.2 bad b

structure GroundCaseMeanIdentities {R : StepSetup} {n : ℕ} [NeZero n] (G : GasGround R n) : Prop where
  prob : IsProbabilityMeasure (G.gibbsLaw ∅)
  ae : ∀ᵐ σ ∂G.gibbsLaw ∅, G.pairConstraint.IsAdmissible σ ∧ 0 < ∫ η, chartDensity (configSetting G σ) η
  settings : ∀ σ, G.pairConstraint.IsAdmissible σ → (configSetting G σ).IsAdmissible
  density_int : ∀ σ, G.pairConstraint.IsAdmissible σ → Integrable (chartDensity (configSetting G σ))
  allVacant : G.state.1 = ∅ → ∀ F : CaseFunctional R n, IsCaseFunctional F →
    G.caseMass Finset.univ F = ENNReal.ofReal (R.functional (n * R.params.side) (trivialField (n * R.params.side))) *
      G.gasIntegrand F G.allVacant
  expectation : ∀ F : CaseFunction R n, IsMeasurableCaseFunction F →
    IsGaugeInvariantCase F → CaseIntegrable R G.cut G.coarse G.state F →
    Integrable (fun σ => weightedMean (chartDensity (configSetting G σ)) fun η =>
      F ((configSetting G σ).field η) (configSetting G σ).support (configSetting G σ).labelling
        (G.badBondsOf σ) (configSetting G σ).bases)
      (G.gibbsLaw ∅) ∧
    caseMean R G.cut G.coarse G.state F = gasExpectationOfCase G F

theorem GroundCaseMeanIdentities.mean_one {R : StepSetup} {n : ℕ} [NeZero n] {G : GasGround R n}
    (hG : GroundCaseMeanIdentities G) (hone : CaseIntegrable R G.cut G.coarse G.state (fun _ _ _ _ _ => 1)) :
    caseMean R G.cut G.coarse G.state (fun _ _ _ _ _ => 1) = 1 := by
  have hprob := hG.prob
  rw [(hG.expectation _ (fun _ _ _ => measurable_const) (fun _ _ _ _ _ _ _ _ _ => rfl) hone).2]
  unfold gasExpectationOfCase GasGround.expectation
  have : ∀ᵐ σ ∂(G.gibbsLaw ∅), weightedMean (chartDensity (configSetting G σ)) (fun _ => (1 : ℝ)) = 1 := by
    filter_upwards [hG.ae] with σ hσ
    simp only [weightedMean, one_mul]; exact div_self hσ.2.ne'
  rw [integral_congr_ae this]; simp

def caseMeanEqGasMeanStatement : Prop := AtSmallStepRate fun T => ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤
    y → ∀ R : StepSetup, R.OnParameters T y → R.nextCoupling ≤ 1.01 * R.coupling →
    ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround → GroundCaseMeanIdentities G

def StepResponseMeasurable : Prop := AtEveryControlledStep fun _ S P => S.IsWellPosed → ∀ hL : CoarseLabelFacts S,
    ∀ n [NeZero n], IsBlockTorusSide S.params n → ∀ (y : TorusSite n) (Y : Finset (TorusSite n))
      (w : PlaquetteWeight (fineSide S.params.side (S.depth + 1) n)),
      (open Classical in Measurable fun p : TorusField n × (Y → (coarseLabelSpace S hL).Ω) =>
        if IsLiveState S.params S.nextCoupling (coarseWeightExpansion S) p.1 Y p.2 then P.hullStep n y p.1 Y p.2 w else 0)
-- Zero
variable {R : StepSetup} {n : ℕ} [NeZero n] {C : Finset (TorusSite n)} {V : TorusField n} {q : CoarseState R n}
open StateMeasurability in
theorem caseIntegrable_of_domination {G : GasGround R n} {F B : CaseFunction R n}
    (hone : CaseIntegrable R G.cut G.coarse G.state (fun _ _ _ _ _ => 1))
    (hi : CaseIntegrable R G.cut G.coarse G.state B) (hm : IsMeasurableCaseFunction F)
    (hle : ∀ W Y ω bad b, |F W Y ω bad b| ≤ B W Y ω bad b) : CaseIntegrable R G.cut G.coarse G.state F := by
  intro bad hbad Y b; let q := G.state
  have hΦ : Measurable fun p : TorusField (n * R.params.side) × (q.unlabelled Y → R.labels.Ω) =>
      (q.fieldWithStoredLinks p.1, q.fillLabels Y p.2) :=
    (((measurable_fieldWithStoredLinks q.1).comp (measurable_const.prodMk measurable_id)).comp measurable_fst).prodMk
      ((measurable_fillLabels q Y).comp measurable_snd)
  refine (hi bad hbad Y b).mono ?_ (Filter.Eventually.of_forall fun p => ?_)
  · refine ((((hm Y bad b).comp hΦ).aestronglyMeasurable).mul
      (hone bad hbad Y b).aestronglyMeasurable).congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Pi.mul_apply, Function.comp_apply, caseTerm, one_mul, mul_ite, mul_zero, q]
  · unfold caseTerm; split_ifs
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hle _ _ _ _ _).trans (le_abs_self _)) (abs_nonneg _)
    · exact le_rfl
theorem caseIntegrable_zero : CaseIntegrable R C V q fun _ _ _ _ _ => 0 := fun bad hbad Yt b => by
  simp only [caseTerm, zero_mul, ite_self]; exact integrable_zero _ _ _
theorem caseMean_zero_fn : caseMean R C V q (fun _ _ _ _ _ => 0) = 0 := by simp [caseMean, caseIntegral, caseTerm]
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction.ResponseInTheExpansion
open MeasureTheory StepSettings TorusFields StepGas TorusLumps WeightedResponses
section
open StepCosts RenormalizationStepParameters BlockAverages
namespace ColdStepLinear
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem isLiveState_of_stepWeight_ne_zero (hexp : R.HasExpansions) (hb : IsBlockTorusSide R.params
    (n * R.params.side)) {C : Finset (TorusSite n)} {V : TorusField n} {W : TorusField (n * R.params.side)}
    {Yt : Finset (TorusSite (n * R.params.side))} {ωt : Yt → R.labels.Ω} {bad : Finset
    (TorusBond (n * R.params.side))} {b : BaseChoice R.params.side n} (hh : IsHullState R.params R.range W Yt)
    (hw : stepWeight R C V W Yt ωt bad b ≠ 0) : IsLiveState R.params R.coupling R.labelWeight W Yt ωt := by
  refine ⟨hh, lt_of_le_of_ne (hexp.2.nonneg _ hb W Yt ωt hh) fun h0 => hw ?_⟩; unfold stepWeight
  rw [← h0]; ring
theorem mul_stepWeight_congr (hexp : R.HasExpansions) (hn : R.params.n₀ ≤ n)
    {C : Finset (TorusSite n)} {V : TorusField n}
    {W : TorusField (n * R.params.side)} {Yt : Finset (TorusSite (n * R.params.side))} {ωt : Yt → R.labels.Ω}
    {bad : Finset (TorusBond (n * R.params.side))} {b : BaseChoice R.params.side n}
    (hh : IsHullState R.params R.range W Yt) {x y : ℝ} (h : IsLiveState R.params R.coupling R.labelWeight W Yt ωt →
      b ∈ baseChoices R.params (readAtLevel (stepBlockFrame R.params.side n) 0 W) → x = y) :
    x * stepWeight R C V W Yt ωt bad b = y * stepWeight R C V W Yt ωt bad b := by
  by_cases hw : stepWeight R C V W Yt ωt bad b = 0
  · simp [hw]
  refine congrArg (· * _) (h (isLiveState_of_stepWeight_ne_zero hexp (IsBlockTorusSide.of_coarse_floor hn) hh hw) ?_)
  by_contra hb; exact hw (by simp [stepWeight, baseLaw, hb])
theorem _root_.YangMills.Construction.FreeEnergies.caseMean_congr_live {C : Finset (TorusSite n)} {V : TorusField n}
    {q : CoarseState R n} (hrow : R.HasExpansions) (hn : R.params.n₀ ≤ n) {F G : CaseFunction R n}
    (hi : CaseIntegrable R C V q F) (h : ∀ W Yt ωt bad b, IsLiveState R.params R.coupling R.labelWeight W Yt ωt →
    F W Yt ωt bad b = G W Yt ωt bad b) : CaseIntegrable R C V q G ∧ caseMean R C V q G = caseMean R C V q F := by
  have he (bad Yt b W ν) : caseTerm R C V q F bad Yt b W ν = caseTerm R C V q G bad Yt b W ν := by
    unfold caseTerm; split_ifs with hc
    · exact mul_stepWeight_congr hrow hn hc.1 (fun hl _ => h _ _ _ _ _ hl)
    · rfl
  refine ⟨@fun bad hb Yt b => ?_, ?_⟩
  · simpa only [← he] using! hi bad hb Yt b
  · simp only [caseMean, caseIntegral, he]
theorem coldCaseGround_admissible (hfit : R.params.Admissible) (hn : R.params.n₀ ≤ n) {V : TorusField n}
    (hc : IsCold R.params.threshold V) : (coldCaseGround R V).IsCanonicalGround :=
  Or.inl ⟨hn, fun x μ ν h => (hc x μ ν h).trans (by linarith [hfit.σ_pos]), rfl, rfl, rfl⟩
theorem caseMean_linear_local (hW : BlockMeanIsLinearAndLocal) (hodd : Odd R.params.side)
    {A : ResponseSetup R} (hA : A.HasControl) (hexp : R.HasExpansions) (hn : R.params.n₀ ≤ n)
    (C : Finset (TorusSite n)) (V : TorusField n) (q : CoarseState R n) (Y : TorusSite n)
    (hI : ∀ h, CaseIntegrable R C V q (caseResponse A V Y h)) :
    let f := fun h => caseMean R C V q (caseResponse A V Y h)
    (∀ (c : ℝ) h h', f (c • h + h') = c * f h + f h') ∧
    ∀ h h', (∀ p, IsPlaquetteAt R.params.side (R.depth + 1) Y p → h p = h' p) → f h = f h' := by
  have hside := IsBlockTorusSide.of_coarse_floor hn
  dsimp only
  refine ⟨fun c h h' => ?_, fun h h' hh => ?_⟩
  · have hi := caseIntegrable_const_mul c (hI h)
    have e := FreeEnergies.caseMean_congr_live hexp hn (G := caseResponse A V Y (c • h + h'))
      (caseIntegrable_add hi (hI h')) fun W Z ω bad b hl => by
        have avg := (hW R.params.side hodd (R.depth + 1) n Y).2.1 c 1 h h'
        rw [show (fun p => c * h p + 1 * h' p) = c • h + h' from funext fun p => by simp, one_mul] at avg
        have linear (z) : A.hull (n * R.params.side) z W Z ω (c • h + h') =
            c * A.hull (n * R.params.side) z W Z ω h + A.hull (n * R.params.side) z W Z ω h' :=
          hA.bounds.hull_linear _ hside z W Z ω hl c h h'
        simp only [caseResponse, linear, avg, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
    rw [e.2, caseMean_add_fn hi (hI h'), caseMean_const_mul_fn c (hI h)]
  · refine (FreeEnergies.caseMean_congr_live hexp hn (G := caseResponse A V Y h) (hI h') fun W Z ω bad b hl => ?_).2
    unfold caseResponse; rw [(hW R.params.side hodd (R.depth + 1) n Y).2.2 h h' hh]; congr 1
    exact Finset.sum_congr rfl fun z hz =>
      (hA.bounds.hull_reads _ hside z W Z ω hl h h' fun p hp =>
        hh p (isPlaquetteAt_succ_of_mem_sitesInBlocks hz hp)).symm
end ColdStepLinear

structure GroundScoreBounds {R : StepSetup} (A : ResponseSetup R) {n : ℕ} [NeZero n] (G : GasGround R n) : Prop where
  mean : GroundCaseMeanIdentities G
  integrable_one : CaseIntegrable R G.cut G.coarse G.state (fun _ _ _ _ _ => 1)
  mean_one : caseMean R G.cut G.coarse G.state (fun _ _ _ _ _ => 1) = 1
  score : ∀ y : TorusSite (n * R.params.side),
    CaseIntegrable R G.cut G.coarse G.state (fun _ Y ω _ _ => 1 + siteScore A.score Y ω y) ∧
      (G.state.1 = ∅ → caseMean R G.cut G.coarse G.state (fun _ Y ω _ _ => 1 + siteScore A.score Y ω y) ≤ 2)

def siteScoreBounds : Prop :=
  AtEveryControlledStep fun _ R A => ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround → GroundScoreBounds A G

noncomputable section
open ColdStepAtMirrorFrames
variable {R : StepSetup} {n : ℕ} [NeZero n]
def coldHalfLawOf (R : StepSetup) : ColdHalfLaw := ⟨R.params.coupling, R.anchorRadius,
    R.ballRadius, R.coupling, R.params.rt, R.frameReach, R.barrierFn, localFamilyOfDensity R.density⟩
abbrev coldTopField (R : StepSetup) (V : TorusField n) :
    (torusFrame R.params.side R.depth n).GaugeField (torusFrame R.params.side R.depth n).top :=
  readAtLevel (torusFrame R.params.side R.depth n) (torusFrame R.params.side R.depth n).top V
def coldExpectationAbove (R : StepSetup) (V : TorusField n) (G : TorusField (n * R.params.side) → ℝ) : ℝ :=
  (coldHalfLawOf R).expectation (coldTopField R V) fun k => G (coldFieldAboveFrames R V k)
def coldTermAbove (A : ResponseSetup R) (V : TorusField n) (Y : TorusSite n)
    (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) : ℝ :=
  ∑ y ∈ sitesInBlocks R.params.side {Y},
      coldExpectationAbove R V (fun W => centeredResponse A.cold (n * R.params.side) y W h) +
    R.params.coupling / 2 * A.coeff * blockMean R.params.side (R.depth + 1) n Y h *
      ∑ i : Fin 4, (coldExpectationAbove R V
          (fun W => bondScore R.params R.coupling W V (coldChartSetting R V).bases (Y, i)) +
        coldExpectationAbove R V
          (fun W => bondScore R.params R.coupling W V (coldChartSetting R V).bases (Y - TorusFields.unitStep n i, i)))
def coldStepAboveFramesStatement : Prop := AtEveryControlledStep fun T R A => T.ColdStepHolds → ∀ (n : ℕ)
    [NeZero n], R.params.n₀ ≤ n → ∀ (Y : TorusSite n) (V : TorusField n), IsCold R.params.threshold V →
    ∀ h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n), CaseIntegrable R ∅ V (emptyCoarseState R)
    (caseResponse A V Y h) ∧ A.coldStep n Y V h = coldTermAbove A V Y h + gasTermAtBlock A (coldCaseGround R V) Y h +
    ∑ y ∈ sitesInBlocks R.params.side {Y}, A.cold (n * R.params.side) y (trivialField (n * R.params.side)) h
end

theorem isLiveState_empty_of_cold {R : StepSetup} {T : ParameterAssignment} {y : ℝ} {n : ℕ} [NeZero n]
    (hT : T.Admissible) (hOn : R.OnParameters T y) (hn : R.params.n₀ ≤ n) {W : TorusField (n * R.params.side)}
    (hW : TorusFields.IsCold R.params.threshold W) (ω : (∅ : Finset (TorusSite (n * R.params.side))) → R.labels.Ω) :
    IsLiveState R.params R.coupling R.labelWeight W ∅ ω := by
  have hH := ClusterExpansionOfAStep.ColdChart.isHullState_empty (R := R) W hW (clusterRange R.coupling)
  refine ⟨hH, ?_⟩; rw [hOn.isStep.1.2.form _ (IsBlockTorusSide.of_coarse_floor hn) W ∅ ω hH]
  simp only [chainComponents, Finset.image_empty, Finset.prod_empty, mul_one]
  exact mul_pos (hOn.functional_trivial_pos hT (hn.trans (Nat.le_mul_of_pos_right n (NeZero.pos R.params.side))))
    (Real.exp_pos _)

theorem hotRegimeStep_holds (h₁ : ScoredPriceCoversCoarseScore) (h₂ : ResponseShapeStatement)
    (h₃ : StepDecayAndSize) : hotRegimeStepStatement := by
  refine atEveryControlledStep_mono (atEveryControlledStep_and h₁ (atEveryControlledStep_and h₂ h₃)) ?_
  rintro T y R A hAt ⟨price, shape, bounds⟩ hF hX hL
  exact ⟨price hF hX hL, shape hF hL, bounds hF hL (shape hF hL)⟩

set_option linter.unusedSectionVars false
open ClusterExpansionOfAStep
private theorem holdsAtEveryStep_of_floor {P : StepSetup → Prop}
    (h : ∀ T : ParameterAssignment, T.Admissible → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → P R) :
    AtEveryControlledStep fun _ R _ => P R := by
  refine ⟨fun _ => 1, fun _ => one_pos, fun T hT _ _ => ?_⟩
  exact match h T hT with | ⟨y₀, hy⟩ => ⟨y₀, fun y hy' R A _ hA => hy y hy' R hA.onFamily⟩
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem hotCaseGround_of_live (hZ : CoarseWeightZeroOfFactorZero) (hR : R.IsWellPosed)
    (hgr : ∀ (n : ℕ) [NeZero n], IsBlockTorusSide R.params n → ∀ (V : TorusField n) (q : CoarseState R n),
        IsHullState R.params R.nextRange V q.1 →
        (∀ X ∈ chainComponents R.nextRange q.1, coarseFactor V q X ≠ 0) → (hotCaseGround R V q).IsCanonicalHot)
    (hn : IsBlockTorusSide R.params n) {V : TorusField n} {Y : Finset (TorusSite n)}
    {ω : Y → CoarseLabel R.labels.Ω R.params.side}
    (hl : IsLiveState R.params R.nextCoupling (coarseWeightExpansion R) V Y ω) :
    (hotCaseGround R V ⟨Y, ω⟩).IsCanonicalHot := hgr n hn V ⟨Y, ω⟩ hl.1 fun X hX h0 => by
  have h2 := hl.2; unfold coarseWeightExpansion at h2
  rw [dif_neg (NeZero.ne n)] at h2; exact h2.ne' (hZ R hR n hn V ⟨Y, ω⟩ hl.1 ⟨X, hX, h0⟩)
theorem responseShapeStatement_holds (hB : StepResponseMeasurable)
    (hI : coldStepIntegralEqGasMean) (hG : StepResponseGaugeInvariant) (hW : BlockMeanIsLinearAndLocal)
    (hgr : HullStateIsHotCase) (hZ : CoarseWeightZeroOfFactorZero) : ResponseShapeStatement := by
  classical
  unfold HullStateIsHotCase at hgr
  refine WeightedResponses.atEveryControlledStep_mono (atEveryControlledStep_and (atEveryControlledStep_and hB hI)
    (atEveryControlledStep_and hG (holdsAtEveryStep_of_floor hgr))) fun T y R A hA ⟨⟨b, i⟩, g, gr⟩ hR hL => ?_
  have hresp := hA.admissible; have hodd : Odd R.params.side := hR.admissible.L_odd
  have hull (n : ℕ) [NeZero n] (hn : IsBlockTorusSide R.params n) (y : TorusSite n) (W : TorusField n)
      (Y : Finset (TorusSite n)) (ω : Y → CoarseLabel R.labels.Ω R.params.side)
      (hl : IsLiveState R.params R.nextCoupling (coarseWeightExpansion R) W Y ω) :=
    ColdStepLinear.caseMean_linear_local hW hodd hresp hR.hasExpansions hn.coarse_floor (hotCoreSites R W) W ⟨Y, ω⟩ y
      fun f => (i n (hotCaseGround R W ⟨Y, ω⟩) (Or.inr (hotCaseGround_of_live hZ hR (gr hR) hn hl)) y f).1
  refine
    { hull_linear := fun n _ hn y W Y ω hl => (hull n hn y W Y ω hl).1
      hull_reads := fun n _ hn y W Y ω hl => (hull n hn y W Y ω hl).2
      hull_borel := b hR hL
      cold_gauge := (g hR hL).1
      hull_gauge := (g hR hL).2
      empty := fun n _ hn y W ω hl h => ?_ }
  · have hC : hotCoreSites R W = ∅ := Finset.subset_empty.mp hl.1.1
    have hq : (⟨∅, ω⟩ : CoarseState R n) = emptyCoarseState R := by
      unfold emptyCoarseState; congr 1
      exact funext fun z => absurd z.2 (Finset.notMem_empty _)
    show caseMean R (hotCoreSites R W) W ⟨∅, ω⟩ (caseResponse A W y h) =
      caseMean R ∅ W (emptyCoarseState R) (caseResponse A W y h)
    rw [hC, hq]
end

noncomputable section
open ColdStepAtMirrorFrames Estimates
def blockFrameExcess (S : StepSetup) : TopLevelFamily := fun _ Y V =>
  frameDensity false S.params.coupling S.anchorRadius S.coupling S.frameReach Y V
def blockMeanLinearPart (S : StepSetup) : TopLevelFamily := fun _ Y V =>
  (coldHalfLawOf S).expectationOf ((coldHalfLawOf S).linearBlockPart Y) V
def blockMeanIncrement (S : StepSetup) : TopLevelFamily := fun _ Y V =>
  (coldHalfLawOf S).expectationOf ((coldHalfLawOf S).blockIncrement Y) V
def blockConditionalMean (S : StepSetup) (h : LocalDensity) : TopLevelFamily :=
  conditionalExpansionMean false S.params.coupling S.anchorRadius S.ballRadius S.coupling S.frameReach S.barrierFn
    (localFamilyOfDensity S.density) (localFamilyOfDensity h)
def blockMeanScoreTails (S : StepSetup) : TopLevelFamily := fun _ Y V =>
  ∑ i : Fin 4, ∑ back : Bool, (coldHalfLawOf S).expectationOf ((coldHalfLawOf S).scoreRemainderAt (cellBond Y i back)) V
variable {S : StepSetup}
def frameTerm (A : ResponseSetup S) : LocalDensity :=
  densityOfTopFamily S.params.side S.depth fun F Y V => -(A.coeff / S.coupling) * blockFrameExcess S F Y V
def linearTerm (A : ResponseSetup S) : LocalDensity :=
  densityOfTopFamily S.params.side S.depth fun F Y V => A.coeff / S.coupling * blockMeanLinearPart S F Y V
def incrementTerm (A : ResponseSetup S) : LocalDensity :=
  densityOfTopFamily S.params.side S.depth fun F Y V => A.coeff * blockMeanIncrement S F Y V
def remainderTerm (A : ResponseSetup S) : LocalDensity :=
  densityOfTopFamily S.params.side S.depth (blockConditionalMean S A.totalRemainder)
def scoreTailTerm (A : ResponseSetup S) : LocalDensity := densityOfTopFamily S.params.side S.depth fun F Y V =>
    -(S.params.coupling / 2 * A.coeff * (S.coupling ^ 2)⁻¹) * blockMeanScoreTails S F Y V
def gasTerm (A : ResponseSetup S) : LocalDensity := fun n Y V =>
  if h : n = 0 then 0 else
    haveI : NeZero n := ⟨h⟩
    gasTermAtBlock A (coldCaseGround S V) Y (constOneWeight _)
def totalRemainderOfTerms (A : ResponseSetup S) : LocalDensity := fun n Y V =>
  frameTerm A n Y V + linearTerm A n Y V + remainderTerm A n Y V + scoreTailTerm A n Y V + gasTerm A n Y V

open StepCosts BlockAverages
variable {R : StepSetup}
def blockConstantTerm (A : ResponseSetup R) (n : ℕ) (Y : TorusSite n) : ℝ :=
  if h : n = 0 then 0 else
    haveI : NeZero n := ⟨h⟩
    ∑ y ∈ TorusLumps.sitesInBlocks R.params.side {Y},
      A.cold (n * R.params.side) y (trivialField (n * R.params.side)) (constOneWeight _) - 6 * A.coeff / R.coupling
def imageOfOneAtBlockStatement : Prop := AtEveryControlledStep fun T R A => T.ColdStepHolds → ∀ (n : ℕ) [NeZero n],
    R.params.n₀ ≤ n → ∀ (Y : TorusSite n) (V : TorusField n), IsCold R.params.threshold V → A.coldStep n Y V
    (constOneWeight _) = A.coeff * levelShare R.params.coupling R.params.side (R.depth + 1) Finset.univ Y V +
    frameTerm A n Y V + incrementTerm A n Y V + densityOfTopFamily R.params.side R.depth
    (blockConditionalMean R A.siteRemainder) n Y V + scoreTailTerm A n Y V + gasTerm A n Y V + blockConstantTerm A n Y

variable {n : ℕ}
def torusBondInFrame (R : StepSetup) (c : TorusBond n) :
    (torusFrame R.params.side R.depth n).Site (torusFrame R.params.side R.depth n).top × Fin 4 :=
  (torusSiteInFrame (torusFrame R.params.side R.depth n) (torusFrame R.params.side R.depth n).top c.1, c.2)
def coldHalfDensity (R : StepSetup) [NeZero n] (V : TorusField n) :
    StepVariable (finiteCells (torusFrame R.params.side R.depth n)) → ℝ :=
  ballDensity (coldHalfLawOf R).radialWeight ((coldHalfLawOf R).exponent (coldTopField R V))
structure BondScoreAboveCold (R : StepSetup) [NeZero n] (V : TorusField n) (c : TorusBond n) : Prop where
  eq_at_point : ∀ k : StepVariable (finiteCells (torusFrame R.params.side R.depth n)), (∀ b, ‖k b‖ < R.ballRadius) →
    bondScore R.params R.coupling (coldFieldAboveFrames R V k) V (coldChartSetting R V).bases c =
      bondFit R.params (coldFieldAboveFrames R V k) V (coldChartSetting R V).bases c -
          3 / (2 * R.params.coupling * R.coupling) -
        (R.coupling ^ 2)⁻¹ * (coldHalfLawOf R).scoreRemainderAt (torusBondInFrame R c) k (coldTopField R V)
  fit_integrable : MeasureTheory.Integrable fun k =>
    bondFit R.params (coldFieldAboveFrames R V k) V (coldChartSetting R V).bases c * coldHalfDensity R V k
  remainder_integrable : MeasureTheory.Integrable fun k =>
    (coldHalfLawOf R).scoreRemainderAt (torusBondInFrame R c) k (coldTopField R V) * coldHalfDensity R V k
end

set_option linter.unusedVariables false
open BlockAverages BlockOffsets in
theorem gasBlock_sum_le {R : StepSetup} {A : ResponseSetup R} {n : ℕ} [NeZero n]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hNear : WeightsCloseToBlockMeans) (hodd : Odd R.params.side) (hc : 0 ≤ R.params.coupling)
    (hcoeff : |A.coeff| ≤ 2) (Y : TorusSite n) (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n))
    (score : (Fin 4 → ℤ) → ℝ) (a b t : ℝ) {x : (Fin 4 → ℤ) → E} {z : Fin 4 → E}
    (hsite : ∀ o ∈ centredCube R.params.side, ‖x o‖ ≤ (a + score o) * t * weightNorm R.params.side R.depth h)
    (hbond : ∀ i, ‖z i‖ ≤ 2 * (b * t)) : ‖(∑ o ∈ centredCube R.params.side, x o) +
      (R.params.coupling / 2 * A.coeff * blockMean R.params.side (R.depth + 1) n Y h) • (∑ i, z i)‖ ≤
      ((R.params.side : ℝ) ^ 4 * a + ∑ o ∈ centredCube R.params.side, score o +
        8 * R.params.coupling * b) * t * weightNorm R.params.side R.depth h := by
  let S := weightNorm R.params.side R.depth h
  have hterm : |R.params.coupling / 2 * A.coeff * blockMean R.params.side (R.depth + 1) n Y h| ≤
      R.params.coupling * S := by
    have hsup : |blockMean R.params.side (R.depth + 1) n Y h| ≤ S :=
      ((hNear R.params.side hodd (R.depth + 1) n Y).1 h).trans (le_max_left _ _)
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ R.params.coupling / 2 by positivity)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hcoeff (by positivity)) hsup (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  have hsum := norm_sum_le_of_le _ hsite
  rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, card_centredCube hodd] at hsum
  push_cast at hsum
  have hb : ‖∑ i, z i‖ ≤ 8 * (b * t) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hbond i).trans_eq (by simp; ring))
  refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
  exact (add_le_add hsum (mul_le_mul hterm hb (norm_nonneg _) ((abs_nonneg _).trans hterm))).trans_eq
    (by unfold S; ring)
end YangMills.Construction.ResponseInTheExpansion
