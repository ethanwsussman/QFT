import YangMills.Polymers.Contours.DensitiesOfASetting
import YangMills.Polymers.Contours.ColdRenormalizationStep
import YangMills.Polymers.Contours.StepAtFixedParameters
import YangMills.Polymers.Contours.MarkedIntegralsOfAStep
import YangMills.Polymers.Contours.SharesAreACurvatureFamily
namespace YangMills.Construction.ClusterExpansionOfAStep
open TorusLumps ColdStepAtMirrorFrames
def ExpansionDensityBoundsOfColdStep : Prop :=
  ∀ ℓ : TorusLumps.StepParameters, ℓ.Admissible → ℓ.n₁ = (ℓ.side : ℝ) ^ (1 / 640 : ℝ) →
    ∀ (t : ℕ) (a ρA ρ lam x δ₂ Ct Cs CE e₀ : ℝ) (p : ℝ → ℝ) (f : LocalFamily) (u s τ : TopLevelFamily)
      (g : LocalDensity), 0 ≤ e₀ →
      ColdStepDensityConditions a ρA ρ lam x ℓ.threshold ℓ.rt (ℓ.rt / 2 ^ 10) δ₂ ℓ.E ℓ.E₃ Ct Cs CE ℓ.side t ℓ.n₀
        p f u s τ →
      IsSmallDensity ℓ e₀ g → HasLimitSecondDeriv (densityOfTopFamily ℓ.side t s) ∧
      ExpansionDensityBounds ℓ Cs CE (Ct * x * Real.exp (-(δ₂ / 8 * frameRadius x))) (2 * e₀) x
        (densityOfTopFamily ℓ.side t u) (densityOfTopFamily ℓ.side t s) (densityOfTopFamily ℓ.side t τ) g
end YangMills.Construction.ClusterExpansionOfAStep
namespace YangMills.Construction.TorusLumps
open TorusFields
noncomputable def densitiesLessMultiple (u s τ g a : LocalDensity) (b : ℝ) : LocalDensity :=
  fun n y W => sumOfFour u s τ g n y W - b * a n y W
structure ColdExpansionHypotheses (ℓ : StepParameters) (t : ℕ) (x b Cs CE ε e Na : ℝ) (Dp : TorusFunctional)
    (u s τ g a : LocalDensity) : Prop where
  admissible : ℓ.Admissible
  densityBounds : ExpansionDensityBounds ℓ Cs CE ε e x u s τ g
  positive : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ V : TorusField n, IsCold ℓ.threshold V → 0 < Dp n V
  log_eq : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ V : TorusField n, IsCold ℓ.threshold V →
    ∑ y, centered (sumOfFour u s τ g) n y V = Real.log (Dp n V) - Real.log (Dp n (trivialField n)) +
        x * actionAtLevel ℓ.coupling ℓ.side (t + 1) Finset.univ V
  family : IsCurvatureFamily ℓ (weightGrowthSup ℓ.rt ℓ.n₁ * Na) a
  sum_eq_action : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ V : TorusField n, IsCold ℓ.threshold V →
    ∑ y, centered a n y V = actionAtLevel ℓ.coupling ℓ.side (t + 1) Finset.univ V
  form_sum : HasCurvatureForm (sumOfFour u s τ g) b
  form_family : HasCurvatureForm a 1
  abs_b_le : |b| ≤ baseConstant Cs ℓ.rt
  Cs_nonneg : 0 ≤ Cs
  CE_nonneg : 0 ≤ CE
  Na_nonneg : 0 ≤ Na
  x_nonneg : 0 ≤ x
  ε_nonneg : 0 ≤ ε
  e_nonneg : 0 ≤ e
  E_eq : ℓ.E = 4 * expansionConstant Cs Na ℓ.rt ℓ.n₁
  E_le : ℓ.E ≤ ℓ.E₃
  small : CE * x ^ (-(1 / 2 : ℝ)) * weightGrowthSup ℓ.rt ℓ.n₁ + 2 * ε + 2 * e ≤ ℓ.E / 64
def ColdExpansionOfDensities : Prop := ∀ (ℓ : StepParameters) (t : ℕ) (x b Cs CE ε e Na : ℝ)
    (Dp : TorusFunctional) (u s τ g a : LocalDensity), ColdExpansionHypotheses ℓ t x b Cs CE ε e Na Dp u s τ g a →
    ColdExpansion ℓ (t + 1) (x - b) Dp (densitiesLessMultiple u s τ g a b)
open BlockAverages ColdStepAtMirrorFrames
def TopFamilyOnTori : Prop :=
  ∀ (ℓ : StepParameters), ℓ.Admissible → ∀ (t : ℕ) (s : ℝ) (g : TopLevelFamily), ℓ.threshold ≤ s →
    (IsLocalDensity ℓ.side t ℓ.n₀ s g → IsAdmissibleDensity ℓ (densityOfTopFamily ℓ.side t g)) ∧
    (∀ e : ℕ → ℕ → ℝ, ColdStepAtMirrorFrames.DerivDecay ℓ.side t ℓ.n₀ s g e →
      TorusLumps.DerivDecay ℓ (densityOfTopFamily ℓ.side t g) e) ∧
    (∀ e : ℕ → ℝ, IsLocalOnTori ℓ.side t ℓ.n₀ s g e → LocalComparison ℓ (densityOfTopFamily ℓ.side t g) e) ∧
    (∀ e : ℕ → ℝ, IsLocalOnTori ℓ.side t ℓ.n₀ s (centredFamily g) e →
      LocalComparison ℓ (centeredFamily (densityOfTopFamily ℓ.side t g)) e) ∧
    ∀ (b b' : LatticeBond) (X X' : imaginaryQuaternions) (n : ℕ), ℓ.n₀ ≤ n →
      mixedDeriv (densityOfTopFamily ℓ.side t g n 0) (trivialField n)
          ![bondFrom 0 b, bondFrom 0 b'] ![X, X'] =
        secondDerivAtUniform g ℓ.side t n b b' X X'

def CurvatureCoefficientOfSum : Prop :=
  ∀ ℓ : StepParameters, ℓ.Admissible → ∀ (Cs CE ε e x : ℝ) (u s τ g : LocalDensity), 0 ≤ Cs → 0 ≤ CE → 0 ≤ ε →
    0 ≤ e → 0 < x → ExpansionDensityBounds ℓ Cs CE ε e x u s τ g → HasLimitSecondDeriv s →
    SumInvariantUnderIsometries ℓ (sumOfFour u s τ g) →
    CE * x ^ (-(1 / 2 : ℝ)) + (ε + e) * potentialWeightSum ℓ.rt ℓ.n₁ ≤ 1 →
    HasCurvatureForm (sumOfFour u s τ g) (curvatureCoefficient (sumOfFour u s τ g)) ∧
    |curvatureCoefficient (sumOfFour u s τ g)| ≤ baseConstant Cs ℓ.rt ∧
    |curvatureCoefficient (sumOfFour u s τ g) - curvatureCoefficient u| ≤
      CE * x ^ (-(1 / 2 : ℝ)) + (ε + e) * potentialWeightSum ℓ.rt ℓ.n₁
end YangMills.Construction.TorusLumps
noncomputable section
namespace YangMills.Construction.StepSettings
open TorusFields TorusLumps StepCosts
theorem StepSetup.OnParameters.exists_fixed_setup {R : StepSetup}
    {T : RenormalizationStepParameters.ParameterAssignment} {y : ℝ} (h : R.OnParameters T y) :
    ∃ t x x' D f Λ Dq Φ φ, R = ⟨T.stepParameters y, t, x, x', D, f, Λ, Dq, Φ, φ, T.ρA, T.cutoff⟩ := by
  refine ⟨R.depth, R.coupling, R.nextCoupling, R.functional, R.density, R.labels,
    R.labelWeight, R.clusterFactor, R.siteDensity, ?_⟩
  rw [← h.params_eq, ← h.anchorRadius_eq, ← h.barrierFn_eq]

section
open BlockAverages ColdStepAtMirrorFrames
open scoped Classical
variable (R : StepSetup)
/- The normalizing constant only needs the number of free coordinates
in a reference block. No formula for this cardinality is required. -/
def ChartBondCount.isTree (L : ℕ) (e : (Fin 4 → Fin L) × Fin 4) : Prop :=
  let offset := fun i => ((e.1 i : ℕ) : ℤ) - ((L : ℤ) - 1) / 2
  offset e.2 ≠ ((L : ℤ) - 1) / 2 ∧ ∀ l, e.2 < l → offset l = 0
def chartBondCount (L : ℕ) : ℕ := (Finset.univ.filter fun e => ¬ ChartBondCount.isTree L e).card
theorem chartBondCount_pos {L : ℕ} (hL : Odd L) : 0 < chartBondCount L := by
  obtain ⟨q, rfl⟩ := hL; let o : Fin 4 → Fin (2 * q + 1) := fun _ => ⟨2 * q, by omega⟩
  refine Finset.card_pos.mpr ⟨(o, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => h.1 ?_⟩⟩
  change ((2 * q : ℕ) : ℤ) - (((2 * q + 1 : ℕ) : ℤ) - 1) / 2 = (((2 * q + 1 : ℕ) : ℤ) - 1) / 2; omega
def StepSetup.coldBlockConstant (lam : ℝ) : ℝ := (R.gaussianLogMass lam + Real.log (haarRadialDensity 0)) *
    chartBondCount R.params.side + 4 * logPartitionGap (R.params.coupling * R.coupling)
def coldInteractionDensity (lam : ℝ) : LocalDensity := densityOfTopFamily R.params.side R.depth
    (interactionFamily R.params.coupling R.anchorRadius R.ballRadius lam R.coupling R.frameReach R.barrierFn
      (localFamilyOfDensity R.density))
def coldExpansionDensity : LocalDensity := densityOfTopFamily R.params.side R.depth
    (expansionFamily R.params.coupling R.anchorRadius R.ballRadius R.coupling R.frameReach R.barrierFn
      (localFamilyOfDensity R.density))
def coldFrameDensity : LocalDensity :=
  densityOfTopFamily R.params.side R.depth (frameFamily R.params.coupling R.anchorRadius R.coupling R.frameReach)
end

open Classical in
def ChartBondCountPerBlock : Prop := ∀ (L n : ℕ) [NeZero L] [NeZero n], Odd L → 2 ≤ n → ∀ Y : TorusSite n,
    ((chartBonds L n).filter fun b => parentBlock L b.1 = Y).card = chartBondCount L

open RenormalizationStepParameters
def ColdImageFactorsThroughColdStep : Prop :=
  AtSmallStepRate fun T => T.ColdStepHolds → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ S : StepSetup, S.OnParameters T y →
    ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ U : TorusField n, IsCold (9 / 8 * T.threshold) U →
      (coldChartSetting S U).IsAdmissible ∧ ∀ Y : TorusSite n, (coldChartSetting S U).blockActivity T.lam Y +
          S.coupling * levelShare S.params.coupling S.params.side (S.depth + 1) Finset.univ Y U -
          S.coldBlockConstant T.lam =
          coldInteractionDensity S T.lam n Y U + coldExpansionDensity S n Y U + coldFrameDensity S n Y U

open ShareFamilies
variable (S : StepSetup)
def StepSetup.imageDensity (lam : ℝ) : LocalDensity :=
  sumOfFour (coldInteractionDensity S lam) (coldExpansionDensity S) (coldFrameDensity S) S.blockDensity
def StepSetup.couplingShift (lam : ℝ) : ℝ := curvatureCoefficient (S.imageDensity lam)
def StepSetup.shiftedCoupling (lam : ℝ) : ℝ := S.coupling - S.couplingShift lam
def StepSetup.renormalizedDensity (lam : ℝ) : LocalDensity :=
  densitiesLessMultiple (coldInteractionDensity S lam) (coldExpansionDensity S) (coldFrameDensity S) S.blockDensity
    (levelShareFamily S.params.coupling S.params.side (S.depth + 1)) (S.couplingShift lam)
end YangMills.Construction.StepSettings
end

namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames StepSettings RenormalizationStepParameters TorusLumps
def ImageColdExpansion.ImageHasColdExpansion : Prop :=
  ∃ rt₀ : ChainParameters → ℝ, (∀ c, 0 < rt₀ c) ∧ ∀ T : ParameterAssignment, T.Admissible → T.ColdStepHolds →
    T.rt ≤ rt₀ T.toChainParameters →
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → R.IsSymmetricWeight →
      ColdExpansion R.params (R.depth + 1) (R.shiftedCoupling T.lam) (kernelImage R.params R.coupling R.functional)
          (R.renormalizedDensity T.lam) ∧
        |R.shiftedCoupling T.lam - R.coupling| ≤ 2 * R.params.B
end YangMills.Construction

namespace YangMills.Construction.ClusterExpansionOfAStep
def ImageCarriesItsNumber : Prop := ∃ rt₀ : RenormalizationStepParameters.ChainParameters → ℝ, (∀ c, 0 < rt₀ c) ∧
    ∀ T : RenormalizationStepParameters.ParameterAssignment, T.Admissible → T.ColdStepHolds →
    T.rt ≤ rt₀ T.toChainParameters →
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSettings.StepSetup, R.OnParameters T y → R.IsSymmetricWeight →
      TorusLumps.ColdExpansionHypotheses R.params R.depth R.coupling (R.couplingShift T.lam) T.Cs T.CE
        (T.Ct * R.coupling * Real.exp (-(T.δc / 8 * R.frameReach)))
        (2 * Real.exp (-(T.gasRate * R.coupling / 2))) (TorusLumps.maxOfFirstFour T.N)
        (TorusLumps.kernelImage R.params R.coupling R.functional)
        (StepSettings.coldInteractionDensity R T.lam) (StepSettings.coldExpansionDensity R)
        (StepSettings.coldFrameDensity R) R.blockDensity
        (ShareFamilies.levelShareFamily T.coupling T.side (R.depth + 1)) ∧
      |R.couplingShift T.lam - TorusLumps.curvatureCoefficient (StepSettings.coldInteractionDensity R T.lam)| ≤
        T.CE * R.coupling ^ (-(1 / 2 : ℝ)) + (T.Ct * R.coupling * Real.exp (-(T.δc / 8 * R.frameReach)) +
            2 * Real.exp (-(T.gasRate * R.coupling / 2))) * TorusLumps.potentialWeightSum T.rt T.n₁

open TorusLumps StepSettings RenormalizationStepParameters ShareFamilies ImageColdExpansion
theorem imageHasColdExpansion_of (hnum : ImageCarriesItsNumber) (hcold : ColdExpansionOfDensities) :
    ImageHasColdExpansion := by
  obtain ⟨rt₀, hrt₀, h⟩ := hnum; refine ⟨rt₀, hrt₀, fun T hT hC hr => ?_⟩
  obtain ⟨y₀, hy⟩ := h T hT hC hr; refine ⟨y₀, fun y hy₀ R hR hA => ?_⟩
  have H := (hy y hy₀ R hR hA).1
  have hcoupling : R.params.coupling = T.coupling := congrArg TorusLumps.StepParameters.coupling hR.params_eq
  have hrenorm : R.renormalizedDensity T.lam = densitiesLessMultiple (coldInteractionDensity R T.lam)
      (coldExpansionDensity R) (coldFrameDensity R) R.blockDensity
      (levelShareFamily T.coupling T.side (R.depth + 1)) (R.couplingShift T.lam) := by
    rw [StepSetup.renormalizedDensity, hcoupling, hR.side_eq]
  refine ⟨?_, ?_⟩
  · exact hrenorm.symm ▸ hcold _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H
  have hb := H.abs_b_le.trans (baseConstant_le_expansionConstant (n₁ := R.params.n₁) H.Cs_nonneg H.Na_nonneg)
  rw [StepSetup.shiftedCoupling, abs_sub_comm, sub_sub_cancel]
  refine hb.trans ((le_of_eq ?_).trans (le_mul_of_one_le_left H.admissible.B_pos.le (by norm_num)))
  rw [hR.params_eq]; rfl
end YangMills.Construction.ClusterExpansionOfAStep

namespace YangMills.Construction.ShareFamilies
def LevelSharesHaveUnitCurvatureForm : Prop := ∀ T : RenormalizationStepParameters.ParameterAssignment,
    T.Admissible → ∀ t : ℕ, TorusLumps.HasCurvatureForm (levelShareFamily T.coupling T.side (t + 1)) 1
end YangMills.Construction.ShareFamilies
