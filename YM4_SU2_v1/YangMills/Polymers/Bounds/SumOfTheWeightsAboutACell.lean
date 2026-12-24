import YangMills.Foundations.Analysis.CoordinateNormBalls
import YangMills.Minimizers.Chains.CellDistanceSums
import YangMills.Polymers.Bounds.LawsAndDerivativesAboveFrames
import YangMills.Polymers.LowOrderPartitionSums
import YangMills.Gibbs.DerivativesAlongAList
noncomputable section
namespace YangMills.Construction.ConvexObservables
open MeasureTheory YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
def normalizedBallLaw {ι : Type} [Fintype ι] (r : ℝ → ℝ) (Ψ : BondField ι → ℝ) : Measure (BondField ι) :=
  volume.withDensity fun η => ENNReal.ofReal (ballDensity r Ψ η / ∫ ζ, ballDensity r Ψ ζ)
def cellsDiameter {F : BlockFrame} {M : ℕ} (Z : Fin M → F.Cell) : ℕ :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => cellSupDist (Z i) (Z j)
end YangMills.Construction.ConvexObservables

namespace YangMills.Construction.CellCounting
open YangMills.Construction.BlockAverages
def BondsPerCellBounded : Prop := ∀ L : ℕ, Odd L → ∃ N : ℕ, ∀ F : BlockFrame, F.blockSide = L → ∀ (ι : Type) [Fintype ι]
    (j : ι → F.Site F.depth × Fin 4), Function.Injective j → ∀ z : F.Cell,
      (Finset.univ.filter fun b => enclosingCell (j b).1 = z).card ≤ N

def SitesPerCellLePow : Prop :=
  ∀ (F : BlockFrame) (S : Finset F.Cell), Odd F.blockSide → (∀ i, 2 ≤ F.extent i) → ∀ z : F.Cell,
    (Finset.univ.filter fun y : ↥(sitesOfCells S F.depth) => enclosingCell y.1 = z).card ≤ F.blockSide ^ 4

def ExpDecaySumBounded : Prop := ∀ (N : ℕ) (κ : ℝ), 0 < κ → ∃ W : ℝ, 0 ≤ W ∧ ∀ (F : BlockFrame)
    (ι : Type) [Fintype ι] (y : ι → F.Cell), (∀ z, (Finset.univ.filter fun b => y b = z).card ≤ N) →
    ∀ z : F.Cell, ∑ b, Real.exp (-(κ * (cellSupDist (y b) z : ℝ))) ≤ W
end YangMills.Construction.CellCounting

namespace YangMills.Construction.Cumulants
open BlockAverages ColdStepAtMirrorFrames
def cumulantFromMoments {ι : Type} [Fintype ι] (r : ℝ → ℝ) (Ψ : BondField ι → ℝ) {M : ℕ} (H : Fin M →
    BondField ι → ℝ) : ℝ := ∑ π : Finpartition (Finset.univ : Finset (Fin M)), (-1 : ℝ) ^ (π.parts.card - 1) *
    ((π.parts.card - 1).factorial : ℝ) * ∏ J ∈ π.parts, ballExpectation r Ψ fun η => ∏ l ∈ J, H l η
def sizeConstantSum (Cq : ℕ → ℝ) (M : ℕ) : ℝ := 1 + ∑ q ∈ Finset.range (2 * M + 1), Cq q
theorem sizeConstantSum_mono {C : ℕ → ℝ} (hC : ∀ q, 0 ≤ C q) {M N : ℕ} (hM : M ≤ N) :
    sizeConstantSum C M ≤ sizeConstantSum C N :=
  add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.2 (show 2 * M + 1 ≤ 2 * N + 1 by omega)) (fun q _ _ => hC q))
theorem le_sizeConstantSum {C : ℕ → ℝ} (hC : ∀ q, 0 ≤ C q) {q M : ℕ} (h : q ≤ 2 * M) : C q ≤ sizeConstantSum C M :=
  (Finset.single_le_sum (f := C) (fun q _ => hC q)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).trans (le_add_of_nonneg_left zero_le_one)
end YangMills.Construction.Cumulants
namespace YangMills.Construction.ResponseInTheExpansion.SecondOrderSlotMean
open BlockAverages ColdStepAtMirrorFrames Interpolation Cumulants ConvexObservables
variable {F : BlockFrame}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem one_le_sizeConstantSum {C : ℕ → ℝ} (hC : ∀ q, 0 ≤ C q) (M : ℕ) : 1 ≤ sizeConstantSum C M :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => hC q)
structure SizedObservable (ρ x κ : ℝ) (r : ℝ → ℝ) (Ψ : BondField ι → ℝ) (y : ι → F.Cell) (C : ℕ → ℝ) (a : ℝ)
    (Z : F.Cell) (G : BondField ι → ℝ) : Prop where
  smooth : ContDiffOn ℝ 1 G {η | ∀ b, ‖η b‖ < ρ}
  hasLocalSize : HasLocalSize ρ r Ψ C x κ a (fun b => (cellSupDist (y b) Z : ℝ)) G
  amplitude_nonneg : 0 ≤ a
  constants_nonneg : ∀ q, 0 ≤ C q
def CumulantBoundsHold (ρ x κ T₀ : ℝ) (r : ℝ → ℝ) (Ψ : BondField ι → ℝ) (y : ι → F.Cell) : Prop :=
  ∀ (M : ℕ) (H : Fin M → BondField ι → ℝ) (Z : Fin M → F.Cell) (hh : Fin M → ℝ) (C : Fin M → ℕ → ℝ),
    2 ≤ M → M ≤ 9 → (∀ i, SizedObservable ρ x κ r Ψ y (C i) (hh i) (Z i) (H i)) →
    |cumulantFromMoments r Ψ H| ≤ T₀ * (∏ i, (sizeConstantSum (C i) M * hh i)) * Real.exp (-(κ / 8 * cellsDiameter Z))
end YangMills.Construction.ResponseInTheExpansion.SecondOrderSlotMean
namespace YangMills.Construction.Cumulants
open BlockAverages ColdStepAtMirrorFrames
def cumulantDecayBound : Prop := ∀ (N : ℕ) (κ lam : ℝ), 0 < κ → 0 < lam → ∃ T : ℝ, 0 ≤ T ∧ ∀ (F : BlockFrame)
    (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → F.Cell) (R x : ℝ) (p : ℝ → ℝ) (Ψ : BondField ι → ℝ)
    (K : ι → ι → ℝ), 0 < R → 0 < x → IsCutoff R p → (∀ z, (Finset.univ.filter fun b => y b = z).card ≤ N) →
    IsUniformlyConvexDecaying R (x * lam / 4) κ (fun b b' => (cellSupDist (y b) (y b') : ℝ)) Ψ K →
    ResponseInTheExpansion.SecondOrderSlotMean.CumulantBoundsHold R x κ T (cutoffFactor R p) Ψ y

variable {ι : Type} [Fintype ι]
def ballThirdCumulant (r : ℝ → ℝ) (Ψ f g h : BondField ι → ℝ) : ℝ := ballExpectation r Ψ
    (fun η => f η * g η * h η) - ballExpectation r Ψ (fun η => f η * g η) * ballExpectation r Ψ h -
    ballExpectation r Ψ (fun η => f η * h η) * ballExpectation r Ψ g - ballExpectation r Ψ (fun η => g η * h η) *
    ballExpectation r Ψ f + 2 * (ballExpectation r Ψ f * ballExpectation r Ψ g * ballExpectation r Ψ h)
def lowOrderCumulantFormulas : Prop := ∀ (ι : Type) [Fintype ι] (r : ℝ → ℝ) (Ψ : BondField ι → ℝ),
    (∀ H : Fin 2 → BondField ι → ℝ, cumulantFromMoments r Ψ H = ballCovariance r Ψ (H 0) (H 1)) ∧
    ∀ H : Fin 3 → BondField ι → ℝ, cumulantFromMoments r Ψ H = ballThirdCumulant r Ψ (H 0) (H 1) (H 2)
end YangMills.Construction.Cumulants
namespace YangMills.Construction.ResponseInTheExpansion.SecondOrderSlotMean
open BlockAverages ColdStepAtMirrorFrames Interpolation Cumulants ConvexObservables
variable {F : BlockFrame}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {ρ x κ T₀ : ℝ} {r : ℝ → ℝ} {Ψ : BondField ι → ℝ} {y : ι → F.Cell}
theorem abs_ballCovariance_le (cb : CumulantBoundsHold ρ x κ T₀ r Ψ y)
    (he : ∀ H : Fin 2 → BondField ι → ℝ, cumulantFromMoments r Ψ H = ballCovariance r Ψ (H 0) (H 1))
    {C₀ C₁ : ℕ → ℝ} {a₀ a₁ : ℝ} {Z₀ Z₁ : F.Cell} {G₀ G₁ : BondField ι → ℝ}
    (o₀ : SizedObservable ρ x κ r Ψ y C₀ a₀ Z₀ G₀) (o₁ : SizedObservable ρ x κ r Ψ y C₁ a₁ Z₁ G₁) :
    |ballCovariance r Ψ G₀ G₁| ≤ T₀ * ((sizeConstantSum C₀ 2 * a₀) * (sizeConstantSum C₁ 2 * a₁)) *
      Real.exp (-(κ / 8 * cellsDiameter ![Z₀, Z₁])) := by
  have := cb 2 ![G₀, G₁] ![Z₀, Z₁] ![a₀, a₁] ![C₀, C₁] le_rfl (by norm_num) (fun i => by fin_cases i; exacts [o₀, o₁])
  rw [he] at this; simpa [Fin.prod_univ_two] using this
theorem abs_ballThirdCumulant_le (cb : CumulantBoundsHold ρ x κ T₀ r Ψ y)
    (he : ∀ H : Fin 3 → BondField ι → ℝ, cumulantFromMoments r Ψ H = ballThirdCumulant r Ψ (H 0) (H 1) (H 2))
    {C₀ C₁ C₂ : ℕ → ℝ} {a₀ a₁ a₂ : ℝ} {Z₀ Z₁ Z₂ : F.Cell} {G₀ G₁ G₂ : BondField ι → ℝ}
    (o₀ : SizedObservable ρ x κ r Ψ y C₀ a₀ Z₀ G₀) (o₁ : SizedObservable ρ x κ r Ψ y C₁ a₁ Z₁ G₁)
    (o₂ : SizedObservable ρ x κ r Ψ y C₂ a₂ Z₂ G₂) :
    |ballThirdCumulant r Ψ G₀ G₁ G₂| ≤ T₀ * ((sizeConstantSum C₀ 3 * a₀) * (sizeConstantSum C₁ 3 * a₁) *
      (sizeConstantSum C₂ 3 * a₂)) * Real.exp (-(κ / 8 * cellsDiameter ![Z₀, Z₁, Z₂])) := by
  have := cb 3 ![G₀, G₁, G₂] ![Z₀, Z₁, Z₂] ![a₀, a₁, a₂] ![C₀, C₁, C₂] (by norm_num) (by norm_num)
    (fun i => by fin_cases i; exacts [o₀, o₁, o₂])
  rw [he] at this; simpa [Fin.prod_univ_three] using this
end YangMills.Construction.ResponseInTheExpansion.SecondOrderSlotMean

namespace YangMills.Construction.Cumulants
open Finset YangMills.Construction.ColdStepAtMirrorFrames
theorem lowOrderCumulantFormulas_holds : lowOrderCumulantFormulas := by
  intro ι _ r Ψ
  refine ⟨fun H => ?_, fun H => ?_⟩ <;> unfold cumulantFromMoments
  · change ∑ π : Finpartition (univ : Finset (Fin 2)), partitionWeight
      (fun J => ballExpectation r Ψ fun η => ∏ l ∈ J, H l η) π.parts = _
    rw [mobiusMomentPolynomialTwo]
    unfold ballCovariance; simp (disch := decide +kernel) only [prod_insert, prod_singleton]
  · change ∑ π : Finpartition (univ : Finset (Fin 3)), partitionWeight
      (fun J => ballExpectation r Ψ fun η => ∏ l ∈ J, H l η) π.parts = _
    rw [mobiusMomentPolynomialThree]; unfold ballThirdCumulant
    simp (disch := decide +kernel) only [prod_insert, prod_singleton, mul_assoc]
end YangMills.Construction.Cumulants

namespace YangMills.Construction.BondIntegration
open YangMills.Construction.ColdStepAtMirrorFrames MeasureTheory
def bondDivergence (z : BondVector → BondVector) (v : BondVector) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ z v (EuclideanSpace.single i 1)) i
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def bondBasis (i : Fin 3) : BondVector := EuclideanSpace.single i 1
theorem sum_smul_bondBasis (v : BondVector) : ∑ i, v i • bondBasis i = v := by
  ext k; simp [bondBasis, Finset.sum_apply, Pi.single_apply]
def bondCoord (b : ι) (z : BondVector → BondVector) (i : Fin 3) (η : BondField ι) : ℝ := z (η b) i
theorem fderiv_bondCoord_apply (b : ι) {z : BondVector → BondVector} (i : Fin 3)
    (η : BondField ι) (hz : ContDiffAt ℝ 1 z (η b)) (e : BondField ι) :
    fderiv ℝ (bondCoord b z i) η e = (fderiv ℝ z (η b) (e b)) i := by
  have hd := (hz.differentiableAt one_ne_zero).hasFDerivAt.comp η
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => BondVector) b).hasFDerivAt
  exact DFunLike.congr_fun ((EuclideanSpace.proj i : BondVector →L[ℝ] ℝ).hasFDerivAt.comp η hd).fderiv e
theorem bondDivergence_of_hasCompactSupport (b : ι) {z : BondVector → BondVector}
    {u : BondField ι → ℝ} (hz : ∀ η ∈ tsupport u, ContDiffAt ℝ 1 z (η b)) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    Integrable (fun η => fderiv ℝ u η (bondVariation b (z (η b))) + bondDivergence z (η b) * u η) ∧
    ∫ η, (fderiv ℝ u η (bondVariation b (z (η b))) + bondDivergence z (η b) * u η) = 0 := by
  let v (i) := bondVariation b (bondBasis i); let f := bondCoord b z
  have hf (η) (hη : η ∈ tsupport u) (i) : ContDiffAt ℝ 1 (f i) η :=
    (EuclideanSpace.proj i : BondVector →L[ℝ] ℝ).contDiff.contDiffAt.comp η
      ((hz η hη).comp η (contDiff_apply ℝ (fun _ => BondVector) b).contDiffAt)
  let H i := f i * u
  have hH (i) : ContDiff ℝ 1 (H i) := contDiff_iff_contDiffAt.mpr fun η => by
    by_cases hη : η ∈ tsupport u
    · exact (hf η hη i).mul hu.contDiffAt
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hη (tsupport_mul_subset_right h))
  have hi (i) : Integrable (fun η => fderiv ℝ (H i) η (v i)) :=
    (((hH i).continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((show HasCompactSupport (H i) from hc.mul_left).fderiv_apply ℝ (v i))
  have hsum (η : BondField ι) :
      fderiv ℝ u η (bondVariation b (z (η b))) + bondDivergence z (η b) * u η = ∑ i, fderiv ℝ (H i) η (v i) := by
    by_cases hη : η ∈ tsupport u
    · have e : bondVariation b (z (η b)) = ∑ i, z (η b) i • v i := by
        let S := ContinuousLinearMap.single ℝ (fun _ : ι => BondVector) b
        change S (z (η b)) = ∑ i, z (η b) i • S (bondBasis i)
        simp only [← map_smul, ← map_sum, sum_smul_bondBasis]
      rw [e, map_sum, bondDivergence, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show H i = f i * u from rfl,
        fderiv_mul ((hf η hη i).differentiableAt one_ne_zero) (hu.differentiable one_ne_zero η)]
      simp only [f, v, map_smul, smul_eq_mul, add_apply, _root_.smul_apply, fderiv_bondCoord_apply b i η (hz η hη)]
      simp [bondCoord, bondBasis, bondVariation, mul_comm]
    · have hu0 := notMem_tsupport_iff_eventuallyEq.mp hη
      have h0 (i) := notMem_tsupport_iff_eventuallyEq.mp
        (show η ∉ tsupport (H i) from fun h => hη (tsupport_mul_subset_right h))
      simp [hu0.fderiv_eq, hu0.eq_of_nhds]
      exact (Finset.sum_eq_zero fun i _ => by rw [(h0 i).fderiv_eq]; simp).symm
  simp only [hsum]; refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ (f := fun i η => fderiv ℝ (H i) η (v i)) (fun i _ => hi i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℝ)) (g := H i) (v := v i) (by simp) (by simpa using hi i)
    (by simpa using (hH i).continuous.integrable_of_hasCompactSupport (show HasCompactSupport (H i) from hc.mul_left))
    (fun _ _ => differentiableAt_const _) (fun x _ => (hH i).differentiable one_ne_zero x)
theorem integral_bondDivergence_of_hasCompactSupport (b : ι) {z : BondVector → BondVector}
    {u : BondField ι → ℝ} (hz : ContDiff ℝ 1 z) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    ∫ η, (fderiv ℝ u η (bondVariation b (z (η b))) + bondDivergence z (η b) * u η) = 0 :=
  (bondDivergence_of_hasCompactSupport b (fun _ _ => hz.contDiffAt) hu hc).2

open scoped RealInnerProductSpace
def radialCutoffSlope (p : ℝ → ℝ) (v e : BondVector) : ℝ := deriv p ‖v‖ * ‖v‖⁻¹ * ⟪v, e⟫
def fieldDerivative (b : ι) (z : BondVector → BondVector) (H : BondField ι → ℝ) (η : BondField ι) : ℝ :=
  bondPartialDeriv H b η (z (η b))
def fieldScore (p : ℝ → ℝ) (Ψ : BondField ι → ℝ) (b : ι) (z : BondVector → BondVector) (η : BondField ι) : ℝ :=
  bondPartialDeriv Ψ b η (z (η b)) + radialCutoffSlope p (η b) (z (η b)) - bondDivergence z (η b)

def integrationByPartsAlongFieldStatement : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : ℝ) (p : ℝ → ℝ)
    (Ψ G : BondField ι → ℝ) (b : ι) (v : BondVector → BondVector), 0 < R → IsCutoff R p → ContDiff ℝ 1 Ψ →
    (∀ η : BondField ι, (∀ b, ‖η b‖ ≤ R) → ContDiffAt ℝ 1 G η) → (∀ e, ‖e‖ ≤ R → ContDiffAt ℝ 1 v e) → Integrable
    (fun η => G η * fieldScore p Ψ b v η * ballDensity (cutoffFactor R p) Ψ η) ∧ ∫ η, fieldDerivative b v G η *
    ballDensity (cutoffFactor R p) Ψ η = ∫ η, G η * fieldScore p Ψ b v η * ballDensity (cutoffFactor R p) Ψ η
end YangMills.Construction.BondIntegration

namespace YangMills.Construction.IteratedDerivative
variable {ι B T : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
def variableDirection (T : Type) [NormedAddCommGroup T] (u : ι → B) : (ι → B) × T := (u, 0)
def parameterDirections (ι B : Type) [NormedAddCommGroup B] {T : Type} (l : List T) : List ((ι → B) × T) :=
  l.map fun u => (0, u)
def rayGradientSum (f : (ι → B) × T → ℝ) (Q : Finset ι) (p : (ι → B) × T) : ℝ :=
  ∑ b ∈ Q, ∫ v in (0 : ℝ)..1, fderiv ℝ f (v • p.1, p.2) (Pi.single b (p.1 b), 0)
structure RayGradientBounds (f : (ι → B) × T → ℝ) (Q : Finset ι) (η : ι → B) (tl : List T) (A : ι → ℝ)
    (D : ι → ι → ℝ) : Prop where
  value_le : |derivAlong (rayGradientSum f Q) (parameterDirections ι B tl) (η, 0)| ≤
    ∑ b ∈ Q, ‖η b‖ * (A b + ∑ b', ‖η b'‖ * D b b')
  deriv_le : ∀ (b₀ : ι) (e : B),
    |derivAlong (rayGradientSum f Q) (parameterDirections ι B tl ++ [variableDirection T (Pi.single b₀ e)]) (η, 0)| ≤
      ‖e‖ * (∑ b ∈ Q, ‖η b‖ * D b b₀ + if b₀ ∈ Q then A b₀ + ∑ b', ‖η b'‖ * D b₀ b' else 0)
def RayGradientSumSmoothAndBounded : Prop :=
  ∀ (ι B T : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ B] [FiniteDimensional ℝ T]
    (f : (ι → B) × T → ℝ) (Q : Finset ι) (η : ι → B) (tl : List T),
    (∀ v ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ((tl.length + 3 : ℕ) : WithTop ℕ∞) f (v • η, 0)) →
    ContDiffAt ℝ ((tl.length + 2 : ℕ) : WithTop ℕ∞) (rayGradientSum f Q) (η, 0) ∧
    (∀ (A : ι → ℝ) (D : ι → ι → ℝ), (∀ b b', 0 ≤ D b b') →
      (∀ (b : ι) (e : B), |derivAlong f (parameterDirections ι B tl ++ [variableDirection T (Pi.single b e)]) (0, 0)| ≤
        ‖e‖ * A b) →
      (∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ (b b' : ι) (e e' : B),
        |derivAlong f (variableDirection T (Pi.single b' e') :: (parameterDirections ι B tl ++
          [variableDirection T (Pi.single b e)])) (v • η, 0)| ≤ ‖e‖ * ‖e'‖ * D b b') →
      RayGradientBounds f Q η tl A D) ∧
    (tl = [] → ∀ (D : ι → ι → ℝ) (H : ι → ι → ι → ℝ), (∀ b b', 0 ≤ D b b') → (∀ b b' b'', 0 ≤ H b b' b'') →
      (∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ (b b' : ι) (e e' : B),
        |derivAlong f [variableDirection T (Pi.single b' e'), variableDirection T (Pi.single b e)] (v • η, 0)| ≤
          ‖e‖ * ‖e'‖ * D b b') →
      (∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ (b b' b'' : ι) (e e' e'' : B),
        |derivAlong f [variableDirection T (Pi.single b'' e''), variableDirection T (Pi.single b' e'),
          variableDirection T (Pi.single b e)] (v • η, 0)| ≤ ‖e‖ * ‖e'‖ * ‖e''‖ * H b b' b'') →
      ∀ (b₁ b₂ : ι) (e₁ e₂ : B),
        |derivAlong (rayGradientSum f Q) [variableDirection T (Pi.single b₂ e₂), variableDirection T (Pi.single b₁ e₁)]
          (η, 0)| ≤ ‖e₁‖ * ‖e₂‖ * (∑ b ∈ Q, ‖η b‖ * H b b₁ b₂ +
            (if b₁ ∈ Q then D b₁ b₂ else 0) + if b₂ ∈ Q then D b₂ b₁ else 0))

open BlockAverages ColdStepAtMirrorFrames Interpolation
variable {F : BlockFrame}
def rotatedEval {k : ℕ} (G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ) (V : F.GaugeField F.top)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (p : StepVariable (finiteCells F) × (Fin k → ℝ)) : ℝ :=
  G p.1 (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X p.2) V)
def parameterBasis (k : ℕ) : List (Fin k → ℝ) := List.ofFn fun i => Pi.single i 1
open Classical in
def pointDirections {l k : ℕ} (b : Fin l → (FrameChordBond F))
    (u : Fin l → EuclideanSpace ℝ (Fin 3)) : List (StepVariable (finiteCells F) × (Fin k → ℝ)) :=
  List.ofFn fun i => variableDirection (Fin k → ℝ) (Pi.single (b i) (u i))
open scoped Topology
open BondIntegration
def translateAlongPair (V : F.GaugeField F.top) (c : Fin 2 → F.Site F.top × Fin 4) (X : Fin 2 → imaginaryQuaternions)
    (r : Fin 2 → ℝ) : F.GaugeField F.top := leftTranslate (ColdStepAtMirrorFrames.bondSpread c X r) V
def vectorFieldDerivSingle (Z : F.GaugeField F.top → BondVector → BondVector) (V : F.GaugeField F.top)
    (c : Fin 2 → F.Site F.top × Fin 4) (X : Fin 2 → imaginaryQuaternions) (l : Fin 2) (v : BondVector) : BondVector :=
  bondDeriv (fun V' => Z V' v) V (fun _ : Fin 1 => c l) (fun _ => X l)
def vectorFieldDerivPair (Z : F.GaugeField F.top → BondVector → BondVector) (V : F.GaugeField F.top)
    (c : Fin 2 → F.Site F.top × Fin 4) (X : Fin 2 → imaginaryQuaternions) (v : BondVector) : BondVector :=
  bondDeriv (fun V' => Z V' v) V c X
def movingFieldRemainder (G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ)
    (Z : (FrameChordBond F) → F.GaugeField F.top → BondVector → BondVector) (V : F.GaugeField F.top)
    (c : Fin 2 → F.Site F.top × Fin 4) (X : Fin 2 → imaginaryQuaternions) (η : StepVariable (finiteCells F)) : ℝ :=
  ∑ b, (fieldDerivative b (vectorFieldDerivSingle (Z b) V c X 0)
      (fun ζ => bondDeriv (G ζ) V (fun _ : Fin 1 => c 1) (fun _ => X 1)) η +
    fieldDerivative b (vectorFieldDerivSingle (Z b) V c X 1)
      (fun ζ => bondDeriv (G ζ) V (fun _ : Fin 1 => c 0) (fun _ => X 0)) η +
    fieldDerivative b (vectorFieldDerivPair (Z b) V c X) (fun ζ => G ζ V) η)
def MovingFieldSecondDeriv : Prop :=
  ∀ (F : BlockFrame) (V : F.GaugeField F.top) (G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ)
    (Z : (FrameChordBond F) → F.GaugeField F.top → BondVector → BondVector) (D : F.GaugeField F.top → ℝ)
    (c : Fin 2 → F.Site F.top × Fin 4) (X : Fin 2 → imaginaryQuaternions) (η : StepVariable (finiteCells F)),
    (∀ᶠ ζ in 𝓝 η, ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (rotatedEval G V c X) (ζ, 0)) →
    (∀ b, ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (fun r => Z b (translateAlongPair V c X r) (η b)) 0) →
    (∀ᶠ r in 𝓝 (0 : Fin 2 → ℝ), D (translateAlongPair V c X r) =
      ∑ b, bondPartialDeriv (fun ζ => G ζ (translateAlongPair V c X r)) b η (Z b (translateAlongPair V c X r) (η b))) →
    bondDeriv D V c X =
      (∑ b, fieldDerivative b (Z b V) (fun ζ => bondDeriv (G ζ) V c X) η) + movingFieldRemainder G Z V c X η
end YangMills.Construction.IteratedDerivative

set_option linter.unusedSectionVars false
namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames Interpolation
namespace IteratedDerivative.MixedDerivAlong
open scoped Classical
variable {F : BlockFrame}
def paramEmbed {l k : ℕ} (b : Fin l → (FrameChordBond F)) (u : Fin l → EuclideanSpace ℝ (Fin 3)) :
    (Fin (l + k) → ℝ) →L[ℝ] StepVariable (finiteCells F) × (Fin k → ℝ) :=
  ContinuousLinearMap.prod
    (∑ i, (ContinuousLinearMap.single ℝ (fun _ : (FrameChordBond F) => EuclideanSpace ℝ (Fin 3)) (b i)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (l + k) => ℝ) (Fin.castAdd k i)).smulRight (u i)))
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (l + k) => ℝ) (Fin.natAdd l i))
theorem paramEmbed_fst {l k : ℕ} (b : Fin l → (FrameChordBond F)) (u : Fin l → EuclideanSpace ℝ (Fin 3))
    (τ : Fin (l + k) → ℝ) : open Classical in
    (paramEmbed b u τ).1 = ∑ i, τ (Fin.castAdd k i) • Pi.single (b i) (u i) := by simp [paramEmbed]
theorem jointDisplacement_eq_comp {l k : ℕ} (G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ)
    (η : StepVariable (finiteCells F))
    (V : F.GaugeField F.top) (b : Fin l → (FrameChordBond F)) (u : Fin l → EuclideanSpace ℝ (Fin 3))
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) :
    jointDisplacement G η V b u c X = fun τ => rotatedEval G V c X ((η, 0) + paramEmbed b u τ) := funext fun τ => by
  simp only [jointDisplacement, rotatedEval, displacedPoint, Prod.fst_add, Prod.snd_add, zero_add,
    paramEmbed_fst, Pi.single_smul'] <;> rfl
-- Smooth
variable (n : ℕ)
abbrev CoordSlot (F : BlockFrame) (n : ℕ) : Type := Fin (n + 2) × (FrameChordBond F) × Fin 3
variable {q : ℕ}
/-- A single coordinate list suffices to recover smoothness of the full rotated evaluation. -/
theorem contDiffAt_rotatedEval_of_coordinateTest {k : ℕ} {order : ℕ} (V : F.GaugeField F.top)
    (G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ)
    (η : StepVariable (finiteCells F)) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (e : CoordSlot F n ≃ Fin q)
    (htest : ContDiffAt ℝ (order : ℕ) (jointDisplacement G η V
      (fun i => (e.symm i).2.1) (fun i => EuclideanSpace.single (e.symm i).2.2 (1 : ℝ)) c X) 0) :
    ContDiffAt ℝ (order : ℕ) (rotatedEval G V c X) (η, 0) := by
  -- The test covers all coordinates. A continuous linear section lifts any nearby point.
  let L := paramEmbed (F := F) (k := k) (fun i => (e.symm i).2.1)
    (fun i => EuclideanSpace.single (e.symm i).2.2 (1 : ℝ))
  have hL : Function.Surjective L := fun p => by
    refine ⟨Fin.append (fun i => if (e.symm i).1 = 0 then p.1 (e.symm i).2.1 (e.symm i).2.2 else 0) p.2,
      Prod.ext ?_ (funext fun i => ?_)⟩
    · simp only [L, paramEmbed_fst, Fin.append_left]
      rw [Equiv.sum_comp e.symm (fun s : CoordSlot F n => (if s.1 = 0 then p.1 s.2.1 s.2.2 else 0) •
        (Pi.single s.2.1 (EuclideanSpace.single s.2.2 (1 : ℝ)) : StepVariable (finiteCells F)))]
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single (0 : Fin (n + 2))]
      · simpa only [if_true, bondBasisVector, bondVariation] using (eq_sum_bondBasisVector p.1).symm
      · intro r hr; simp [hr]
    · simp [L, paramEmbed, Fin.append_right]
  obtain ⟨R, hR⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  have section_eq (p) : L (R p) = p := by change (L.comp R) p = p; rw [hR, ContinuousLinearMap.id_apply]
  rw [jointDisplacement_eq_comp] at htest
  have he : rotatedEval G V c X = fun p => rotatedEval G V c X ((η, 0) + L (R (p - (η, 0)))) :=
    funext fun p => by rw [section_eq, add_comm, sub_add_cancel]
  rw [he]
  exact ContDiffAt.comp (g := fun τ => rotatedEval G V c X ((η, 0) + L τ))
    (f := fun p => R (p - (η, 0))) (η, 0) (by simpa only [sub_self, map_zero] using htest)
      ((R.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt)
theorem contDiffAt_rotatedEval {k : ℕ} (V : F.GaugeField F.top) (G : StepVariable (finiteCells F) →
    F.GaugeField F.top → ℝ) (η : StepVariable (finiteCells F)) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k →
    imaginaryQuaternions) (hne : Nonempty (FrameChordBond F)) (hk : ∀ (l : ℕ) (b : Fin l → (FrameChordBond F))
    (u : Fin l → EuclideanSpace ℝ (Fin 3)), 2 ≤ l → (∀ i, ‖u i‖ = 1) → ContDiffAt ℝ ((l + k : ℕ) : WithTop ℕ∞)
    (jointDisplacement G η V b u c X) 0) : ContDiffAt ℝ (n : WithTop ℕ∞) (rotatedEval G V c X) (η, 0) := by
  let e := Fintype.equivFin (CoordSlot F n)
  have hcard : n + 2 ≤ Fintype.card (CoordSlot F n) := by
    have h1 : 0 < Fintype.card (FrameChordBond F) := Fintype.card_pos
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left (n + 2) (show 1 ≤ Fintype.card (FrameChordBond F) * 3 by omega)]
  have h1 := hk _ (fun i => (e.symm i).2.1) (fun i => EuclideanSpace.single (e.symm i).2.2 (1 : ℝ))
    (by omega) (fun i => by simp)
  exact contDiffAt_rotatedEval_of_coordinateTest n V G η c X e
    (h1.of_le (by exact_mod_cast (show n ≤ Fintype.card (CoordSlot F n) + k by omega)))
end IteratedDerivative.MixedDerivAlong
end YangMills.Construction
end

namespace YangMills.Construction.Estimates
open MeasureTheory
open BlockAverages ColdStepAtMirrorFrames BondIntegration Cumulants ConvexObservables Interpolation
open ResponseInTheExpansion.SecondOrderSlotMean in
def FieldCovarianceBound (N : ℕ) (κ μ T : ℝ) : Prop := 0 ≤ T ∧
      ∀ (F : BlockFrame) (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → F.Cell) (ρ t : ℝ)
        (χ : ℝ → ℝ) (Ψ : BondField ι → ℝ) (K : ι → ι → ℝ),
        0 < ρ → 0 < t → IsCutoff ρ χ → (∀ c, (Finset.univ.filter fun b => y b = c).card ≤ N) →
        IsUniformlyConvexDecaying ρ (t * μ / 4) κ (fun b b' => (cellSupDist (y b) (y b') : ℝ)) Ψ K →
        ∀ (A H : BondField ι → ℝ) (v : ι → BondVector → BondVector) (Y Z : F.Cell)
          (CA CH : ℕ → ℝ) (a h s : ℝ) (u : ι → ℝ),
          0 ≤ s → (∀ b, 0 ≤ u b) → SizedObservable ρ t κ (cutoffFactor ρ χ) Ψ y CA a Y A →
          SizedObservable ρ t κ (cutoffFactor ρ χ) Ψ y CH h Z H →
          (∀ b, SizedObservable ρ t κ (cutoffFactor ρ χ) Ψ y CH (s * u b) (y b) (fieldScore χ Ψ b (v b))) →
          (∀ b e, ‖e‖ < ρ → ‖v b e‖ ≤ s * u b / Real.sqrt t) → (∀ b e, ‖e‖ ≤ ρ → ContDiffAt ℝ 1 (v b) e) →
          (∀ η : BondField ι, (∀ b, ‖η b‖ ≤ ρ) → ContDiffAt ℝ 1 A η) →
          (∀ η : BondField ι, (∀ b, ‖η b‖ ≤ ρ) → ContDiffAt ℝ 1 H η) →
          Integrable (fun η => (∑ b, fieldDerivative b (v b) H η) * ballDensity (cutoffFactor ρ χ) Ψ η) ∧
          Integrable (fun η => A η * (∑ b, fieldDerivative b (v b) H η) * ballDensity (cutoffFactor ρ χ) Ψ η) ∧
          |ballCovariance (cutoffFactor ρ χ) Ψ A (fun η => ∑ b, fieldDerivative b (v b) H η)| ≤
            T * sizeConstantSum CA 3 * sizeConstantSum CH 3 * (sizeConstantSum CH 3 * a * h * s *
                  (∑ b, u b * Real.exp (-(κ / 8 * cellsDiameter ![Y, Z, y b]))))
def CovarianceWithFieldDerivativeDecay : Prop :=
  ∀ (N : ℕ) (κ μ : ℝ), 0 < κ → 0 < μ → ∃ T : ℝ, FieldCovarianceBound N κ μ T
end YangMills.Construction.Estimates
namespace YangMills.Construction.CellCounting
open Finset BlockAverages
variable {F : BlockFrame}
theorem expDecaySumBounded_holds : ExpDecaySumBounded := fun N κ hκ => by
  refine ⟨N * CellDistanceSums.expCellCount (κ / 2),
    mul_nonneg (Nat.cast_nonneg _) (CellDistanceSums.expCellCount_pos (half_pos hκ)).le, @fun F ι _ y hy z => ?_⟩
  classical
  let f (c : F.Cell) := Real.exp (-(κ * (cellSupDist c z : ℝ)))
  have hfib := CellDistanceSums.sum_comp_le_mul_sum_of_fibres univ (univ.image y) y f N
    (fun _ => (Real.exp_pos _).le) (fun b hb => mem_image_of_mem y hb) (fun c _ => hy c)
  refine hfib.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  simpa only [f, neg_mul] using CellDistanceSums.sum_exp_neg_dist_le hκ (univ.image y) z
end YangMills.Construction.CellCounting
open MeasureTheory YangMills.Construction.ColdStepAtMirrorFrames
namespace YangMills.Construction.ConvexObservables
theorem aestronglyMeasurable_of_continuousOn_ae_open {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {ν : Measure E} {O : Set E} (hO : IsOpen O) (hae : ∀ᵐ x ∂ν, x ∈ O) {f : E → ℝ}
    (hf : ContinuousOn f O) : AEStronglyMeasurable f ν := by
  have h := hf.aestronglyMeasurable (μ := ν) hO.measurableSet; rwa [Measure.restrict_eq_self_of_ae_mem hae] at h
theorem normalizedBallLaw_of_integrable_ballDensity {ι : Type} [Fintype ι] {r : ℝ → ℝ}
    {Ψ : BondField ι → ℝ} {U : Set (BondField ι)}
    (hD : ∀ η, 0 ≤ ballDensity r Ψ η) (hI : Integrable (ballDensity r Ψ)) (hZ : 0 < ∫ η, ballDensity r Ψ η)
    (hs : ∀ η, ballDensity r Ψ η ≠ 0 → η ∈ U) : IsProbabilityMeasure (normalizedBallLaw r Ψ) ∧
    (∀ f : BondField ι → ℝ, ∫ η, f η ∂normalizedBallLaw r Ψ = ballExpectation r Ψ f) ∧
    (∀ f : BondField ι → ℝ, Integrable f (normalizedBallLaw r Ψ) ↔ Integrable fun η => f η * ballDensity r Ψ η) ∧
    ∀ᵐ η ∂normalizedBallLaw r Ψ, η ∈ U := by
  set Z := ∫ η, ballDensity r Ψ η with hZdef
  have hg : AEMeasurable (fun η => ENNReal.ofReal (ballDensity r Ψ η / Z)) volume :=
    (hI.aemeasurable.div_const Z).ennreal_ofReal
  have hfin : ∀ᵐ η ∂volume, ENNReal.ofReal (ballDensity r Ψ η / Z) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hfun (f : BondField ι → ℝ) : (fun η => (ENNReal.ofReal (ballDensity r Ψ η / Z)).toReal • f η) =
        fun η => (f η * ballDensity r Ψ η) / Z := funext fun η => by
    rw [ENNReal.toReal_ofReal (div_nonneg (hD η) hZ.le), smul_eq_mul]; ring
  refine ⟨⟨?_⟩, fun f => ?_, fun f => ?_, ?_⟩
  · unfold normalizedBallLaw
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hI.div_const Z) (ae_of_all _ fun η => div_nonneg (hD η) hZ.le),
      integral_div, ← hZdef, div_self hZ.ne', ENNReal.ofReal_one]
  · unfold normalizedBallLaw ballExpectation
    rw [integral_withDensity_eq_integral_toReal_smul₀ hg hfin, hfun, integral_div]
  · unfold normalizedBallLaw; rw [integrable_withDensity_iff_integrable_smul₀' hg hfin, hfun]
    simpa only [div_eq_mul_inv] using integrable_mul_const_iff (μ := volume)
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hZ.ne')) (fun η => f η * ballDensity r Ψ η)
  · unfold normalizedBallLaw; rw [ae_withDensity_iff' hg]
    exact ae_of_all _ fun η hη => hs η fun he => hη (by simp [he])

def normalizedBallLawIsProbabilityStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : ℝ) (p : ℝ → ℝ) (Ψ : BondField ι → ℝ),
    0 < ρ → IsCutoff ρ p → Continuous Ψ → IsProbabilityMeasure (normalizedBallLaw (cutoffFactor ρ p) Ψ) ∧
    (∀ f : BondField ι → ℝ, ∫ η, f η ∂normalizedBallLaw (cutoffFactor ρ p) Ψ = ballExpectation (cutoffFactor ρ p) Ψ f) ∧
    (∀ f : BondField ι → ℝ, Integrable f (normalizedBallLaw (cutoffFactor ρ p) Ψ) ↔
      Integrable fun η => f η * ballDensity (cutoffFactor ρ p) Ψ η) ∧
    (∀ᵐ η ∂normalizedBallLaw (cutoffFactor ρ p) Ψ, ∀ b, ‖η b‖ < ρ) ∧
    Measurable (ballDensity (cutoffFactor ρ p) Ψ) ∧ (∀ η, 0 ≤ ballDensity (cutoffFactor ρ p) Ψ η) ∧
    Integrable (ballDensity (cutoffFactor ρ p) Ψ) ∧ 0 < ∫ η, ballDensity (cutoffFactor ρ p) Ψ η ∧
    ContinuousOn (ballDensity (cutoffFactor ρ p) Ψ) {η | ∀ b, ‖η b‖ < ρ} ∧
    (∀ η, ballDensity (cutoffFactor ρ p) Ψ η ≠ 0 ↔ ∀ b, ‖η b‖ < ρ) ∧
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → cutoffFactor ρ p v ≤ cutoffFactor ρ p u
theorem abs_ballExpectation_sub_le_of_measurableOnBalls (hLaw : normalizedBallLawIsProbabilityStatement) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ}
    {p : ℝ → ℝ} {Ψ : BondField ι → ℝ} (hρ : 0 < ρ) (hp : IsCutoff ρ p) (hΨ : Continuous Ψ)
    {f g f' g' : BondField ι → ℝ} {ε B C : ℝ} (hf' : Measurable f') (hg' : Measurable g')
    (hff : ∀ η, (∀ b, ‖η b‖ < ρ) → f η = f' η) (hgg : ∀ η, (∀ b, ‖η b‖ < ρ) → g η = g' η)
    (hfB : ∀ η, (∀ b, ‖η b‖ < ρ) → |f η| ≤ B) (hgB : ∀ η, (∀ b, ‖η b‖ < ρ) → |g η| ≤ C)
    (hε : ∀ η, (∀ b, ‖η b‖ < ρ) → |f η - g η| ≤ ε) :
    |ballExpectation (cutoffFactor ρ p) Ψ f - ballExpectation (cutoffFactor ρ p) Ψ g| ≤ ε := by
  obtain ⟨hpr, hme, -, hob, -⟩ := hLaw ι ρ p Ψ hρ hp hΨ; rw [← hme f, ← hme g]
  have hi {u v : BondField ι → ℝ} {D : ℝ} (hv : Measurable v)
      (he : ∀ η, (∀ b, ‖η b‖ < ρ) → u η = v η) (hb : ∀ η, (∀ b, ‖η b‖ < ρ) → |u η| ≤ D) :
      Integrable u (normalizedBallLaw (cutoffFactor ρ p) Ψ) :=
    Integrable.of_bound (hv.aestronglyMeasurable.congr (hob.mono fun η h => (he η h).symm)) D
      (hob.mono fun η h => (Real.norm_eq_abs _).trans_le (hb η h))
  rw [← integral_sub (hi hf' hff hfB) (hi hg' hgg hgB)]
  have h := norm_integral_le_of_norm_le_const (μ := normalizedBallLaw (cutoffFactor ρ p) Ψ) (C := ε) (f := fun η => f η - g η)
    (hob.mono fun η h => by simpa [Real.norm_eq_abs] using hε η h)
  simpa [Real.norm_eq_abs] using h
end YangMills.Construction.ConvexObservables

namespace YangMills.Construction.WeightedResponses.SumBounds
open YangMills.Construction.ConvexObservables
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def openBondBall (ι : Type) (ρ : ℝ) : Set (BondField ι) := {η | ∀ b, ‖η b‖ < ρ}
theorem isOpen_openBondBall (ρ : ℝ) : IsOpen (openBondBall ι ρ) := YangMills.isOpen_coordinateNorm_lt ρ
variable {ρ : ℝ} {p : ℝ → ℝ} {Ψ : BondField ι → ℝ}
structure BallLawFacts (ρ : ℝ) (p : ℝ → ℝ) (Ψ : BondField ι → ℝ) : Prop where
  isProbability : IsProbabilityMeasure (normalizedBallLaw (cutoffFactor ρ p) Ψ)
  integral_eq : ∀ f : BondField ι → ℝ,
    ∫ η, f η ∂normalizedBallLaw (cutoffFactor ρ p) Ψ = ballExpectation (cutoffFactor ρ p) Ψ f
  integrable_iff : ∀ f : BondField ι → ℝ, Integrable f (normalizedBallLaw (cutoffFactor ρ p) Ψ) ↔
    Integrable fun η => f η * ballDensity (cutoffFactor ρ p) Ψ η
  ae_mem_ball : ∀ᵐ η ∂normalizedBallLaw (cutoffFactor ρ p) Ψ, ∀ b, ‖η b‖ < ρ
theorem aestronglyMeasurable_of_continuousOn (hL : BallLawFacts ρ p Ψ) {g : BondField ι → ℝ}
    (hg : ContinuousOn g (openBondBall ι ρ)) : AEStronglyMeasurable g (normalizedBallLaw (cutoffFactor ρ p) Ψ) :=
  ConvexObservables.aestronglyMeasurable_of_continuousOn_ae_open (isOpen_openBondBall ρ) hL.ae_mem_ball hg
end YangMills.Construction.WeightedResponses.SumBounds
