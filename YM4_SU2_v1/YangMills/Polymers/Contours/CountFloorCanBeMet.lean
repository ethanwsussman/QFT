import YangMills.Polymers.Contours.LocalSharesAndCosts
import YangMills.Polymers.Frames.ExpansionOfAFamilyOnTori
noncomputable section
section
namespace YangMills.Construction.TorusLumps
open BlockAverages LumpContours
open TorusFields hiding unitStep
def BondKernelLocality : Prop := ∀ (P : StepParameters), P.Admissible →
    ∀ (n n' : ℕ) [NeZero n] [NeZero n'], 16 ≤ n → 16 ≤ n' →
    ∀ (W : TorusField (n * P.side)) (W' : TorusField (n' * P.side))
      (y : (stepBlockFrame P.side n).Cell) (y' : (stepBlockFrame P.side n').Cell),
      FieldsAgreeNear W W' (cellCentreOnTorus P.side y) (cellCentreOnTorus P.side y') (3 * P.side) →
      ((baseSitesAt P.baseDepth (fineHotLumps P (fineLevelField P n W)) y).card =
          (baseSitesAt P.baseDepth (fineHotLumps P (fineLevelField P n' W')) y').card ∧
        ∀ z ∈ centredCube P.side, siteAtOffset y z ∈ baseSitesAt P.baseDepth (fineHotLumps P (fineLevelField P n W)) y ↔
          siteAtOffset y' z ∈ baseSitesAt P.baseDepth (fineHotLumps P (fineLevelField P n' W')) y') ∧
      ∀ (i : Fin 4) (b : (stepBlockFrame P.side n).Cell → (stepBlockFrame P.side n).Site 0)
        (b' : (stepBlockFrame P.side n').Cell → (stepBlockFrame P.side n').Site 0) (z₀ z₁ : Fin 4 → ℤ),
        z₀ ∈ centredCube P.side → z₁ ∈ centredCube P.side → b y = siteAtOffset y z₀ → b' y' = siteAtOffset y' z₀ →
        b (y + unitStep 1 i) = siteAtOffset (y + unitStep 1 i) z₁ →
        b' (y' + unitStep 1 i) = siteAtOffset (y' + unitStep 1 i) z₁ →
        FieldsAgreeNear W W' (cellCentreOnTorus P.side (y + unitStep 1 i))
          (cellCentreOnTorus P.side (y' + unitStep 1 i)) (3 * P.side) →
        contourMean P.baseDepth (fineHotLumps P (fineLevelField P n W)) b (fineLevelField P n W) (y, i) =
          contourMean P.baseDepth (fineHotLumps P (fineLevelField P n' W')) b' (fineLevelField P n' W') (y', i)

def BlockDataIsLocal : Prop :=
  ∀ (ℓ : StepParameters), ℓ.Admissible → ∀ (n n' : ℕ) [NeZero n] [NeZero n'], 16 ≤ n → 16 ≤ n' →
    ∀ (W : (stepBlockFrame ℓ.side n).GaugeField 0) (W' : (stepBlockFrame ℓ.side n').GaugeField 0)
      (y : (stepBlockFrame ℓ.side n).Cell) (y' : (stepBlockFrame ℓ.side n').Cell),
      (∀ (u : Fin 4 → ℤ) (i : Fin 4), OffsetInBox (3 * ℓ.side) u → OffsetInBox (3 * ℓ.side) (u + Pi.single i 1) →
        W (siteAtOffset y u) i = W' (siteAtOffset y' u) i) →
      ∀ (S : Finset ((stepBlockFrame ℓ.side n).Site 0)) (S' : Finset ((stepBlockFrame ℓ.side n').Site 0)),
        (∀ u, OffsetInBox (3 * ℓ.side) u → (siteAtOffset y u ∈ S ↔ siteAtOffset y' u ∈ S')) →
        (baseSitesAt ℓ.baseDepth (hotLumps ℓ.grid ℓ.threshold S W) y).card =
            (baseSitesAt ℓ.baseDepth (hotLumps ℓ.grid ℓ.threshold S' W') y').card ∧
        ∀ z ∈ centredCube ℓ.side, siteAtOffset y z ∈ baseSitesAt ℓ.baseDepth (hotLumps ℓ.grid ℓ.threshold S W) y ↔
          siteAtOffset y' z ∈ baseSitesAt ℓ.baseDepth (hotLumps ℓ.grid ℓ.threshold S' W') y'

def KernelGaugeInvariance : Prop :=
  ∀ (ℓ : StepParameters), ℓ.Admissible → ∀ (n : ℕ) [NeZero n] (g : TorusSite n → UnitQuaternion)
    (W : TorusField (n * ℓ.side)) (V : TorusField n),
    fineHotLumps ℓ (fineLevelField ℓ n (gaugeTransform (blockConstantGauge ℓ.side g) W)) =
        fineHotLumps ℓ (fineLevelField ℓ n W) ∧
    baseChoices ℓ (fineLevelField ℓ n (gaugeTransform (blockConstantGauge ℓ.side g) W)) =
        baseChoices ℓ (fineLevelField ℓ n W) ∧
    ∀ x : ℝ, (∀ b ∈ baseChoices ℓ (fineLevelField ℓ n W), ∀ c : (stepBlockFrame ℓ.side n).Cell × Fin 4,
        bondKernel ℓ x (fineLevelField ℓ n (gaugeTransform (blockConstantGauge ℓ.side g) W))
            (coarseLevelField ℓ n (gaugeTransform g V)) b c =
          bondKernel ℓ x (fineLevelField ℓ n W) (coarseLevelField ℓ n V) b c) ∧
      averagedKernel ℓ x (fineLevelField ℓ n (gaugeTransform (blockConstantGauge ℓ.side g) W))
          (coarseLevelField ℓ n (gaugeTransform g V)) =
        averagedKernel ℓ x (fineLevelField ℓ n W) (coarseLevelField ℓ n V)
end YangMills.Construction.TorusLumps

namespace YangMills.Construction.TorusFields
def TorusIsometry.scaledLift (L : ℕ) (g : TorusIsometry) : TorusIsometry :=
  ⟨g.axisPerm, g.axisSign, fun i => (L : ℤ) * g.offset i, g.axisSign_unit⟩
end YangMills.Construction.TorusFields
namespace YangMills.Construction.TranslationKernel
open TorusFields
def translation (v : Fin 4 → ℤ) : TorusIsometry := ⟨1, fun _ => 1, fun i => - v i, fun _ => Or.inl rfl⟩
theorem translation_transports {m : ℕ} (v : Fin 4 → ℤ) (W : TorusField m) :
    (translation v).Transports W (TorusFields.translate (siteOfInt v) W) := fun x k => by
  have e : (translation v).mapSite x + siteOfInt v = x := funext fun i => by
    simp [TorusIsometry.mapSite, translation, siteOfInt]
  simp only [translation, if_true, ← Equiv.Perm.inv_def, inv_one, Equiv.Perm.one_apply]
  show W ((translation v).mapSite x + siteOfInt v) k = W x k; rw [e]
theorem scaledLift_translation (L : ℕ) (v : Fin 4 → ℤ) :
    (translation v).scaledLift L = translation fun i => (L : ℤ) * v i := by
  simp [TorusIsometry.scaledLift, translation]
end YangMills.Construction.TranslationKernel
namespace YangMills.Construction.TorusLumps
open BlockAverages LumpContours TorusFields
def IsometriesPreserveAveragedKernel : Prop := ∀ (ℓ : StepParameters), ℓ.Admissible → ∀ (x : ℝ) (n : ℕ)
    [NeZero n], ℓ.n₀ ≤ n → ∀ (g : TorusIsometry) (W W' : TorusField (n * ℓ.side)) (V V' : TorusField n),
    (g.scaledLift ℓ.side).Transports W W' → g.Transports V V' → averagedKernel ℓ x (fineLevelField ℓ n W')
    (coarseLevelField ℓ n V') = averagedKernel ℓ x (fineLevelField ℓ n W) (coarseLevelField ℓ n V)

def BaseChoicesNonempty : Prop := ∀ (ℓ : StepParameters), ℓ.Admissible → 11 * 2 ^ 12 * ℓ.baseDepth <
    ℓ.side → ∀ (n : ℕ) [NeZero n] (W : (stepBlockFrame ℓ.side n).GaugeField 0), (baseChoices ℓ W).Nonempty

def CouplingFloorExists : Prop := ∀ (c : ℝ) (L : ℕ) (rt : ℝ), 0 < c → ∃ y₀ : ℝ, ∀ x : ℝ, y₀ ≤ x →
    L ≤ clusterRange x ∧ (2 ^ 16 + 2 ^ 7 * rt) * (clusterRange x : ℝ) ^ 4 ≤ c * x

def PolynomialBelowExponential : Prop := ∀ (a κ B : ℝ) (p q : ℕ), 0 < κ → 0 < B → ∃ y₀ : ℝ, 1 ≤ y₀ ∧
    ∀ x : ℝ, y₀ ≤ x → ∀ k : ℕ, (clusterRange x : ℝ) / B ≤ k → a * x ^ p * ((k : ℝ) + 1) ^ q * Real.exp (-(κ * k)) ≤ 1

def ExpansionBasicBounds : Prop :=
  ∀ (ℓ : StepParameters) (t : ℕ) (x : ℝ) (D : TorusFunctional) (f : LocalDensity) (Λ : LabelSpace)
    (Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ)
    (Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ)
    (φ : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ),
    ℓ.Admissible → 1 ≤ ℓ.E → 0 < x → 4 * ℓ.n₀ + 2 ^ 16 ≤ clusterRange x → ColdExpansion ℓ t x D f →
    HullExpansion ℓ t x D f Λ Dq Φ φ →
    (∀ (n : ℕ) [NeZero n], ℓ.n₀ ≤ n → ∀ (y : TorusSite n) (W : TorusField n), IsCold ℓ.threshold W →
      |centered f n y W| ≤ ℓ.E) ∧
    (∀ (n : ℕ) [NeZero n], IsBlockTorusSide ℓ n → ∀ (W : TorusField n) (Y : Finset (TorusSite n))
      (ω : Y → Λ.Ω) (y : TorusSite n), IsHullState ℓ (clusterRange x) W Y →
      (∀ X ∈ chainComponents (clusterRange x) Y, Φ n W Y ω X ≠ 0) →
      (∀ z ∈ Y, (clusterRange x : ℝ) / 4 ≤ supDist y z) → |φ n y W Y ω| ≤ 2 * ℓ.E) ∧
    (∀ (n : ℕ) [NeZero n], IsBlockTorusSide ℓ n → ∀ W : TorusField n,
      D n W ≤ D n (trivialField n) * 2 ^ Fintype.card (TorusSite n) * Real.exp (2 * ℓ.E * Fintype.card (TorusSite n)))

open MeasureTheory
def KernelImageIsDensity : Prop :=
  ∀ (P : StepParameters), P.Admissible → ∀ (t : ℕ) (x : ℝ) (D : TorusFunctional), 0 < x →
    4 * P.n₀ + 2 ^ 16 ≤ clusterRange x → HasExpansion P t x D → ∀ (n : ℕ) [NeZero n], P.n₀ ≤ n →
      (∀ V : TorusField n, Integrable (fun W : TorusField (n * P.side) => D (n * P.side) W *
        averagedKernel P x (readAtLevel (stepBlockFrame P.side n) 0 W)
          (readAtLevel (stepBlockFrame P.side n) 1 V)) (fieldHaar (n * P.side))) ∧
      Measurable (kernelImage P x D n) ∧ (∀ V, 0 ≤ kernelImage P x D n V) ∧
      (∀ (g : TorusSite n → UnitQuaternion) (V : TorusField n),
        kernelImage P x D n (gaugeTransform g V) = kernelImage P x D n V) ∧
      ∀ (g : TorusIsometry) (V V' : TorusField n), g.Transports V V' → kernelImage P x D n V' = kernelImage P x D n V
end YangMills.Construction.TorusLumps
namespace YangMills.Construction.BaseTranslations
open BlockAverages LumpContours StepCosts TorusFields TorusLumps
def translateBases {L n : ℕ} (v : Fin 4 → ℤ) (b : BaseChoice L n) : BaseChoice L n := fun y =>
    b (y + siteOfCoords (stepBlockFrame L n).top v) - siteOfCoords (stepBlockFrame L n).depth fun i => (L : ℤ) * v i
def TranslationPreservesBaseKernel : Prop :=
  ∀ (ℓ : StepParameters), ℓ.Admissible → ∀ (x : ℝ) (n : ℕ) [NeZero n], ℓ.n₀ ≤ n →
    ∀ (v : Fin 4 → ℤ) (W : TorusField (n * ℓ.side)) (V : TorusField n) (b : BaseChoice ℓ.side n),
      (translateBases v b ∈ baseChoices ℓ
          (fineLevelField ℓ n (TorusFields.translate (siteOfInt fun i => (ℓ.side : ℤ) * v i) W)) ↔
        b ∈ baseChoices ℓ (fineLevelField ℓ n W)) ∧
      (baseChoices ℓ (fineLevelField ℓ n (TorusFields.translate (siteOfInt fun i => (ℓ.side : ℤ) * v i) W))).card =
        (baseChoices ℓ (fineLevelField ℓ n W)).card ∧
      (b ∈ baseChoices ℓ (fineLevelField ℓ n W) → ∏ c : (stepBlockFrame ℓ.side n).Cell × Fin 4,
            bondKernel ℓ x
              (fineLevelField ℓ n (TorusFields.translate (siteOfInt fun i => (ℓ.side : ℤ) * v i) W))
              (coarseLevelField ℓ n (TorusFields.translate (siteOfInt v) V)) (translateBases v b) c =
          ∏ c : (stepBlockFrame ℓ.side n).Cell × Fin 4,
            bondKernel ℓ x (fineLevelField ℓ n W) (coarseLevelField ℓ n V) b c)
end YangMills.Construction.BaseTranslations

open scoped Quaternion
namespace YangMills.Construction.FlatHessian
open YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.BlockAverages
def quaternionI : imaginaryQuaternions := ⟨⟨0, 1, 0, 0⟩, rfl⟩
end YangMills.Construction.FlatHessian
end

namespace YangMills.Construction.TorusLumps
open BlockAverages TorusFields
def offsetSupNorm (u : Fin 4 → ℤ) : ℕ := Finset.univ.sup fun i => (u i).natAbs
def offsetTriangleDiameter (u u' : Fin 4 → ℤ) : ℕ :=
  max (max (offsetSupNorm u) (offsetSupNorm u')) (offsetSupNorm (u - u'))
def HasPolynomialGrowth (B : (Fin 4 → ℤ) × Fin 4 → imaginaryQuaternions) : Prop :=
  ∃ (K : ℝ) (p : ℕ), ∀ c, ‖B c‖ ≤ K * (1 + (offsetSupNorm c.1 : ℝ)) ^ p
def discreteGradient (φ : (Fin 4 → ℤ) → imaginaryQuaternions) (c : (Fin 4 → ℤ) × Fin 4) : imaginaryQuaternions :=
  φ (c.1 + Pi.single c.2 1) - φ c.1
open scoped Quaternion in
def SecondOrderOnSelectedTori (F : LocalDensity)
    (sampleDeriv : ℕ → ((Fin 4 → ℤ) × Fin 4) → ((Fin 4 → ℤ) × Fin 4) → imaginaryQuaternions → imaginaryQuaternions → ℝ)
    (limit : ((Fin 4 → ℤ) × Fin 4) → ((Fin 4 → ℤ) × Fin 4) → imaginaryQuaternions → imaginaryQuaternions → ℝ)
    (sizesAtLeast : ℕ → ((n : ℕ) → [NeZero n] → Prop) → Prop) : Prop :=
  (∀ (c c' : (Fin 4 → ℤ) × Fin 4) (X X' : imaginaryQuaternions),
    Filter.Tendsto (fun n : ℕ => sampleDeriv n c c' X X')
      Filter.atTop (nhds (limit c c' X X'))) ∧
  (∀ (c c' : (Fin 4 → ℤ) × Fin 4) (X X' : imaginaryQuaternions),
    limit c c' X X' = inner ℝ (X : ℍ[ℝ]) (X' : ℍ[ℝ]) * limit c c' FlatHessian.quaternionI FlatHessian.quaternionI) ∧
  (∀ (c c' : (Fin 4 → ℤ) × Fin 4) (X X' : imaginaryQuaternions), limit c c' X X' = limit c' c X' X) ∧
  (∀ A A' : Fin 4 → Fin 4 → imaginaryQuaternions, (∀ i j, A i j = - A j i) → (∀ i j, A' i j = - A' j i) →
    Summable fun cc : ((Fin 4 → ℤ) × Fin 4) × ((Fin 4 → ℤ) × Fin 4) =>
      limit cc.1 cc.2 (linearPotential A cc.1) (linearPotential A' cc.2)) ∧
  ∀ (ω : Fin 4 → Fin 4 → ℝ) (X : imaginaryQuaternions), (∀ i j, ω i j = - ω j i) → ‖X‖ = 1 → ∃ v : ℝ,
      HasSum (fun cc : ((Fin 4 → ℤ) × Fin 4) × ((Fin 4 → ℤ) × Fin 4) =>
        limit cc.1 cc.2 (linearPotential (curvatureAlong X ω) cc.1) (linearPotential (curvatureAlong X ω) cc.2)) v ∧
      ∀ ε : ℝ, 0 < ε → ∃ n₁ : ℕ, sizesAtLeast n₁ (fun n _ => ∀ V : TorusField n,
        IsAbelianWithCurvature X ω (2 * Real.pi * (1 : ℕ) / (n : ℝ) ^ 2) V → ∀ Y : TorusSite n,
          |centered F n Y V - (2 * Real.pi * (1 : ℕ) / (n : ℝ) ^ 2) ^ 2 / 2 * v| ≤
            ε * (2 * Real.pi * (1 : ℕ) / (n : ℝ) ^ 2) ^ 2)
def SecondOrderAtAbelianFields : Prop := ∀ P : StepParameters, P.Admissible →
    ∀ (C : ℝ) (F : LocalDensity), IsCurvatureFamily P C F → SecondOrderOnSelectedTori F
    (fun n c c' X X' => mixedDeriv (F n 0) (trivialField n) ![bondFrom 0 c, bondFrom 0 c'] ![X, X'])
    (secondDerivLimit F) (fun n₁ Q => ∀ n [NeZero n], n₁ ≤ n → Q n)
theorem HasPolynomialGrowth.of_affine {B : (Fin 4 → ℤ) × Fin 4 → imaginaryQuaternions}
    (A : Fin 4 → Fin 4 → imaginaryQuaternions) (e : Fin 4 → imaginaryQuaternions)
    (hB : ∀ x μ, B (x, μ) = (∑ ν, (x ν : ℝ) • A μ ν) + e μ) : HasPolynomialGrowth B := by
  refine ⟨∑ μ, (∑ ν, ‖A μ ν‖ + ‖e μ‖), 1, ?_⟩; rintro ⟨x, μ⟩
  have hx (ν) : |((x ν : ℤ) : ℝ)| ≤ offsetSupNorm x := by
    have h1 : (x ν).natAbs ≤ offsetSupNorm x := Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ ν)
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h1
  have hK : ∑ ν, ‖A μ ν‖ + ‖e μ‖ ≤ ∑ μ', (∑ ν, ‖A μ' ν‖ + ‖e μ'‖) :=
    Finset.single_le_sum (f := fun μ' => ∑ ν, ‖A μ' ν‖ + ‖e μ'‖)
      (fun _ _ => by positivity) (Finset.mem_univ μ)
  have h1 : ‖∑ ν, ((x ν : ℤ) : ℝ) • A μ ν‖ ≤ (offsetSupNorm x : ℝ) * ∑ ν, ‖A μ ν‖ := by
    refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hx ν) (norm_nonneg _)
  have hA : 0 ≤ ∑ ν, ‖A μ ν‖ := by positivity
  have he : 0 ≤ ‖e μ‖ := norm_nonneg _
  show ‖B (x, μ)‖ ≤ _ * (1 + (offsetSupNorm x : ℝ)) ^ 1; rw [hB, pow_one]
  calc ‖∑ ν, ((x ν : ℤ) : ℝ) • A μ ν + e μ‖
      ≤ (offsetSupNorm x : ℝ) * ∑ ν, ‖A μ ν‖ + ‖e μ‖ := (norm_add_le _ _).trans (by linarith)
    _ ≤ (∑ ν, ‖A μ ν‖ + ‖e μ‖) * (1 + (offsetSupNorm x : ℝ)) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (by linarith)

def AbelianFieldOfAnglesHasCurvature : Prop := ∀ (n : ℕ) [NeZero n] (X : imaginaryQuaternions) (ω : Fin 4 → Fin 4 → ℝ)
    (l : ℕ), ‖X‖ = 1 → (∀ i j, ω i j = - ω j i) → (∀ i j, ∃ z : ℤ, (l : ℝ) * ω i j = z) → IsAbelianWithCurvature X ω
    (2 * Real.pi * l / (n : ℝ) ^ 2) (abelianFieldOfAngles n X (2 * Real.pi * l / (n : ℝ) ^ 2) ω)

def InvariantFamilyCurvatureForm : Prop :=
  ∀ (p : StepParameters), p.Admissible → ∀ (C : ℝ) (h : LocalDensity), IsCurvatureFamily p C h →
    SumInvariantUnderIsometries p h → (∀ (c c' : (Fin 4 → ℤ) × Fin 4) (X X' : imaginaryQuaternions),
      Filter.Tendsto (fun n : ℕ => mixedDeriv (h n 0) (trivialField n) ![bondFrom 0 c, bondFrom 0 c'] ![X, X'])
        Filter.atTop (nhds (secondDerivLimit h c c' X X'))) ∧
    ∃ b : ℝ, ∀ A A' : Fin 4 → Fin 4 → imaginaryQuaternions, (∀ μ ν, A μ ν = - A ν μ) → (∀ μ ν, A' μ ν = - A' ν μ) →
      HasSum (fun cc : ((Fin 4 → ℤ) × Fin 4) × ((Fin 4 → ℤ) × Fin 4) =>
        secondDerivLimit h cc.1 cc.2 (linearPotential A cc.1) (linearPotential A' cc.2))
        (b * curvaturePairing A A')

variable {n : ℕ}
structure IsCurvatureFamilyOnMultiples (ℓ : StepParameters) (d : ℕ) (C : ℝ) (h : LocalDensity) : Prop where
  smooth : ∀ n [NeZero n], ℓ.n₀ ≤ n → d ∣ n → ∀ (y : TorusSite n) (W : TorusField n),
    IsCold ℓ.threshold W → ContDiffThreeAt (h n y) W
  gauge : ∀ n [NeZero n], ℓ.n₀ ≤ n → d ∣ n → ∀ (y : TorusSite n) (g : TorusSite n → UnitQuaternion)
    (W : TorusField n), IsCold ℓ.threshold W → h n y (gaugeTransform g W) = h n y W
  decay : ∀ n [NeZero n], ℓ.n₀ ≤ n → d ∣ n → ∀ (y : TorusSite n) (W : TorusField n), IsCold ℓ.threshold W →
    ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 3 → AreUnitVectors X →
      |mixedDeriv (h n y) W c X| ≤ C / ℓ.weight (supportDiam y c)
  local_density : ∀ n n' [NeZero n] [NeZero n'], ℓ.n₀ ≤ n → ℓ.n₀ ≤ n' → d ∣ n → d ∣ n' →
    ∀ (y : TorusSite n) (y' : TorusSite n') (W : TorusField n) (W' : TorusField n') (m : ℕ),
      2 * m + 2 < n → 2 * m + 2 < n' → IsCold ℓ.threshold W → IsCold ℓ.threshold W' → FieldsAgreeNear W W' y y' m →
      ∀ (k : ℕ) (b : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ 2 →
        (∀ l, BondOffsetInBox m (b l)) → AreUnitVectors X →
        |mixedDeriv (centered h n y) W (fun l => bondFrom y (b l)) X -
            mixedDeriv (centered h n' y') W' (fun l => bondFrom y' (b l)) X| ≤ C / ℓ.weight m
def flatSecondDeriv (h : LocalDensity) (n : ℕ) (c c' : (Fin 4 → ℤ) × Fin 4) (X X' : imaginaryQuaternions) : ℝ :=
  mixedDeriv (h n 0) (trivialField n) ![bondFrom 0 c, bondFrom 0 c'] ![X, X']
def secondDerivLimitOnMultiples (d : ℕ) (h : LocalDensity) (c c' : (Fin 4 → ℤ) × Fin 4)
    (X X' : imaginaryQuaternions) : ℝ := Filter.limUnder Filter.atTop fun m : ℕ => flatSecondDeriv h (d * m) c c' X X'
def SecondOrderOnMultiplesOfSide : Prop := ∀ ℓ : StepParameters, ℓ.Admissible → ∀ d : ℕ, 0 < d → ∀ (C : ℝ)
    (h : LocalDensity), IsCurvatureFamilyOnMultiples ℓ d C h → SecondOrderOnSelectedTori h (fun m =>
    flatSecondDeriv h (d * m)) (secondDerivLimitOnMultiples d h) (fun n₁ Q => ∀ n [NeZero n], n₁ ≤ n → d ∣ n → Q n)

theorem IsCurvatureFamily.onSideOne {ℓ : StepParameters} {C : ℝ} {h : LocalDensity}
    (hF : IsCurvatureFamily ℓ C h) : IsCurvatureFamilyOnMultiples ℓ 1 C h :=
  ⟨fun n _ hn _ => hF.smooth n hn, fun n _ hn _ => hF.gauge n hn, fun n _ hn _ => hF.decay n hn,
    fun n n' _ _ hn hn' _ _ => hF.local_density n n' hn hn'⟩
theorem secondDerivLimitOnMultiples_one (h : LocalDensity) (c c' : (Fin 4 → ℤ) × Fin 4)
    (X X' : imaginaryQuaternions) : secondDerivLimitOnMultiples 1 h c c' X X' = secondDerivLimit h c c' X X' := by
  simp only [secondDerivLimitOnMultiples, one_mul]; rfl
theorem SecondOrderAtAbelianFields.of_secondOrderOnMultiplesOfSide (hD : SecondOrderOnMultiplesOfSide) :
    SecondOrderAtAbelianFields := fun ℓ hfit C h hF => by
  obtain ⟨ht, hi, hs, hsum, hexp⟩ := hD ℓ hfit 1 one_pos C h hF.onSideOne
  simp only [secondDerivLimitOnMultiples_one, one_mul] at ht hi hs hsum hexp
  refine ⟨ht, hi, hs, hsum, fun ω X hω hX => ?_⟩
  obtain ⟨v, hv, hall⟩ := hexp ω X hω hX; refine ⟨v, hv, fun ε hε => ?_⟩
  obtain ⟨n₁, hn⟩ := hall ε hε; exact ⟨n₁, fun n _ h1 => hn n h1 (one_dvd n)⟩
end YangMills.Construction.TorusLumps
end
