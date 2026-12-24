import YangMills.Polymers.Frames.SitesOfABlock
import YangMills.Polymers.Contours.CountFloorCanBeMet
namespace YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages YangMills.Construction.TorusLumps
noncomputable def planeUnitForm (μ ν : Fin 4) : Fin 4 → Fin 4 → ℝ :=
  fun i j => if i = μ ∧ j = ν then 1 else if i = ν ∧ j = μ then -1 else 0
def ConstantCurvatureTopOnTorus : Prop := ∀ (F : BlockFrame) (X : imaginaryQuaternions) (μ ν : Fin 4)
    (n l : ℕ), Odd F.blockSide → (∀ i, F.extent i = n) → 0 < n → ‖X‖ = 1 → μ < ν → 2 * Real.pi *
    l / (n : ℝ) ^ 2 ≤ 1 → IsAbelianWithCurvature X (planeUnitForm μ ν) (2 * Real.pi * l / (n : ℝ) ^ 2)
    (restrictToTorus n (constantCurvatureChain F X μ ν l F.top))
def ConstantCurvatureLevelOnTorus : Prop := ∀ (F : BlockFrame) (X : imaginaryQuaternions)
    (μ ν : Fin 4) (n l j M : ℕ), Odd F.blockSide → (∀ i, F.extent i = n) → 0 < n → ‖X‖ = 1 → μ < ν → 2 *
    Real.pi * l / (n : ℝ) ^ 2 ≤ 1 → j ≤ F.top → (∀ i, F.period j i = M) → 0 < M → IsAbelianWithCurvature X
    (planeUnitForm μ ν) (2 * Real.pi * l / (M : ℝ) ^ 2) (restrictToTorus M (constantCurvatureChain F X μ ν l j))

open TorusFields
def TopFamilyOnTori : Prop := ∀ (L t n₀ : ℕ) (s : ℝ) (g : TopLevelFamily), 0 < n₀ → (IsLocalDensity L t n₀ s g →
      (∀ n [NeZero n], n₀ ≤ n → ∀ (y : TorusSite n) (V : TorusField n), IsCold s V →
        ContDiffThreeAt (densityOfTopFamily L t g n y) V) ∧
      (∀ n [NeZero n], n₀ ≤ n → ∀ (y : TorusSite n) (γ : TorusSite n → UnitQuaternion) (V : TorusField n),
        IsCold s V → densityOfTopFamily L t g n y (gaugeTransform γ V) = densityOfTopFamily L t g n y V) ∧
      (∀ n [NeZero n], n₀ ≤ n → ∀ (y u : TorusSite n) (V : TorusField n), IsCold s V →
        densityOfTopFamily L t g n y (TorusFields.translate u V) = densityOfTopFamily L t g n (y + u) V)) ∧
    (∀ e : ℕ → ℕ → ℝ, DerivDecay L t n₀ s g e →
      ∀ n [NeZero n], n₀ ≤ n → ∀ (y : TorusSite n) (V : TorusField n), IsCold s V →
        ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 3 → AreUnitVectors X →
          |mixedDeriv (densityOfTopFamily L t g n y) V c X| ≤ e k (supportDiam y c)) ∧
    (∀ e : ℕ → ℝ, IsLocalOnTori L t n₀ s g e → ∀ n n' [NeZero n] [NeZero n'], n₀ ≤ n → n₀ ≤ n' →
        ∀ (y : TorusSite n) (y' : TorusSite n') (V : TorusField n) (V' : TorusField n') (m : ℕ),
          2 * m + 2 < n → 2 * m + 2 < n' → IsCold s V → IsCold s V' → FieldsAgreeNear V V' y y' m →
          ∀ (k : ℕ) (h : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ 2 →
            (∀ l, TorusFields.BondOffsetInBox m (h l)) → AreUnitVectors X →
            |mixedDeriv (densityOfTopFamily L t g n y) V (fun l => bondFrom y (h l)) X -
              mixedDeriv (densityOfTopFamily L t g n' y') V' (fun l => bondFrom y' (h l)) X| ≤ e m) ∧
    ∀ (n : ℕ) [NeZero n] (b b' : (Fin 4 → ℤ) × Fin 4) (X X' : imaginaryQuaternions),
      secondDerivAtUniform g L t n b b' X X' =
        mixedDeriv (densityOfTopFamily L t g n 0) (trivialField n) ![bondFrom 0 b, bondFrom 0 b'] ![X, X']

noncomputable def readOnMultiples (L t : ℕ) (f : LocalFamily) : LocalDensity :=
  fun n y W => f (torusFrame L t (n / L)) (siteOfCoords _ fun k => ((y k).cast : ℤ))
    (readAtLevel (torusFrame L t (n / L)) (torusFrame L t (n / L)).depth W)
def LocalFamilyOnTori : Prop := ∀ (ℓ : TorusLumps.StepParameters) (t : ℕ) (δ E E₃ : ℝ) (f : LocalFamily), ℓ.Admissible →
    ℓ.n₁ = (ℓ.side : ℝ) ^ (1 / 640 : ℝ) → δ = ℓ.weightRate →
    0 < E → E ≤ E₃ → IsRegularFamily ℓ.side t ℓ.n₀ ℓ.threshold δ E E₃ f →
    IsCurvatureFamilyOnMultiples ℓ ℓ.side E₃ (readOnMultiples ℓ.side t f) ∧
    (∀ (m : ℕ) (b b' : (Fin 4 → ℤ) × Fin 4) (X X' : imaginaryQuaternions), 0 < m →
      flatSecondDeriv (readOnMultiples ℓ.side t f) (ℓ.side * m) b b' X X' = hessianAtTrivial f ℓ.side t m b b' X X') ∧
    ∀ (n : ℕ) (y : (torusFrame ℓ.side t n).Site (torusFrame ℓ.side t n).depth)
      (W : (torusFrame ℓ.side t n).GaugeField (torusFrame ℓ.side t n).depth),
      0 < n → centered (readOnMultiples ℓ.side t f) (n * ℓ.side) (toTorusSite _ y) (restrictToTorus _ W) =
        subtractTrivial f (torusFrame ℓ.side t n) y W
end YangMills.Construction.ColdStepAtMirrorFrames
