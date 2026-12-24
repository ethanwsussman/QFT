import YangMills.Polymers.Frames.ConvexLawsOnBalls
import YangMills.Polymers.Frames.IntegrandOfTheColdStep
namespace YangMills.Construction.Estimates
open MeasureTheory ColdStepAtMirrorFrames
abbrev CutoffDerivMomentBoundAt (ρ : ℝ) (p : ℝ → ℝ) (lam C W : ℝ) (j q N : ℕ) (K₀ : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x κ : ℝ) (d : ι → ι → ℝ) (Ψ : BondField ι → ℝ)
          (K : ι → ι → ℝ), 1 ≤ x → 0 ≤ κ → IsPseudoMetricOnBonds d →
          IsUniformlyConvexDecaying ρ (x * lam / 4) κ d Ψ K → (∀ b₀, ∑ b, Real.exp (-(2 * κ * d b b₀)) ≤ W) →
          (∀ (b : ι) (e : BondVector), |bondPartialDeriv Ψ b 0 e| ≤ Real.sqrt (x * lam / 4) * ‖e‖) →
          (∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ∀ (b : ι) (e : BondVector),
            |bondPartialDeriv Ψ b η e| ≤ C * x * ‖e‖) →
          ∀ b : ι, Integrable (fun η => |iteratedDeriv j p ‖η b‖| ^ q * ballDensity (cutoffFactor ρ p) Ψ η) ∧
            ballExpectation (cutoffFactor ρ p) Ψ (fun η => |iteratedDeriv j p ‖η b‖| ^ q) ≤ K₀ * (x ^ N)⁻¹
def cutoffDerivMomentsStatement : Prop := ∀ (ρ : ℝ) (p : ℝ → ℝ) (lam C W : ℝ), 0 < ρ → IsCutoff ρ p → 0 < lam →
    0 ≤ C → 0 ≤ W → ∀ j q N : ℕ, 1 ≤ j → 1 ≤ q → ∃ K₀ : ℝ, 0 ≤ K₀ ∧ CutoffDerivMomentBoundAt ρ p lam C W j q N K₀

def cutoffDerivBoundsStatement : Prop := ∀ (ρ : ℝ) (p : ℝ → ℝ), 0 < ρ → IsCutoff ρ p →
    (∀ u, 0 < u → u < ρ → 0 ≤ deriv p u) ∧ (∀ u, 0 < u → u < 5 * ρ / 8 → ∀ j : ℕ, 1 ≤ j → iteratedDeriv j p u = 0) ∧
    ∀ j : ℕ, 1 ≤ j → ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ u, 0 < u → u < ρ → |iteratedDeriv j p u| ≤ C * (1 + (ρ - u)⁻¹) ^ k

open BlockAverages
def SmoothAlongMotion : Prop :=
  ∀ (F : BlockFrame) (j N : ℕ) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (G : F.GaugeField j → ℝ) (W : F.GaugeField j)
    (α : P → F.Site j → Fin 4 → imaginaryQuaternions), (∀ i, F.period j i ≠ 0) →
    (∀ (q : ℕ) (c : Fin q → F.Site j × Fin 4) (X : Fin q → imaginaryQuaternions),
      ContDiffAt ℝ N (fun τ : Fin q → ℝ => G (leftTranslate (bondSpread c X τ) W)) 0) →
    (∀ x b, ContDiffAt ℝ N (fun τ => α τ x b) 0) → (∀ x b, α 0 x b = 0) →
    ContDiffAt ℝ N (fun τ => G (leftTranslate (α τ) W)) 0
end YangMills.Construction.Estimates

namespace YangMills.Construction.ThirdDerivative
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
def ThirdDerivEqMeanOverOrders : Prop :=
  ∀ (F : BlockFrame) (j : ℕ) (G : F.GaugeField j → ℝ) (W : F.GaugeField j) (c : Fin 3 → F.Site j × Fin 4)
    (X : Fin 3 → imaginaryQuaternions),
    (∀ i, F.period j i ≠ 0) → (∀ (q : ℕ) (c' : Fin q → F.Site j × Fin 4) (X' : Fin q → imaginaryQuaternions),
      ContDiffAt ℝ 3 (fun τ : Fin q → ℝ => G (leftTranslate (bondSpread c' X' τ) W)) 0) →
    bondDeriv G W c X = (1 / 6) * ∑ π : Equiv.Perm (Fin 3),
      bondDeriv (fun W' => bondDeriv G W' (fun _ : Fin 1 => c (π 0)) (fun _ => X (π 0))) W
        ![c (π 1), c (π 2)] ![X (π 1), X (π 2)]
end YangMills.Construction.ThirdDerivative

namespace YangMills.Construction.Estimates
open BlockAverages ColdStepAtMirrorFrames
def cellBondsCardStatement : Prop := ∀ (F : BlockFrame), Odd F.blockSide → (∀ i, 2 ≤ F.extent i) → ∀ z : F.Cell,
    (Finset.univ.filter fun b : (FrameChordBond F) => enclosingCell b.1.1 = z).card ≤ 4 * F.blockSide ^ 4
end YangMills.Construction.Estimates
