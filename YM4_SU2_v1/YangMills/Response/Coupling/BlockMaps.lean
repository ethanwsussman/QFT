import YangMills.Lattice.StandingParameters
import YangMills.Response.Coupling.LogarithmOfTheChain
open scoped Topology Quaternion
namespace YangMills.Construction.SlopeCoefficient
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields
def BlockFieldMap (L : ℕ) : Type := (n : ℕ) → TorusField n → TorusField (n * L)
structure SmoothBlockMap (L : ℕ) (p : BlockFieldMap L) : Prop where
  map_trivial : ∀ n, 2 * L ≤ n → p n (trivialField n) = trivialField (n * L)
  contDiffAt_perturb : ∀ n, 2 * L ≤ n → ∀ (k : ℕ) (c : Fin k → TorusBond n)
    (X : Fin k → imaginaryQuaternions) (b : TorusBond (n * L)),
    ContDiffAt ℝ 2 (fun σ : Fin k → ℝ =>
      ((p n (perturb c X σ (trivialField n)) b.1 b.2 : UnitQuaternion) : ℍ[ℝ])) 0

noncomputable def expAlong (n : ℕ) (B : TorusBond n → imaginaryQuaternions) (s : ℝ) : TorusField n :=
  fun x i => expUnit (s • B (x, i))
structure IsGaugeFunctionNear (H : GaugeTotal) (n : ℕ) : Prop where
  contDiffAt_perturb : ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions),
    ContDiffAt ℝ 2 (fun σ : Fin k → ℝ => H n (perturb c X σ (trivialField n))) 0
  gauge_invariant_near : ∀ᶠ p : (TorusSite n → UnitQuaternion) × TorusField n in 𝓝 (1, trivialField n),
    H n (gaugeTransform p.1 p.2) = H n p.2
end YangMills.Construction.SlopeCoefficient
namespace YangMills.Construction.RunningCouplingSlope
def MinimizerIsBlockMap : Prop :=
  ∀ a : ℝ, 0 < a → ∀ L : ℕ, Conventions.IsAdmissibleBlockingFactor L → ∀ [HasColdData a L]
    (t : ℕ) (ρ : ℝ), 0 < ρ → ρ ≤ 1 → SlopeCoefficient.SmoothBlockMap L (SlopeCoefficient.minimizerOnFinerTorus a ρ L t)
noncomputable section
open BlockAverages TorusFields
def thirdGenerator : imaginaryQuaternions := ⟨⟨0, 1, 0, 0⟩, rfl⟩
def centredCoords {s : ℕ} (x : TorusSite s) : Fin 4 → ℤ := fun μ => (x μ).valMinAbs
def cosinePhase {s : ℕ} (t : ℝ) (x : TorusSite s) : ℝ := Real.cos (t * (centredCoords x 0 : ℝ))
def sinePhase {s : ℕ} (t : ℝ) (x : TorusFields.TorusSite s) : ℝ := Real.sin (t * (centredCoords x 0 : ℝ))
def planeWaveOnTorus {s : ℕ} (f : TorusFields.TorusSite s → ℝ) :
    TorusFields.TorusBond s → BlockAverages.imaginaryQuaternions := fun c =>
  if c.2 = SlopeCoefficient.secondAxis then f c.1 • thirdGenerator else 0
end

open BlockAverages RenormalizationStepParameters TorusFields ReferenceDensity

def stepHessianPosDefStatement : Prop := ∀ T : ParameterAssignment, T.Admissible → ∀ (t n : ℕ) [NeZero n],
    2 * T.side ≤ n → ∀ᶠ V in 𝓝 (trivialField n), (chartedHessian (F := torusFrame T.side t n) T.coupling T.ρA
    (readAtLevel (torusFrame T.side t n) (torusFrame T.side t n).top V) 0).PosDef
end YangMills.Construction.RunningCouplingSlope
