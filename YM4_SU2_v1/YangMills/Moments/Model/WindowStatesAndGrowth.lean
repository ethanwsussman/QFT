import YangMills.Continuum.Tests.SeparatedGrowthConditions
import YangMills.Response.Model.SystemWithFiveBounds
import YangMills.Gibbs.Fields.ExpectationOfTheObservableInAPeriodicGibbsState
import YangMills.Continuum.PartitionsMomentsAndTheCentredFunctionalOfAFamily
import YangMills.Continuum.Fields.RepresentativeOfATupleAtACutoff
import YangMills.Continuum.Limits.BoundsAndRotationAtFixedConstants
import YangMills.Gibbs.Reflection.RateConstantAndRateFunction
noncomputable section
open Filter
open scoped Topology

namespace YangMills.Construction.SystemsWithFiveBounds
abbrev powerConst (N : BoundConstants) : ℝ := N.aStar * N.ballConst 1
abbrev growthOrder (N : BoundConstants) : ℕ := max 12 (6 + N.sepExponent)
abbrev growthBase (M : ℝ) (N : BoundConstants) : ℝ := SeparatedPowerBound.powerBase M N.sepExponent (powerConst N)
abbrev growthConst (M : ℝ) (N : BoundConstants) (cBar : ℝ) : ℝ :=
  TestSpaces.onePointConst (growthOrder N) (growthBase M N) cBar
end YangMills.Construction.SystemsWithFiveBounds

namespace YangMills.Construction
open MeasureTheory Filter InfiniteLattice Set
noncomputable section
namespace SystemsWithFiveBounds
open TestFunctions LimitTheorem
open SeparatedTuples (TupleFunctional)
open LimitConventions (ApproxTriple)
open ReflectionPositivity.ApproximatingSequences (LatticeApproximation)
structure WindowStates (F : StatedSideFamily) where
  K : ℕ+ → ℕ+
  tendsto_K : Tendsto K atTop atTop
  β : ℕ+ → ℝ
  isBoundedFlow : ∀ j, F.IsBoundedFlow (K j) (β j)
  ρ : ∀ j, Measure (GaugeField (PeriodicLattice.meshSize F.L ((K j : ℕ) : ℤ)))
  ν : ∀ j, Measure (GaugeField (PeriodicLattice.meshSize F.L ((K j : ℕ) : ℤ)))
  ρ_mem : ∀ j, ρ j ∈ periodicGibbsSet F.L (K j) (β j)
  ν_mem : ∀ j, ν j ∈ periodicGibbsSet F.L (K j) (β j)
namespace WindowStates
variable {F : StatedSideFamily} (Q : WindowStates F)
theorem β_pos (j : ℕ+) : 0 < Q.β j := F.pos_of_isBoundedFlow _ _ (Q.isBoundedFlow j)
abbrev mesh (j : ℕ+) : ℝ := PeriodicLattice.meshSize F.L ((Q.K j : ℕ) : ℤ)
theorem mesh_pos (j : ℕ+) : 0 < Q.mesh j :=
  zpow_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 13) F.admissible.2) _
def pairedValue (j : ℕ+) (X : TestSpaces.SepTuple) : ℝ :=
  ∫ U, CutoffRepresentative.centredProduct F.L (Q.K j) (Q.ν j) X U ∂Q.ρ j
def HasLimit (σ : TupleFunctional) : Prop := ∀ X, Tendsto (fun j => Q.pairedValue j X) atTop (𝓝 (evalOnMap σ X))
def latticeApprox : ApproxTriple F.L where
  cutoff := Q.K
  tendsto_cutoff := Q.tendsto_K
  state := Q.ρ
  isProbabilityMeasure_state j := (Q.ρ_mem j).1.1
  offset j := meanFaceEnergy (L := F.L) (K := Q.K j) (Q.ν j)
end WindowStates
structure StatesApproximation {F : StatedSideFamily} (Q : WindowStates F) : Prop where
  isReflPos : ApproxTriple.IsReflPos Q.latticeApprox
  smearedField_eq : ∀ (j : ℕ+) (f : AmbientSpace → ℝ), IsBoundedBorelCompactlySupported f →
    ∀ U : GaugeField (Q.mesh j), LatticeApproximation.smearedField Q.latticeApprox j f U =
      smearedEnergy f U - ∫ V, smearedEnergy f V ∂Q.ν j

/-- A single normalized test measures the constant one-point distribution. -/
def unitBump : ContDiffBump (0 : Fin 4 → ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
def unitBallBound (M : ℝ) (N : BoundConstants) : ℝ := powerConst N * sharpNormR4 M (unitBump.normed volume)
abbrev momentWeight (N : BoundConstants) := N.momentBound
def BoundConstants.separationWeightAt (N : BoundConstants) (d : ℝ) : ℝ := max 1 (d ^ (-(N.sepExponent : ℤ)))
def windowLimitConstants (M : ℝ) (N : BoundConstants) : LimitConstants where
  schwartzOrder := growthOrder N
  schwartzPrefactor := 8
  schwartzBase := growthConst M N (unitBallBound M N)
  schwartzExp := max 1 N.factorialExponent
theorem windowConstants_valid {M : ℝ} {N : BoundConstants} (hM : 1 ≤ M)
    (hN : N.Admissible) : (windowLimitConstants M N).Valid := by
  have hC : 0 < powerConst N := mul_pos hN.aStar_pos (hN.ballConst_pos 1 one_pos)
  have hb := ExtensionConstants.extBase_pos
  have hB : 0 < SeparatedPowerBound.powerBase M N.sepExponent (powerConst N) := by
    unfold SeparatedPowerBound.powerBase; positivity
  have hu : 0 ≤ unitBallBound M N := mul_nonneg hC.le (sharpNormR4_nonneg _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 0 < max 12 (6 + N.sepExponent); omega
  · show (0 : ℝ) < 8; norm_num
  · show 0 < TestSpaces.onePointConst _ _ _; unfold TestSpaces.onePointConst
    have := mul_nonneg hu (ENNReal.toReal_nonneg (a := TestSpaces.weightIntegral (max 12 (6 + N.sepExponent))))
    linarith
  · exact lt_of_lt_of_le zero_lt_one (le_max_left 1 N.factorialExponent)
end SystemsWithFiveBounds

namespace WindowLimits
abbrev unitAxisMirrorData {L : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) :
    ReflectionPositivity.AxisMirror.MirrorData where
  L := L
  isAdmissible := hL
  K := 1
  m := 1
  β := 1
  β_pos := one_pos
end WindowLimits
end
end YangMills.Construction
