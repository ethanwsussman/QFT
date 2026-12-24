import YangMills.Foundations.LinearAlgebra.DenseLinearExtension
import YangMills.Gibbs.Cone
import YangMills.Gibbs.Reflection.FormOfAFunctionalOnSeparatedTuples
open MeasureTheory Set Filter Topology
open scoped ComplexOrder InnerProductSpace NNReal
noncomputable section
namespace YangMills.Construction.ReflectionPositivity.Reconstruction
open SeparatedTuples ReflectionPositivity.TupleForm HilbertSpaceBasics
open InfiniteLattice (AmbientSpace)
abbrev temporalHyperplane : Mirrors.ReflectingHyperplane := Mirrors.axialHyperplane TimeAxis.timeIdx 0
def timeBasisVec : AmbientSpace := PeriodicLattice.coordVec TimeAxis.timeIdx
def embedSpatial (a : Fin 3 → ℝ) : AmbientSpace := ![a 0, a 1, a 2, 0]
def spatialBasisVec (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1
structure ContractionHypotheses (σ : TupleFunctional) (S : Set ℝ) : Prop where
  continuous : σ.IsAdmissiblyContinuous
  translateInvariant : σ.IsTranslateInvariant
  reflectionPositive : σ.IsReflectionPositive temporalHyperplane
  subset_pos : S ⊆ Ioi 0
  dense : Ioi 0 ⊆ closure S
  contraction : ∀ (F : PositiveSpan), ∀ t : ℝ, 0 ≤ t →
    reflectedCorrelation σ F ((2 * t) • timeBasisVec) ≤ reflectionForm σ F F
section Objects
variable (σ : TupleFunctional) (hσ : IsPosSemidef (reflectionForm σ))
abbrev PhysicalSpace : Type := FormCompletion (reflectionForm σ) hσ
abbrev posClass : PositiveSpan →ₗ[ℂ] PhysicalSpace σ hσ := completionClass (reflectionForm σ) hσ
open Classical in
def spanClass (G : FormalSpan) : PhysicalSpace σ hσ :=
  if hG : G ∈ spanIn TimeAxis.upperHalfSpace then posClass σ hσ ⟨G, hG⟩ else 0
def posTupleVec (X : supportedIn TimeAxis.upperHalfSpace) : PositiveSpan :=
  ⟨basisVec X.1, Submodule.subset_span ⟨X, rfl⟩⟩
def vacuum : PhysicalSpace σ hσ := posClass σ hσ (posTupleVec ⟨SepTuple.nil, nil_mem_supportedIn _⟩)
open Classical in
def shiftLinearMap (v : AmbientSpace) : PositiveSpan →ₗ[ℂ] PositiveSpan :=
  if h : ∀ F ∈ spanIn TimeAxis.upperHalfSpace, pushSpan (translate v) F ∈ spanIn TimeAxis.upperHalfSpace
  then (pushSpan (translate v)).restrict h
  else 0
/-- The same extension along the dense classes handles time and spatial translations. -/
def shiftOperator (v : AmbientSpace) : PhysicalSpace σ hσ →L[ℂ] PhysicalSpace σ hσ :=
  DenseLinearExtension.extend (V := PositiveSpan) (posClass σ hσ) ((posClass σ hσ).comp (shiftLinearMap v))
def timeShift : ℝ≥0 → PhysicalSpace σ hσ →L[ℂ] PhysicalSpace σ hσ :=
  fun t => shiftOperator σ hσ ((t : ℝ) • timeBasisVec)
def spaceShift : (Fin 3 → ℝ) → PhysicalSpace σ hσ →L[ℂ] PhysicalSpace σ hσ :=
  fun a => shiftOperator σ hσ (embedSpatial a)
end Objects
def fivePointCombination (σ : TupleFunctional) (F : PositiveSpan) (t : ℝ) (i : Fin 3) : ℂ :=
  reflectedCorrelation σ F 0 - 4 * reflectedCorrelation σ F (t • timeBasisVec) + reflectedCorrelation σ F
    ((2 * t) • timeBasisVec) + reflectedCorrelation σ F (t • timeBasisVec + t • embedSpatial (spatialBasisVec i)) +
    reflectedCorrelation σ F (t • timeBasisVec - t • embedSpatial (spatialBasisVec i))
def MatrixElementFormula (σ : TupleFunctional) (hσ : IsPosSemidef (reflectionForm σ)) : Prop :=
  ∀ (F F' : PositiveSpan) (t : ℝ≥0) (a : Fin 3 → ℝ), ⟪posClass σ hσ F,
      timeShift σ hσ t (spaceShift σ hσ a (posClass σ hσ F'))⟫_ℂ = σ.spanExtension (formalMul (reflectConj F)
        (pushSpan (translate ((t : ℝ) • timeBasisVec + embedSpatial a)) F'.1))
open EuclideanFunctionals.SpectralPoint (ofRealPoint)
def Reconstructed (σ : TupleFunctional) (h : IsPosSemidef (reflectionForm σ)) (C : DirectSpectrum.Z →
    PhysicalSpace σ h →L[ℂ] PhysicalSpace σ h) : Prop := DirectSpectrum.Cone C ∧ ∀ v : AmbientSpace, 0 ≤
    v 3 → ∀ F : PositiveSpan, C (ofRealPoint v) (posClass σ h F) = spanClass σ h (pushSpan (translate v) F.1)
def ReconstructionTheorem : Prop := ∀ (σ : TupleFunctional) (S : Set ℝ), ContractionHypotheses σ S →
    (∀ t ∈ S, ∀ i (F : PositiveSpan), 0 ≤ fivePointCombination σ F t i) →
    ∃ (h : IsPosSemidef (reflectionForm σ)), ∃ C, Reconstructed σ h C
end YangMills.Construction.ReflectionPositivity.Reconstruction
