import Solution.Foundations.LinearAlgebra.SemidefiniteFormHilbertSpace  import Solution.Gibbs.Tests.RegularityAndSupportsOfTheUnitKernelsProof  import Solution.Response.Frames.EntryBoundOfASymmetricSystem  set_option autoImplicit false
noncomputable section  namespace YangMills.Construction.ReflectionPositivity.TupleForm  open SeparatedTuples
abbrev PositiveSpan : Type := spanIn TimeAxis.upperHalfSpace
def reflectConj (F : PositiveSpan) : FormalSpan := pushSpan TimeAxis.timeReflection (conjugation F.1)
variable (σ : TupleFunctional)
def reflectionForm (F F' : PositiveSpan) : ℂ := σ.spanExtension (formalMul (reflectConj F) F'.1)
theorem isSesquilinear_reflectionForm : HilbertSpaceBasics.IsSesquilinear (reflectionForm σ) where
  add_left F₁ F₂ F' := by simp [reflectionForm, reflectConj, map_add, LinearMap.add_apply]
  smul_left z F F' := by simp [reflectionForm, reflectConj, map_smulₛₗ, LinearMap.smul_apply]
  add_right F F₁ F₂ := by simp [reflectionForm, map_add]
  smul_right z F F' := by simp [reflectionForm, map_smul]
def reflectedCorrelation (F : PositiveSpan) (v : InfiniteLattice.AmbientSpace) : ℂ := σ.spanExtension (formalMul (reflectConj F) (pushSpan (translate v) F.1))
end YangMills.Construction.ReflectionPositivity.TupleForm  end  section  open MeasureTheory Set Filter Topology  open scoped ComplexOrder InnerProductSpace NNReal  noncomputable section  namespace YangMills.Construction.ReflectionPositivity.Reconstruction  open SeparatedTuples ReflectionPositivity.TupleForm HilbertSpaceBasics  open InfiniteLattice (AmbientSpace)
abbrev temporalHyperplane : Mirrors.ReflectingHyperplane := Mirrors.axialHyperplane TimeAxis.timeIdx 0
def timeBasisVec : AmbientSpace := PeriodicLattice.coordVec TimeAxis.timeIdx
def embedSpatial (a : Fin 3 → ℝ) : AmbientSpace := ![a 0, a 1, a 2, 0]
def spatialBasisVec (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1
section Objects  variable (σ : TupleFunctional) (hσ : IsPosSemidef (reflectionForm σ))
abbrev PhysicalSpace : Type := FormCompletion (reflectionForm σ) hσ
abbrev posClass : PositiveSpan →ₗ[ℂ] PhysicalSpace σ hσ := completionClass (reflectionForm σ) hσ
open Classical in
def spanClass (G : FormalSpan) : PhysicalSpace σ hσ := if hG : G ∈ spanIn TimeAxis.upperHalfSpace then posClass σ hσ ⟨G, hG⟩ else 0
open Classical in
def shiftLinearMap (v : AmbientSpace) : PositiveSpan →ₗ[ℂ] PositiveSpan := if h : ∀ F ∈ spanIn TimeAxis.upperHalfSpace, pushSpan (translate v) F ∈ spanIn TimeAxis.upperHalfSpace
  then (pushSpan (translate v)).restrict h
  else 0
/-- The same extension along the dense classes handles time and spatial translations. -/ def shiftOperator (v : AmbientSpace) : PhysicalSpace σ hσ →L[ℂ] PhysicalSpace σ hσ := DenseLinearExtension.extend (V := PositiveSpan) (posClass σ hσ) ((posClass σ hσ).comp (shiftLinearMap v))
def timeShift : ℝ≥0 → PhysicalSpace σ hσ →L[ℂ] PhysicalSpace σ hσ := fun t => shiftOperator σ hσ ((t : ℝ) • timeBasisVec)
def spaceShift : (Fin 3 → ℝ) → PhysicalSpace σ hσ →L[ℂ] PhysicalSpace σ hσ := fun a => shiftOperator σ hσ (embedSpatial a)
end Objects
def MatrixElementFormula (σ : TupleFunctional) (hσ : IsPosSemidef (reflectionForm σ)) : Prop := ∀ (F F' : PositiveSpan) (t : ℝ≥0) (a : Fin 3 → ℝ), ⟪posClass σ hσ F, timeShift σ hσ t (spaceShift σ hσ a (posClass σ hσ F'))⟫_ℂ = σ.spanExtension (formalMul (reflectConj F) (pushSpan (translate ((t : ℝ) • timeBasisVec + embedSpatial a)) F'.1))
def Reconstructed (σ : TupleFunctional) (h : IsPosSemidef (reflectionForm σ)) (C : DirectSpectrum.Z → PhysicalSpace σ h →L[ℂ] PhysicalSpace σ h) : Prop := DirectSpectrum.Cone C ∧ ∀ v : AmbientSpace, 0 ≤ v 3 → ∀ F : PositiveSpan, C (EuclideanFunctionals.SpectralPoint.ofRealPoint v) (posClass σ h F) = spanClass σ h (pushSpan (translate v) F.1)
