import Solution.Lattice.GaugeGroup.SpecialUnitaryScalarVectorParts  import Solution.Continuum.Spectrum.TubeDomains  import Solution.Lattice.LogMomentGeneratingFunction  import Solution.Moments.Model.GlueAtDrawnParameters  set_option autoImplicit false
noncomputable section  namespace YangMills.Construction.TopAux.NonemptyTestClasses
def unitBump (y : Fin 4 → ℝ) : ℝ := Real.smoothTransition (2 - ∑ i, y i ^ 2)
def scaledBump (d : ℝ) (c : Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ := unitBump ((32 / d) • (x - c))
def lineCentre (d : ℝ) (i : Fin 4) : Fin 4 → ℝ := Pi.single 0 (5 / 4 * d * ((i : ℕ) : ℝ))
def bumpQuadruple (d : ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ := fun i => scaledBump d (lineCentre d i)
end YangMills.Construction.TopAux.NonemptyTestClasses  namespace YangMills  open Construction Construction.TopAux.NonemptyTestClasses
/-- The smooth bump is supported in the ball of radius 3/40, and the other test is its translate by three units along axis zero. -/ def fixedReferenceBump (x : Fin 4 → ℝ) : ℝ := scaledBump (6 / 5) 0 x
