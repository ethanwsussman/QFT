import Solution.Expansion.Observables.LocalChainAboveALevel  import Solution.Continuum.Geometry.GeometryAndFreeKernelOfATestPairProof  set_option autoImplicit false
set_option linter.unusedSectionVars false  namespace YangMills.Construction.ResponseInTheExpansion  open WeightedResponses TorusFields Classical MeasureTheory
-- Kernels
variable {S : ℕ} [NeZero S]
theorem sum_plaquettesIn_eq (f : TorusPlaquette S → ℝ) : ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite S)), f p = ∑ a : OrientedPlaquette S, f a.1 := by exact Finset.sum_subtype _ (fun p => by simp [plaquettesIn]) f
