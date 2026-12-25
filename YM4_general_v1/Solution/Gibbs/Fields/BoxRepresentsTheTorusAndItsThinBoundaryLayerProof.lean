import Solution.Gibbs.Reflection.SixteenFamiliesOfMirrors  import Solution.Gibbs.Fields.TransferOperatorWithAnInsertion  set_option autoImplicit false
section  open Set  open scoped ComplexConjugate Matrix  namespace YangMills.Construction.NormalFamilies  open InfiniteLattice
noncomputable def normSq (n : AmbientSpace) : ℝ := TorusMetric.euclidNormVec n ^ 2
theorem normSq_eq_dotProduct (n : AmbientSpace) : normSq n = n ⬝ᵥ n := by rw [normSq, TorusMetric.euclidNormVec, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; exact Finset.sum_congr rfl fun μ _ => sq (n μ)
end YangMills.Construction.NormalFamilies  end  section  open scoped Matrix ComplexOrder  namespace YangMills.Construction.NormalFamilies  open MeasureTheory
/-- Integrate continuous observables against a probability law on a compact field space. -/ noncomputable def continuousExpectation {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X] (ν : Measure X) [IsProbabilityMeasure ν] : C(X,ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous { toFun := fun F => ∫ U, F U ∂ν, map_add' := fun F H => integral_add (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (H.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), map_smul' := fun c F => integral_smul c _ } 1 (fun F => by
      change ‖∫ U, F U ∂ν‖ ≤ 1 * ‖F‖
      simpa only [one_mul,probReal_univ,mul_one] using (norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ F.norm_coe_le_norm)))
end YangMills.Construction.NormalFamilies  end  section  open scoped Matrix  namespace YangMills.Construction.InfiniteLattice.BoxQuotient
theorem coordVec_dotProduct (μ : Fin 4) (v : AmbientSpace) : PeriodicLattice.coordVec μ ⬝ᵥ v = v μ := by simp [PeriodicLattice.coordVec]
