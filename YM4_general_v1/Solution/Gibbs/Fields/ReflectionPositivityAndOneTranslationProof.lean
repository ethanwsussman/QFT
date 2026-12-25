import Solution.Gibbs.Fields.TransferOperatorWithAnInsertion  import Solution.Gibbs.Fields.ReconstructionAtALatticeMirrorProof  set_option autoImplicit false
variable [YangMills.GaugeGroups.GaugeGroup]  open MeasureTheory  open scoped ComplexConjugate  namespace YangMills.Construction.LatticeConventions.TranslationReflectionProof  open InfiniteLattice (GaugeField IsBoundedObservable LatticeSymmetry observableSupNorm)  open NormalHyperplane  section Observables  variable {a : ℝ}
theorem norm_le_supNorm {F : GaugeField a → ℂ} (hF : IsBoundedObservable F) (U : GaugeField a) : ‖F U‖ ≤ observableSupNorm F := hF.norm_le_observableSupNorm U
end Observables  section Pairing  variable {a : ℝ} {Q : NormalHyperplane} (hQ : Q.IsLatticeMirror a) (ν : Measure (GaugeField a)) [IsProbabilityMeasure ν]
noncomputable def conjReflectMul (F F' : GaugeField a → ℂ) : GaugeField a → ℂ := fun U => conjFun ((reflectSymmetry hQ).actOn F) U * F' U
theorem upperReflectionForm_isPosSemidef (hrp : IsReflectionPositiveAcrossMirror hQ ν) : HilbertSpaceBasics.IsPosSemidef (upperReflectionForm hQ ν) := by
  have obs (F : upperObservables a Q) : IsBoundedObservable F.1 := MirrorReconstructionProof.isBoundedObservable_of_mem_local F.2; have hint (F G : upperObservables a Q) : Integrable (conjReflectMul hQ F.1 G.1) ν := (((obs F).actOn (reflectSymmetry hQ)).conj.mul (obs G)).integrable ν; refine ⟨⟨@fun F₁ F₂ G => (by simpa [upperReflectionForm, reflectionForm, conjReflectMul, conjFun, LatticeSymmetry.actOn, add_mul] using integral_add (hint F₁ G) (hint F₂ G)), @fun z F G => ?_, @fun F G₁ G₂ => ?_, @fun z F G => ?_⟩, fun F => ?_⟩
  · simpa [upperReflectionForm, reflectionForm, conjReflectMul, conjFun, LatticeSymmetry.actOn, mul_assoc]
      using integral_const_mul (μ := ν) (conj z) (conjReflectMul hQ F.1 G.1)
  · { simpa [upperReflectionForm, reflectionForm, conjReflectMul, mul_add] using integral_add (hint F G₁) (hint F G₂) }; · { simpa [upperReflectionForm, reflectionForm, conjReflectMul, mul_left_comm] using integral_const_mul (μ := ν) z (conjReflectMul hQ F.1 G.1) }; · { obtain ⟨him, hre⟩ := hrp ⟨F.1, F.2⟩; exact Complex.le_def.mpr ⟨hre, him.symm⟩ }
theorem upperReflectionForm_re_le_supNorm_sq (G : upperObservables a Q) : (upperReflectionForm hQ ν G G).re ≤ observableSupNorm G.1 ^ 2 := by
  have hF : IsBoundedObservable G.1 := MirrorReconstructionProof.isBoundedObservable_of_mem_local G.2
  have h := norm_integral_le_of_norm_le_const (μ := ν) (Filter.Eventually.of_forall (fun U => show ‖conjReflectMul hQ G.1 G.1 U‖ ≤ observableSupNorm G.1 ^ 2 by
    rw [pow_two]; simp only [conjReflectMul, norm_mul, conjFun, RCLike.norm_conj]
    exact mul_le_mul (norm_le_supNorm hF _) (norm_le_supNorm hF _) (norm_nonneg _) ((norm_nonneg _).trans (norm_le_supNorm hF U))))
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] at h; exact (Complex.re_le_norm _).trans h
end Pairing
omit [YangMills.GaugeGroups.GaugeGroup] in
theorem euclidDot_smul (n x : Point) (r : ℝ) : euclidDot n (r • x) = r * euclidDot n x := dotProduct_smul r n x
theorem reflectionFormBounds_holds : ReflectionFormBounds := @fun a Q hQ ν _ hrp => by exact ⟨upperReflectionForm_isPosSemidef hQ ν hrp, upperReflectionForm_re_le_supNorm_sq hQ ν⟩
