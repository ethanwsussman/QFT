import Solution.Continuum.MultilinearityOfALimitFunctional  import Solution.Gibbs.Limits.SpaceAsAMetricSpaceTestFunctionsTranslationsReflectionsProof  import Solution.Continuum.Schwinger.SharpNormOnFunctionsOfClassC1  import Solution.Continuum.Tests.RulesOfTheOrthogonalAction  import Solution.Response.MultilinearityAndInversionOfTheConnectedFunctionsProof  set_option autoImplicit false
section  open YangMills.Construction.ReflectionPositivity.AxisMirror  namespace YangMills.Construction.TestSpaces  variable {n : ℕ}
theorem ofFn_mem_ambientSeparatedN (X : SepTupleOfCard n) : (List.ofFn X.1 : Ambient.FnList) ∈ Ambient.separatedN n := ⟨List.length_ofFn, TupleLists.isDisjointlySupported_ofFn X⟩
noncomputable def sepTupleListEquiv (n : ℕ) : SepTupleOfCard n ≃ Ambient.separatedN n where
  toFun X := ⟨List.ofFn X.1, ofFn_mem_ambientSeparatedN X⟩
  invFun Y := ⟨fun i => Y.1.get (Fin.cast Y.2.1.symm i), by
    rcases Y with ⟨l, hl, h⟩; subst n
    exact TupleLists.get_mem_disjointSupportTuples ⟨l, h⟩⟩
  left_inv X := Subtype.ext (funext fun i => (List.get_ofFn X.1 _).trans (congrArg X.1 (Fin.ext rfl)))
  right_inv Y := Subtype.ext (List.ext_get (by simpa using Y.2.1.symm) fun i h₁ h₂ => by simp)
end YangMills.Construction.TestSpaces  end  namespace YangMills.Construction  namespace TestSpaces  namespace TupleIdentities  variable {n : ℕ}
theorem cumulant_pair_centered {m : SepTuple → ℝ} (h : ∀ Y : SepTupleOfCard 1, m ⟨1,Y⟩ = 0) (X : SepTupleOfCard 2) : m ⟨2,X⟩ = cumulant m X := by let w (B : Finset (Fin 2)) := m ⟨B.card, sepRestrict X B⟩; have hs (n : ℕ) (hh : n = 1) (Y : SepTupleOfCard n) : m ⟨n,Y⟩ = 0 := (by subst n; exact h Y); have hzero : w {0} = 0 := hs ({0} : Finset (Fin 2)).card (by simp) (sepRestrict X {0}); rw [cumulant_eq_sum_partitions]; change m ⟨2,X⟩ = ∑ π : Finpartition (Finset.univ : Finset (Fin 2)), Cumulants.partitionWeight w π.parts; rw [Cumulants.mobiusMomentPolynomialTwo, hzero, zero_mul, sub_zero, show ({0,1} : Finset (Fin 2)) = Finset.univ by decide]; exact congrArg m (sepRestrict_univ X).symm
theorem mixtureMoments_pair (S : CentredMoments) (X : SepTupleOfCard 2) : mixtureMoments S ⟨2,X⟩ = S 2 le_rfl X := cumulant_pair_centered (m := S.moments) S.single X
