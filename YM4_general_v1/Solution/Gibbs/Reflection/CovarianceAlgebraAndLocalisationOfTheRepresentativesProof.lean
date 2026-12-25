import Solution.Gibbs.Limits.SpaceAsAMetricSpaceTestFunctionsTranslationsReflectionsProof  import Solution.Gibbs.Towers.IsometriesAreOrthogonalMotions  import Solution.Gibbs.Fields.FunctionsOfSomeOfTheBondsAndClassesStableUnderBoundedLimitsProof  import Solution.Gibbs.Fields.HypercubicActions  set_option autoImplicit false
section  open Set  namespace YangMills.Construction.InfiniteLattice.LatticeSymmetry  variable {a : ℝ} (r : LatticeSymmetry a)
theorem continuous_toFun : Continuous r.toFun := (AmbientPoints.contDiff_of_preservesDist r.preservesDist).continuous
theorem toFun_bijective : Function.Bijective r.toFun := AmbientPoints.bijective_of_preservesDist r.preservesDist
theorem toFun_mem_latticeMotions (ha : a ≠ 0) : r.toFun ∈ affineHyperoctahedralMaps a := by
  obtain ⟨⟨R, hR⟩, h0⟩ := AmbientPoints.exists_linearEquiv_add_apply_zero r.preservesDist, ((r.pointMap 0).2 : r.toFun 0 ∈ latticeSubgroup a); have hscale (i : Fin 4) : (Pi.single i a : AmbientSpace) = a • (Pi.single i 1 : AmbientSpace) := (by simp [← Pi.single_smul]); have hs (i : Fin 4) : R (Pi.single i 1) ∈ signedUnitVectors := by obtain ⟨j, h⟩ := r.exists_signed_step i; rw [hR, add_sub_cancel_right, hscale, hscale, map_smul, ← smul_neg] at h; exact ⟨j, h.imp (fun p => smul_right_injective _ ha p) (fun p => smul_right_injective _ ha p)⟩
  exact ⟨R, ((LatticeSymmetryGroup.signedUnitVectors_finite.injOn_iff_bijOn_of_mapsTo (show MapsTo R signedUnitVectors signedUnitVectors by
    rintro _ ⟨i, rfl | rfl⟩
    · exact hs i
    · obtain ⟨j, e | e⟩ := hs i
      · exact ⟨j, Or.inr (by rw [map_neg, e])⟩
      · exact ⟨j, Or.inl (by rw [map_neg, e, neg_neg])⟩)).mp R.injective.injOn).image_eq, ⟨r.toFun 0, h0⟩, funext hR⟩
end YangMills.Construction.InfiniteLattice.LatticeSymmetry  end  section  open MeasureTheory Set  namespace YangMills.Construction.ReflectionPositivity.RepresentativeCovariance  open InfiniteLattice (AmbientSpace)  open SeparatedTuples (IsDisjointlySupported RealValued)
theorem isDisjointlySupported_map_comp (e : AmbientSpace ≃ₜ AmbientSpace) (he : ContDiff ℝ 1 e.symm) {X : List RealValued} (hX : IsDisjointlySupported X) : IsDisjointlySupported (X.map fun f => f ∘ e.symm) := by exact ⟨@fun g hg => (by obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg; obtain ⟨h1, h2⟩ := hX.1 f hf; exact ⟨(show ContDiff ℝ 1 f from h1).comp he, h2.comp_homeomorph e.symm⟩), (by rw [List.pairwise_map]; exact hX.2.imp (@fun f h hfh => by rw [tsupport_comp_eq_preimage, tsupport_comp_eq_preimage]; exact hfh.preimage _))⟩
