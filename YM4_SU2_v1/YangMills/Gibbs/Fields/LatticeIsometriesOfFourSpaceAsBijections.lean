import YangMills.Gibbs.Limits.SpaceAsAMetricSpaceTestFunctionsTranslationsReflectionsProof
import YangMills.Gibbs.Fields.LatticeMotionsAndHalfSpaces
import YangMills.Gibbs.Towers.IsometriesAreOrthogonalMotions
open Set
namespace YangMills.Construction.InfiniteLattice.LatticeSymmetry
variable {a : ℝ} (r : LatticeSymmetry a)
theorem continuous_toFun : Continuous r.toFun := (AmbientPoints.contDiff_of_preservesDist r.preservesDist).continuous
theorem toFun_bijective : Function.Bijective r.toFun := AmbientPoints.bijective_of_preservesDist r.preservesDist
theorem toFun_mem_latticeMotions (ha : a ≠ 0) : r.toFun ∈ affineHyperoctahedralMaps a := by
  obtain ⟨R, hR⟩ := AmbientPoints.exists_linearEquiv_add_apply_zero r.preservesDist
  have h0 : r.toFun 0 ∈ latticeSubgroup a := (r.pointMap 0).2
  have hscale (i : Fin 4) : (Pi.single i a : AmbientSpace) = a • (Pi.single i 1 : AmbientSpace) := by
    simp [← Pi.single_smul]
  have hs (i : Fin 4) : R (Pi.single i 1) ∈ signedUnitVectors := by
    obtain ⟨j, h⟩ := r.exists_signed_step i
    rw [hR, add_sub_cancel_right, hscale, hscale, map_smul, ← smul_neg] at h
    exact ⟨j, h.imp (fun p => smul_right_injective _ ha p) (fun p => smul_right_injective _ ha p)⟩
  have hm : MapsTo R signedUnitVectors signedUnitVectors := by
    rintro _ ⟨i, rfl | rfl⟩
    · exact hs i
    · obtain ⟨j, e | e⟩ := hs i
      · exact ⟨j, Or.inr (by rw [map_neg, e])⟩
      · exact ⟨j, Or.inl (by rw [map_neg, e, neg_neg])⟩
  have hbij := (LatticeSymmetryGroup.signedUnitVectors_finite.injOn_iff_bijOn_of_mapsTo hm).mp R.injective.injOn
  exact ⟨R, hbij.image_eq, ⟨r.toFun 0, h0⟩, funext hR⟩
end YangMills.Construction.InfiniteLattice.LatticeSymmetry
