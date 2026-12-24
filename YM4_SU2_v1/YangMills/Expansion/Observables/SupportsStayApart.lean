import YangMills.Expansion.Observables.WilsonWeightHasTheExpansionOfTheResponseProof
namespace YangMills.Construction.ResponseInTheExpansion
open TorusFields TorusLumps WeightedResponses
theorem supportsSeparatedAtLowerLevels_holds :
  ∀ (L : ℕ) [NeZero L], Odd L → ∀ (K t n : ℕ) [NeZero n], t ≤ K → ∀ (d : ℝ) (h h' : PlaquetteWeight (fineSide L t n)),
    SupportsSeparated L K d h h' → ∀ Y ∈ thickening 2 (weightSupportSites L t n h),
      ∀ Y' ∈ thickening 2 (weightSupportSites L t n h'), d * (L : ℝ) ^ (K - t) - 5 ≤ supDist Y Y' := by
  intro L _ hL K t n _ htK d h h' hap Y hY Y' hY'
  classical
  obtain ⟨y, hy, hYy⟩ := (Finset.mem_filter.1 hY).2; obtain ⟨y', hy', hYy'⟩ := (Finset.mem_filter.1 hY').2
  obtain ⟨p, hp, hne⟩ := (Finset.mem_filter.1 hy).2; obtain ⟨p', hp', hne'⟩ := (Finset.mem_filter.1 hy').2
  have hd : d ≤ barycentreDist L K p p' := hap ⟨p, hp.1⟩ ⟨p', hp'.1⟩ hne hne'
  have hfar := SupportsSeparated.supDist_doubledBarycentre_le L hL t n y y' p p' hp hp'
  have hLpos : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hfarR : (_root_.YangMills.Construction.TorusFields.supDist (doubledBarycentre p) (doubledBarycentre p') : ℝ) ≤
      2 * (L : ℝ) ^ t * (1 + _root_.YangMills.Construction.TorusFields.supDist y y') := by
    exact_mod_cast hfar
  have hKt : (L : ℝ) ^ K = (L : ℝ) ^ t * (L : ℝ) ^ (K - t) := by rw [← pow_add, Nat.add_sub_cancel' htK]
  have hbar : d * (L : ℝ) ^ (K - t) ≤ 1 + _root_.YangMills.Construction.TorusFields.supDist y y' := by
    have h1 : d * (2 * (L : ℝ) ^ K) ≤ (_root_.YangMills.Construction.TorusFields.supDist (doubledBarycentre p) (doubledBarycentre p') : ℝ) := by
      have := hd; rwa [barycentreDist, le_div_iff₀ (by positivity)] at this
    have h2 : (2 * (L : ℝ) ^ t) * (d * (L : ℝ) ^ (K - t)) ≤ (2 * (L : ℝ) ^ t) * (1 + _root_.YangMills.Construction.TorusFields.supDist y y') := by
      calc (2 * (L : ℝ) ^ t) * (d * (L : ℝ) ^ (K - t)) = d * (2 * (L : ℝ) ^ K) := by rw [hKt]; ring
        _ ≤ _ := h1.trans hfarR
    exact le_of_mul_le_mul_left h2 (by positivity)
  have htri : _root_.YangMills.Construction.TorusFields.supDist y y' ≤ _root_.YangMills.Construction.TorusFields.supDist y Y + _root_.YangMills.Construction.TorusFields.supDist Y Y' + _root_.YangMills.Construction.TorusFields.supDist Y' y' :=
    (_root_.YangMills.Construction.TorusFields.supDist_triangle y Y' y').trans (Nat.add_le_add_right (_root_.YangMills.Construction.TorusFields.supDist_triangle y Y Y') _)
  have hc1 := _root_.YangMills.Construction.TorusFields.supDist_comm y Y
  have hsum : _root_.YangMills.Construction.TorusFields.supDist y y' ≤ _root_.YangMills.Construction.TorusFields.supDist Y Y' + 4 := by omega
  have hsumR : (_root_.YangMills.Construction.TorusFields.supDist y y' : ℝ) ≤ _root_.YangMills.Construction.TorusFields.supDist Y Y' + 4 := by exact_mod_cast hsum
  linarith
end YangMills.Construction.ResponseInTheExpansion
