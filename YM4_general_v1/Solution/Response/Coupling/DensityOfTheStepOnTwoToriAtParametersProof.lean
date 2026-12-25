import Solution.Polymers.Contours.OffsetsOfAContour  import Solution.Polymers.Contours.FitsOfASetting  set_option autoImplicit false
section  namespace YangMills.Construction.NearFields  open scoped Quaternion  open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.TorusLumps YangMills.Construction.TorusContours YangMills.Construction.ContourOffsets  variable {F : BlockFrame} [∀ j i, NeZero (F.period j i)]
theorem siteAtOffset_mem_sitesBelow_of_inSlab {y : F.Cell} {i : Fin 4} {u : Fin 4 → ℤ} (hu : InSlab F.blockSide i u) (hL : Odd F.blockSide) : (siteAtOffset y u : F.Site F.depth) ∈ sitesBelow F.depth y ∨ (siteAtOffset y u : F.Site F.depth) ∈ sitesBelow F.depth (y + unitStep F.top i) := by
  obtain ⟨s, hs⟩ := hL; have ht : ((F.blockSide : ℤ) - 1) / 2 = s := (by omega); by_cases hc : u i ≤ s
  · refine Or.inl ((TorusContours.mem_sitesBelow_iff y _).mpr ⟨u, TorusContours.mem_centredCube_iff.mpr fun k => ?_, rfl⟩); have := hu k
    by_cases hk : k = i <;> simp [slabLower, slabUpper, ht, hk] at this ⊢ <;> omega
  · refine Or.inr ((TorusContours.mem_sitesBelow_iff _ _).mpr ⟨u - Pi.single i (F.blockSide : ℤ), TorusContours.mem_centredCube_iff.mpr fun k => ?_, ?_⟩)
    · have := hu k
      by_cases hk : k = i <;> simp [slabLower, slabUpper, ht, hk] at this ⊢ <;> omega
    · rw [BlockLocality.siteAtOffset_add_unitStep, sub_add_cancel]
end YangMills.Construction.NearFields  open scoped Quaternion  namespace YangMills.Construction.ContourMean  open BlockAverages LumpContours TorusLumps TorusContours ContourOffsets Classical  variable {F : BlockFrame} [∀ j i, NeZero (F.period j i)]
theorem contourPath_congr {b b' : F.Cell → F.Site F.depth} {y : F.Cell} {i : Fin 4} (hy : b y = b' y) (hy' : b (y + unitStep F.top i) = b' (y + unitStep F.top i)) (ξ : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) : contourPath b (y, i) ξ π = contourPath b' (y, i) ξ π := by simp only [contourPath, hy, hy']
theorem usedContours_congr {J₀ : ℕ} {h h' : Finset (Finset (F.Site F.depth))} {b b' : F.Cell → F.Site F.depth} {y : F.Cell} {i : Fin 4} (hl : nearbyLumps h y = nearbyLumps h' y) (hl' : nearbyLumps h (y + unitStep F.top i) = nearbyLumps h' (y + unitStep F.top i)) (hy : b y = b' y) (hy' : b (y + unitStep F.top i) = b' (y + unitStep F.top i)) : usedContours J₀ h b (y, i) = usedContours J₀ h' b' (y, i) := by
  have hnear {a : F.Cell} (e : nearbyLumps h a = nearbyLumps h' a) : excludedBoxes J₀ h a = excludedBoxes J₀ h' a := if_congr (by simp only [IsCrowded, e]) rfl (congrArg (Finset.image _) e)
  suffices hgood : ((allContours F).filter fun e => IsGoodContour J₀ h b (y, i) e.1 e.2) = ((allContours F).filter fun e => IsGoodContour J₀ h' b' (y, i) e.1 e.2) from if_congr (by simp only [IsCrowded, hl, hl', hgood]) rfl hgood
  exact Finset.filter_congr fun e _ => by simp only [IsGoodContour, contourPath_congr hy hy', hy, hnear hl, hnear hl']
theorem siteAtOffset_add_unitStep {y : F.Cell} (i k : Fin 4) (u : Fin 4 → ℤ) : (siteAtOffset y u : F.Site F.depth) + unitStep F.depth k = siteAtOffset y (u + Pi.single k 1) := by simp only [siteAtOffset, unitStep, _root_.YangMills.Construction.TorusContours.siteOfCoords_add, add_assoc]
end YangMills.Construction.ContourMean  end  section  open Classical MeasureTheory  namespace YangMills.Construction.TorusLumps  variable {ℓ : StepParameters}
theorem StepParameters.weight_zero (ℓ : StepParameters) : ℓ.weight 0 = 1 := by simp [StepParameters.weight]
end YangMills.Construction.TorusLumps  end  namespace YangMills.Construction.RunningCouplingSlope.TorusComparison  open BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps FrameTorusAction
-- Transfer
variable {F : BlockFrame} {m j : ℕ}
theorem mixedDeriv_eq_bondDeriv (hp : ∀ i, F.period j i = m) {G : F.GaugeField j → ℝ} {G' : TorusField m → ℝ} (hG : ∀ V, G' V = G (readAtLevel F j V)) {k : ℕ} (V : TorusField m) (c : Fin k → TorusBond m) (X : Fin k → imaginaryQuaternions) : mixedDeriv G' V c X = bondDeriv G (readAtLevel F j V) (fun l => bondOfTorusBond j (c l)) X := by simp only [mixedDeriv, bondDeriv, hG, readAtLevel_perturb hp]
theorem bondOfTorusBond_bondFrom (hp : ∀ i, F.period j i = m) {k : ℕ} (z : TorusSite m) (h : Fin k → (Fin 4 → ℤ) × Fin 4) : (fun l => bondOfTorusBond (F := F) j (bondFrom z (h l))) = bondsAt (siteOfTorusSite j z) h := funext fun l => by simp only [bondOfTorusBond, bondFrom, bondsAt, siteOfTorusSite_add hp, siteOfTorusSite_siteOfInt hp]
