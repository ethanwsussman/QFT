import Solution.Polymers.Contours.ClassesOfTheGas  import Solution.Polymers.Defects.TopHotPlaquettesPayProof  set_option autoImplicit false
section  open scoped Classical  namespace YangMills.Construction.TopLevelSites  open BlockAverages LumpContours HoleBounds TorusFields TorusLumps StepCosts  open ColdStepAtMirrorFrames hiding StepParameters  section Torus  variable {F : BlockFrame} {n : ℕ} [NeZero n]
theorem cellsOfSites_univ (hn : ∀ i, F.extent i = n) : cellsOfSites F (Finset.univ : Finset (TorusSite n)) = finiteCells F := by
  ext c; rw [mem_cellsOfSites_iff hn]; have hs : ∀ i, 0 < F.extent i := fun i => by rw [hn]; exact Nat.pos_of_ne_zero (NeZero.ne n)
  simp [mem_finiteCells hs c]
theorem isOrthantRegular_finiteCells (hs : ∀ i, 0 < F.extent i) (m : ℕ) : IsOrthantRegular (finiteCells F) m := fun _ => ⟨fun _ => 1, fun _ => Or.inl rfl, fun _ _ _ _ _ _ => mem_finiteCells hs _⟩
theorem isCold_readAtLevel {S : Finset F.Cell} {s : ℝ} {W : TorusField n} (hn : ∀ i, F.extent i = n) (h : TorusFields.IsCold s W) : BlockAverages.IsCold S F.top s (readAtLevel F F.top W) := by rintro ⟨c, μ, ν⟩ hp; have hlt : μ < ν := (Finset.mem_filter.mp hp).2.1; exact lt_of_eq_of_lt (plaquetteDefect_readAtLevel_eq (period_top_of_extent hn) _ _ _ _) (h _ _ _ hlt)
theorem valMinAbs_intCast_cast {p N : ℕ} (hp : p = N) (a : ZMod p) : ((((ZMod.cast a : ℤ)) : ZMod N)).valMinAbs = a.valMinAbs := by subst hp; rw [ZMod.intCast_zmod_cast]
end Torus  section Situations  variable {ℓ : StepParameters} {n : ℕ} [NeZero n]
theorem isLump_image_torusLumpOf {F : BlockFrame} (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) (hn : ∀ i, F.extent i = n) (z : TorusSite n) : open Classical in IsLump ℓ.grid ((torusLumpOf ℓ z).image (torusSiteInFrame F F.top)) := ⟨torusSiteInFrame F F.top z, by
  have e := TorusLumps.image_lumpOf_of_siteOfCoords hfit hLn (toTorusSite_siteOfCoords (period_top_of_extent hn)) (torusSiteInFrame F F.top z)
  rw [toTorusSite_torusSiteInFrame (period_top_of_extent hn)] at e; rw [← e, Finset.image_image]
  rw [(show (torusSiteInFrame F F.top ∘ toTorusSite n : F.Cell → F.Cell) = id from funext fun c => torusSiteInFrame_toTorusSite (period_top_of_extent hn) c), Finset.image_id]⟩
theorem mem_centredCube_iff_offset {m : ℕ} {h : Fin 4 → ℤ} : h ∈ centredCube (2 * m + 1) ↔ OffsetInBox m h := by simp only [PotentialMeans.mem_centredCube_odd_iff, OffsetInBox, abs_le]
section ParentBlocks  variable {F : BlockFrame} [NeZero (n * F.blockSide)]
theorem parentBlock_at_fineSite (hn : ∀ i, F.extent i = n) (x : F.Site F.depth) : parentBlock F.blockSide (toTorusSite (n * F.blockSide) x) = toTorusSite n (enclosingCell x) := by have h := enclosingCell_torusSiteInFrame hn (toTorusSite (n * F.blockSide) x); rw [torusSiteInFrame_toTorusSite (period_depth_of_extent hn)] at h; rw [h, toTorusSite_torusSiteInFrame (period_top_of_extent hn)]
theorem supDist_parentBlock_of_mem_cutBelow (hn : ∀ i, F.extent i = n) (hL : Odd F.blockSide) {y : F.Cell} {z : F.Site F.depth} {r : ℕ} (hz : z ∈ cutBelow F.depth (cellBall y r)) : _root_.YangMills.Construction.TorusFields.supDist (parentBlock F.blockSide (toTorusSite (n * F.blockSide) z)) (toTorusSite n y) ≤ r := by
  have hs : ∀ i, 0 < F.extent i := fun i => by rw [hn]; exact Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨e, he, hcell⟩ := Finset.mem_image.mp ((GaugeFixing.mem_cutBelow_depth hs hL (cellBall y r) z).mp hz); rw [parentBlock_at_fineSite hn, ← hcell, toTorusSite_add (period_top_of_extent hn), toTorusSite_siteOfCoords (period_top_of_extent hn), _root_.YangMills.Construction.TorusFields.supDist_comm]; exact TorusFields.supDist_add_le_of_offsetInBox _ (mem_centredCube_iff_offset.mp he)
end ParentBlocks
theorem mem_biUnion_thicken_iff {F : BlockFrame} (hn : ∀ i, F.extent i = n) (R : ℕ) (X : Finset (Finset (TorusSite n))) (c : F.Cell) : open Classical in c ∈ (X.image fun l =>
    l.image (torusSiteInFrame F F.top)).biUnion (thicken R) ↔ toTorusSite n c ∈ thickening R (X.biUnion id) := by
  have hp := period_top_of_extent hn; rw [Finset.mem_biUnion, Finset.exists_mem_image, mem_thickening]; simp only [HoleSites.mem_thicken_iff, Finset.exists_mem_image, ClusterExpansionOfAStep.ClassNeighbourhood.frameSupDist_eq_supDist hp, toTorusSite_torusSiteInFrame hp]; exact ⟨fun ⟨l, hl, x, hx, hd⟩ => (⟨x, Finset.mem_biUnion.mpr ⟨l, hl, hx⟩, by rwa [supDist_comm]⟩), fun ⟨x, hx, hd⟩ => (by obtain ⟨l, hl, hx⟩ := Finset.mem_biUnion.mp hx; exact ⟨l, hl, x, hx, by rwa [supDist_comm]⟩)⟩
theorem isOrthantRegular_cellsOfSites_compl_lumps {F : BlockFrame} (hc : ComplementOfThickenedLumpsRegular) (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) (hn : ∀ i, F.extent i = n) (𝓗 : Finset (Finset (TorusSite n))) (hlumps : ∀ l ∈ 𝓗, ∃ z, l = torusLumpOf ℓ z) : IsOrthantRegular (cellsOfSites F (Finset.univ \ thickening lumpRange (𝓗.biUnion id))) 2047 := by
  set H : Finset (Finset F.Cell) := 𝓗.image fun l => l.image (torusSiteInFrame F F.top) with hH
  have hs : ∀ i, 0 < F.extent i := fun i => by rw [hn]; exact Nat.pos_of_ne_zero (NeZero.ne n)
  have hlump (l) (hl : l ∈ H) : IsLump ℓ.grid l := by
    obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.mp hl; obtain ⟨z, rfl⟩ := hlumps l₀ hl₀; convert isLump_image_torusLumpOf hfit hLn hn z
  have hreg := hc.2 ℓ.side ℓ.grid F H hfit.L_odd hs (fun i => by rw [hn]; exact hLn) hlump; have hnear (c : F.Cell) : c ∈ lumpsNeighbourhood H ↔ toTorusSite n c ∈ thickening lumpRange (𝓗.biUnion id) := mem_biUnion_thicken_iff hn lumpRange 𝓗 c
  rwa [← (show cellsOffLumps F H = cellsOfSites F (Finset.univ \ thickening lumpRange (𝓗.biUnion id)) by ext c; rw [mem_cellsOfSites_iff hn]; unfold cellsOffLumps; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, HoleSavings.TopHotPlaquetteCost.mem_torusCells hs c, hnear])]
end Situations
-- Bonds
variable {F : BlockFrame} {n : ℕ} [NeZero n]
instance (L t : ℕ) [NeZero L] : NeZero (n * (torusFrame L t n).blockSide) := ⟨mul_ne_zero (NeZero.ne n) (NeZero.ne L)⟩
instance (L : ℕ) [NeZero L] : NeZero (n * (stepBlockFrame L n).blockSide) := ⟨mul_ne_zero (NeZero.ne n) (NeZero.ne L)⟩
theorem cellOffset_torusSiteInFrame (hn : ∀ i, F.extent i = n) (hL : Odd F.blockSide) (h2 : 2 ≤ n) [NeZero (n * F.blockSide)] (x : TorusSite (n * F.blockSide)) (l : Fin 4) : cellOffset (torusSiteInFrame F F.depth x) l = offsetFromCentre F.blockSide ((x l).cast : ℤ) := by
  have hs : ∀ i, 2 ≤ F.extent i := fun i => by rw [hn]; exact h2
  obtain ⟨hc, he⟩ := centre_cellOffset hL hs (torusSiteInFrame F F.depth x); obtain ⟨e, hcoord⟩ := BlockOffsets.siteCoords_offset hL hs (enclosingCell (torusSiteInFrame F F.depth x)) _ hc l; rw [he, siteCoords_torusSiteInFrame (period_depth_of_extent hn)] at hcoord; have hLpos : 0 < F.blockSide := hL.pos; have hb := (mem_centredCube_iff _).mp hc l; rw [hcoord]; have e3 : (F.blockSide : ℤ) * siteCoords (enclosingCell (torusSiteInFrame F F.depth x)) l + cellOffset (torusSiteInFrame F F.depth x) l + (F.extent l : ℤ) * F.blockSide * e = ((F.blockSide : ℤ) * siteCoords (enclosingCell (torusSiteInFrame F F.depth x)) l + (F.extent l : ℤ) * F.blockSide * e) + cellOffset (torusSiteInFrame F F.depth x) l := (by ring); rw [e3, offsetFromCentre_add_of_dvd hLpos hL _ _ ⟨siteCoords (enclosingCell (torusSiteInFrame F F.depth x)) l + (F.extent l : ℤ) * e, by ring⟩ (abs_le.mpr hb)]
theorem isAxialTreeBond_torusSiteInFrame_iff (hn : ∀ i, F.extent i = n) (hL : Odd F.blockSide) (h2 : 2 ≤ n) [NeZero (n * F.blockSide)] (x : TorusSite (n * F.blockSide)) (i : Fin 4) : IsAxialTreeBond (torusSiteInFrame F F.depth x, i) ↔ IsTreeOffset F.blockSide ((fun l => offsetFromCentre F.blockSide ((x l).cast : ℤ)), i) := by
  have hs : ∀ i, 2 ≤ F.extent i := fun i => (hn i).symm ▸ h2
  obtain ⟨hc, he⟩ := centre_cellOffset hL hs (torusSiteInFrame F F.depth x)
  rw [← funext (cellOffset_torusSiteInFrame hn hL h2 x)]
  simpa only [he] using isAxialTreeBond_iff hL hs (BlockAverages.enclosingCell (torusSiteInFrame F F.depth x)) _ hc i
end YangMills.Construction.TopLevelSites  namespace YangMills.Construction.ClusterExpansionOfAStep.CoarseFactors  open BlockAverages StepCosts TorusFields TorusLumps  variable {n : ℕ} [NeZero n]
theorem image_toTorusSite_injective (ℓ : StepParameters) : Function.Injective (fun l : Finset ((stepBlockFrame ℓ.side n).Site 0) => l.image (toTorusSite (n * ℓ.side))) := Finset.image_injective fun _ _ h => TopLevelSites.toTorusSite_injective (N := n * ℓ.side) (F := stepBlockFrame ℓ.side n) (j := 0) (fun i => by simp [BlockFrame.period, stepBlockFrame, BlockFrame.top]) h
end YangMills.Construction.ClusterExpansionOfAStep.CoarseFactors  namespace YangMills.Construction.InBoxTransfer  open TorusFields
alias supDist_le_two_of_mem_plaquetteVertices := TorusLumps.supDist_plaquette_origin
end YangMills.Construction.InBoxTransfer  end  namespace YangMills.Construction.RunningCouplingSlope.TorusComparison  open BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps FrameTorusAction  variable {F : BlockFrame} {m j : ℕ}
theorem siteSupDist_eq_supDist (hp : ∀ i, F.period j i = m) (y z : F.Site j) : siteSupDist y z = supDist (toTorusSite m y) (toTorusSite m z) := by refine congrArg (fun g : Fin 4 → ℕ => Finset.univ.sup g) (funext fun i => ?_); have hs : toTorusSite m (y - z) = toTorusSite m y - toTorusSite m z := map_sub (AddMonoidHom.mk' (toTorusSite m) (toTorusSite_add hp)) y z; have h := congrFun hs i; simp only [Pi.sub_apply] at h; rw [← h]; exact (congrArg Int.natAbs (TopLevelSites.valMinAbs_intCast_cast (hp i) ((y - z) i))).symm
