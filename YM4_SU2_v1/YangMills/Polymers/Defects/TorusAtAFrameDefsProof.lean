import YangMills.Polymers.Defects.CellsPutBackProof
import YangMills.Polymers.Defects.CarriedSitesAndPaths
namespace YangMills.Construction.TorusFrames
open BlockAverages TorusFields TorusLumps FrameTransfer LumpContours HoleOnTori StepCosts
open FrameTorusAction (siteOfTorusSite siteOfTorusSite_toTorusSite toTorusSite_siteOfTorusSite
  siteOfTorusSite_siteOfInt siteOfTorusSite_add siteOfTorusSite_sub siteOfTorusSite_unitStep)
variable {F : BlockFrame} {j m : ℕ}
private theorem supDist_siteOfTorusSite [NeZero m] (hm : ∀ k, F.period j k = m) (x y : TorusSite m) :
    LumpContours.supDist (siteOfTorusSite (F := F) j x) (siteOfTorusSite j y) = TorusFields.supDist x y := by
  rw [ClusterExpansionOfAStep.ClassNeighbourhood.frameSupDist_eq_supDist hm,
    toTorusSite_siteOfTorusSite hm, toTorusSite_siteOfTorusSite hm]
theorem sitesOfTorus_thickening (hm : ∀ k, F.period j k = m) [NeZero m] (r : ℕ) (X : Finset (TorusSite m)) :
    sitesOfTorus F j (thickening r X) = thicken r (sitesOfTorus F j X) := by
  ext z; obtain ⟨y, rfl⟩ := (torusSiteEquiv hm).surjective z
  change siteOfTorusSite (F := F) j y ∈ sitesOfTorus F j (thickening r X) ↔
    siteOfTorusSite (F := F) j y ∈ thicken r (sitesOfTorus F j X)
  rw [siteOfTorusSite_mem_sitesOfTorus hm, mem_thickening, HoleSites.mem_thicken_iff,
    sitesOfTorus_eq_image, Finset.exists_mem_image]
  simp only [supDist_siteOfTorusSite hm, TorusFields.supDist_comm]
theorem cutBonds_sitesOfTorus (hm : ∀ k, F.period j k = m) [NeZero m] (X : Finset (TorusSite m)) :
    cutBonds (sitesOfTorus F j X) = (bondsWithin X).image fun c => (siteOfTorusSite (F := F) j c.1, c.2) := by
  let e := (torusSiteEquiv hm).prodCongr (Equiv.refl (Fin 4))
  ext b; obtain ⟨⟨x, i⟩, rfl⟩ := e.surjective b
  refine Iff.trans ?_ (e.injective.mem_finset_image (s := bondsWithin X) (a := (x, i))).symm
  change (siteOfTorusSite (F := F) j x, i) ∈ cutBonds (sitesOfTorus F j X) ↔ (x, i) ∈ bondsWithin X
  simp only [LumpContours.mem_cutBonds, ← siteOfTorusSite_unitStep hm, ← siteOfTorusSite_add hm,
    siteOfTorusSite_mem_sitesOfTorus hm, bondsWithin, Finset.mem_filter, Finset.mem_univ, true_and]
theorem torusFrame_facts (L : ℕ) [NeZero L] (hodd : Odd L) (n : ℕ) [NeZero n]
    (F : BlockFrame) (hFL : F.blockSide = L) (hside : ∀ i, F.extent i = n) :
    (∀ S : Finset (TorusSite n), sitesOfTorus F F.depth (sitesInBlocks L S) = cutBelow F.depth (cellsOfSites F S)) ∧
    (∀ y z : TorusSite n, cellSupDist (torusSiteInFrame F F.top y) (torusSiteInFrame F F.top z) = supDist y z) ∧
    (∀ x : TorusSite (n * L),
      enclosingCell (torusSiteInFrame F F.depth x) = torusSiteInFrame F F.top (parentBlock L x)) ∧
    (∀ (m : ℕ) (X : Finset (TorusSite n)), cellsOfSites F (thickening m X) = thicken m (cellsOfSites F X)) ∧
    (∀ (m : ℕ) (X : Finset (TorusSite (n * L))),
      sitesOfTorus F F.depth (thickening m X) = thicken m (sitesOfTorus F F.depth X)) ∧
    (∀ X : Finset (TorusSite n),
      cutBonds (cellsOfSites F X) = (bondsWithin X).image fun c => (torusSiteInFrame F F.top c.1, c.2)) ∧
    (∀ X : Finset (TorusSite (n * L)),
      cutBonds (sitesOfTorus F F.depth X) = (bondsWithin X).image fun c => (torusSiteInFrame F F.depth c.1, c.2)) ∧
    cellsOfSites F (Finset.univ : Finset (TorusSite n)) = torusCells F ∧ (∀ (s : ℝ) (V : TorusField n),
      TorusFields.IsCold s V → BlockAverages.IsCold (torusCells F) F.top s (readAtLevel F F.top V)) ∧
    ∀ ℓ : StepParameters, ℓ.side = L → L ∣ n →
      (∀ l : Finset (TorusSite n), HoleOnTori.IsTopLump ℓ l → LumpContours.IsLump ℓ.grid (cellsOfSites F l)) ∧
      ∀ (S₀ : Finset (TorusSite n)) (V : TorusField n),
        hotLumps ℓ.grid ℓ.threshold (cellsOfSites F S₀) (readAtLevel F F.top V) =
          (topHotLumps ℓ S₀ V).image (cellsOfSites F) := by
  subst hFL; have hn := TopLevelSites.period_top_of_extent hside
  have ht := TopLevelSites.period_depth_of_extent hside
  have hpos (k) : 0 < F.extent k := by rw [hside]; exact NeZero.pos n
  have hall : cellsOfSites F (Finset.univ : Finset (TorusSite n)) = torusCells F := by
    ext y; refine ⟨fun _ => HoleSavings.TopHotPlaquetteCost.mem_torusCells hpos y, fun _ => ?_⟩
    exact (mem_sitesOfTorus hn Finset.univ y).2 (Finset.mem_univ _)
  refine ⟨?_, ?_, TopLevelSites.enclosingCell_torusSiteInFrame hside, fun r X => sitesOfTorus_thickening hn r X,
    fun r X => sitesOfTorus_thickening ht r X, fun X => cutBonds_sitesOfTorus hn X,
    fun X => cutBonds_sitesOfTorus ht X, hall, ?_, ?_⟩
  · intro S; ext y; obtain ⟨x, rfl⟩ := (torusSiteEquiv ht).surjective y
    change siteOfTorusSite (F := F) F.depth x ∈ sitesOfTorus F F.depth (sitesInBlocks F.blockSide S) ↔
      torusSiteInFrame F F.depth x ∈ cutBelow F.depth (cellsOfSites F S)
    rw [siteOfTorusSite_mem_sitesOfTorus ht, GaugeFixing.mem_cutBelow_depth hpos hodd,
      TopLevelSites.enclosingCell_torusSiteInFrame hside, TopLevelSites.torusSiteInFrame_mem_cellsOfSites_iff hside]
    simp [sitesInBlocks]
  · exact supDist_siteOfTorusSite hn
  · exact fun _ _ => TopLevelSites.isCold_readAtLevel hside
  · intro ℓ hℓ hdvd
    have hE (k) : (stepBlockFrame ℓ.side (n / ℓ.side)).period 0 k = F.period F.top k := by
      rw [hn]; simp only [BlockFrame.period, stepBlockFrame, BlockFrame.top, Nat.sub_zero, zero_add, pow_one]
      exact hℓ.symm ▸ Nat.div_mul_cancel hdvd
    have hat (x' : (stepBlockFrame ℓ.side (n / ℓ.side)).Site 0) : siteOfTorusSite (F := F) F.top (toTorusSite n x') =
      transferSite F F.top x' := funext fun k => FrameTorusAction.intCast_cast_intCast (hn k).symm _
    have hset (l : Finset ((stepBlockFrame ℓ.side (n / ℓ.side)).Site 0)) :
        cellsOfSites F (l.image (toTorusSite n)) = transferSet F F.top l := by
      rw [cellsOfSites, Finset.image_image]; exact Finset.image_congr fun x _ => hat x
    refine ⟨fun l => ?_, fun S₀ V => ?_⟩
    · rintro ⟨x, rfl⟩; exact ⟨transferSite F F.top x, by rw [hset, lumpOf_transferSite hE]⟩
    · have hA : cellsOfSites F S₀ = transferSet F F.top
          (S₀.image (torusSiteInFrame (stepBlockFrame ℓ.side (n / ℓ.side)) 0)) := by
        exact (transferSet_sitesOfTorus hE S₀).symm
      rw [hA, ← transferField_readAtLevel hE V, hotLumps_transfer hE]
      unfold topHotLumps transferLumps; rw [Finset.image_image]
      exact Finset.image_congr fun l _ => (hset l).symm
end YangMills.Construction.TorusFrames
