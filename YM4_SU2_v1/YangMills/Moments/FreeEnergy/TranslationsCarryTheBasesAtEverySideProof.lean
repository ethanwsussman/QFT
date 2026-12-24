import YangMills.Moments.FreeEnergy.TranslationsCarryTheBasesAtEverySide
import YangMills.Polymers.Contours.IsometriesCarryTheKernelProof
set_option linter.unusedSectionVars false
namespace YangMills.Construction.HullTrees
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours
open YangMills.Construction.TorusContours YangMills.Construction.TorusLumps YangMills.Construction.TorusFields
open TranslationKernel
theorem translationCarriesBases : translationCarriesBasesStatement := by
  intro ℓ hodd n _ v W; let F := stepBlockFrame ℓ.side n; let g := translation (-v)
  have hp₀ : ∀ i, F.period F.depth i = n * ℓ.side := stepBlockFrame_period_zero
  have hp₁ : ∀ i, F.period F.top i = n := stepBlockFrame_period_one
  have coarse (y : F.Cell) : coarseMap g y = y + siteOfCoords F.top v := by
    rw [show g = translation (-v) from rfl, coarseMap_translation, BlockAverages.siteOfCoords_neg, sub_neg_eq_add]
  have fine (x : F.Site F.depth) : fineMap g x = x + siteOfCoords F.depth (fun i => (ℓ.side : ℤ) * v i) := by
    have e : (fun i => (F.blockSide : ℤ) * (-v) i) = -fun i => (ℓ.side : ℤ) * v i := funext fun i => mul_neg _ _
    rw [show g = translation (-v) from rfl, fineMap_translation, e, BlockAverages.siteOfCoords_neg, sub_neg_eq_add]
  let W' := TorusFields.translate (siteOfInt fun i => (ℓ.side : ℤ) * v i) W
  have ht : ((TranslationKernel.translation (-v)).scaledLift ℓ.side).Transports W' W := by
    rw [TranslationKernel.scaledLift_translation]
    have he : TorusFields.translate (siteOfInt fun i => (ℓ.side : ℤ) * (-v) i) W' = W := by
      have hv : (siteOfInt (fun i => (ℓ.side : ℤ) * (-v) i) : TorusSite (n * ℓ.side)) =
          -siteOfInt (fun i => (ℓ.side : ℤ) * v i) := funext fun i => by simp [siteOfInt]
      funext x i; rw [hv]; simp [TorusFields.translate, W']
    simpa only [he] using TranslationKernel.translation_transports (fun i => (ℓ.side : ℤ) * (-v) i) W'
  let H := fineHotLumps ℓ (fineLevelField ℓ n W')
  have hh : fineHotLumps ℓ (fineLevelField ℓ n W) = H.image (Finset.image (fineEquiv hp₀ g)) :=
    hotLumps_image (n := n) hodd ℓ.grid ℓ.threshold g ht
  refine ⟨fun y z => ?_, fun b b' c hb => ?_⟩
  · have h := (mem_baseSitesAt_image_iff hp₀ hp₁ g ℓ.baseDepth H y z).symm
    erw [← hh, coarse, fine] at h; exact h
  · have hX : FieldTransported g (fineOffset F.blockSide g) (fineLevelField ℓ n W') (fineLevelField ℓ n W) :=
      fieldTransported_of_transports hp₀ g _ ht
    have hbase : imageBases hp₁ g b' = b := funext fun z => by
      obtain ⟨y, rfl⟩ := (coarseEquiv hp₁ g).surjective z
      change imageBases hp₁ g b' (coarseMap g y) = b (coarseMap g y)
      erw [imageBases_coarseMap, coarse, fine]; exact hb y
    have hc : imageBond g c = (c.1 + siteOfCoords F.top v, c.2) :=
      Prod.ext (((imageBond_of_pos hp₁ g c rfl).1).trans (coarse c.1)) rfl
    have hoff : OffsetsTransported g b' := by
      intro y ξ _; have h := fineMap_siteAtOffset hp₀ g y ξ; unfold siteAtOffset at h
      erw [← h, show g = translation (-v) from rfl, linearPart_translation, fineMap_translation, fineMap_translation]
      unfold minimalOffset; funext i; erw [sub_sub_sub_cancel_right]
    simpa only [← hh, hbase, hc] using! (contourMean_image_of_pos hp₀ hp₁ g ℓ.baseDepth H hX hoff c rfl).symm
end YangMills.Construction.HullTrees
