import Solution.Renormalization.Defects.ClassLength  import Solution.Ultraviolet.MarkedExpansions.UVCompactScores
/-! Varying the incoming labels in a fixed shape leaves the reference fine field unchanged. On the selected blocks the occupied slots are in bijection with the union of the selected fine components. -/  namespace YangMills.GaugeGroups.SimpleModel.RG.LocalRecords  open Construction TorusFields  open TorusLumps (BlockShape ShapeLabelData sitesInBlocks parentBlock glueLabel)  open ClusterExpansionOfAStep (mem_sitesInBlocks)  open scoped Classical
variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {Y U : Finset (TorusSite n)} (hU : U ⊆ Y) (ω : Y → CoarseLabel S R.labels.Ω R.params.side) (σ : U → Option (BlockShape R.params.side)) (g : ShapeLinkData S σ) (u v : ShapeLabelData R.labels.Ω σ)
noncomputable abbrev fillShape : CoarseState R n := ⟨Y,glueLabel Y U ω (labelsOfShapes σ (u,g))⟩
local notation "q" => fillShape (R:=R) ω σ g
local notation "T" => shapeState (R:=R) U σ
local notation "K" => shapeLabelSites (R:=R) U σ
local notation "L" => R.params.side
include hU in
theorem read_shape (y : TorusSite n) : coarseLabelAt (q u) y = if y ∈ U then coarseLabelAt (T (u,g)) y else coarseLabelAt (⟨Y,ω⟩ : CoarseState R n) y := if hy : y ∈ U then (by simp only [fillShape,glueLabel,coarseLabelAt,shapeState,dite_eq_left (hU hy), dite_eq_left hy,ite_eq_left hy]) else (by simp only [fillShape,glueLabel,coarseLabelAt,shapeState,dite_eq_right hy,ite_eq_right hy])
include hU in
theorem shape_support : (q u).labelSet ∩ sitesInBlocks L U = K := by rw [← labelSet_shapeState (R:=R) U σ (u,g)]; ext z; rw [Finset.mem_inter,mem_sitesInBlocks,mem_labelSet,mem_labelSet,labelAt_eq_storedSiteLabel, labelAt_eq_storedSiteLabel,read_shape hU]; exact if h : parentBlock L z ∈ U then (by rw [ite_eq_left h,and_iff_left h]) else (by simp [h,coarseLabelAt,storedSiteLabel])
theorem shape_bad : (q u).storedBadBonds = (q v).storedBadBonds := by
  suffices hf : (q u).flags = (q v).flags by rw [CoarseState.storedBadBonds,CoarseState.storedBadBonds,hf]
  funext y; unfold CoarseState.flags; refine if h : y ∈ Y then ?_ else (by simp only [fillShape,dite_eq_right h])
  · simp only [fillShape,glueLabel,dite_eq_left h]; by_cases ht : y ∈ U
    · { simp only [dite_eq_left ht,labelsOfShapes,labelShape_labelOfShape] }; · { rw [dite_eq_right ht,dite_eq_right ht] }
include hU
theorem shape_outside {z : TorusSite (n*L)} (hz : parentBlock L z ∉ U) : (q u).labelAt z = (q v).labelAt z := by rw [labelAt_eq_storedSiteLabel,labelAt_eq_storedSiteLabel,read_shape hU,read_shape hU, ite_eq_right hz,ite_eq_right hz]
theorem shape_support_eq : (q u).labelSet = (q v).labelSet := by ext z; exact if hz : parentBlock L z ∈ U then (by simpa only [Finset.mem_inter,and_iff_left (mem_sitesInBlocks.mpr hz)] using (Finset.ext_iff.mp ((shape_support hU ω σ g u).trans (shape_support hU ω σ g v).symm) z)) else (by rw [mem_labelSet,mem_labelSet,shape_outside hU ω σ g u v hz])
theorem shape_field (hp : R.params.Admissible) (V : S.Links n) : openField hp V (q u) 0 = openField hp V (q v) 0 := by
  have hb : openBonds V (q u) = openBonds V (q v) := by rw [openBonds,openBonds,shape_bad ω σ g u v,shape_support_eq hU ω σ g u v]
  simp only [openField,zero_add,openCentre,(show (q u).storedField = (q v).storedField by
    funext x i; rw [CoarseState.storedField,CoarseState.storedField,fieldWithStoredLinks_eq,fieldWithStoredLinks_eq, read_shape hU,read_shape hU]; by_cases h : parentBlock L x ∈ U
    · rw [ite_eq_left h,ite_eq_left h,← fieldWithStoredLinks_eq,← fieldWithStoredLinks_eq, fieldWithStoredLinks_shapeState,fieldWithStoredLinks_shapeState]
    · rw [ite_eq_right h,ite_eq_right h])]
  exact congrArg (fun Z => fieldOfFree V (q v).storedField Z (fun c => GaugeDatum.ExponentialLocalCharts.expToGroup (StepSetup.mirrorFrames hp n V c.val))) hb
theorem shape_label {z : TorusSite (n*L)} (hz : z ∈ K) : (q u).labelAt z = Sum.inr (u ((shapeLabelEquiv (R:=R) U σ).symm ⟨z,hz⟩)) := by have h := hz; rw [← shape_support hU ω σ g u] at h; rw [labelAt_eq_storedSiteLabel,read_shape hU, ite_eq_left (mem_sitesInBlocks.mp (Finset.mem_inter.mp h).2),← labelAt_eq_storedSiteLabel, labelAt_eq_inr_labeling _ ⟨_,(show z ∈ (T (u,g)).labelSet by rw [labelSet_shapeState]; exact hz)⟩,labeling_shapeState _ _ _ _ _ hz]
theorem shape_glue {A : Finset (TorusSite (n*L))} (ha : A = K) (z : TorusSite (n*L)) (hu : z ∈ (q u).labelSet) (hv : z ∈ (q v).labelSet) : (q u).labeling ⟨z,hu⟩ = glueLabel (q v).labelSet A (q v).labeling (fun a => u ((shapeLabelEquiv (R:=R) U σ).symm ⟨a.val,ha ▸ a.property⟩)) ⟨z,hv⟩ := by
  apply Sum.inr.inj (α:=Unit); rw [← labelAt_eq_inr_labeling]; refine if hz : z ∈ A then (by simp only [glueLabel,dite_eq_left hz]; exact shape_label hU ω σ g u (ha ▸ hz)) else ?_; simp only [glueLabel,dite_eq_right hz]
  exact (shape_outside hU ω σ g u v (show parentBlock L z ∉ U from fun h => hz (by
    rw [ha,← shape_support hU ω σ g u]
    exact Finset.mem_inter.mpr ⟨hu,mem_sitesInBlocks.mpr h⟩))).trans (labelAt_eq_inr_labeling _ ⟨_,hv⟩)
include ω in
theorem shape_scores (s : R.labels.Ω → ℝ) (r : ℝ) {A : Finset (TorusSite (n*L))} (ha : A = K) : ∑ y, SiteCost.coarse r s (labelsOfShapes σ (u,g) y) = r * U.card + ∑ z : A, s (u ((shapeLabelEquiv (R:=R) U σ).symm ⟨z.val,ha ▸ z.property⟩)) := by
  rw [SiteCost.score_glued (R:=R) r hU ω]; have he := ha.trans (shape_support hU ω σ g u).symm
  refine congrArg (r * U.card + ·) ((Finset.sum_subset (show A ⊆ sitesInBlocks L U by rw [he]; exact Finset.inter_subset_right)
    (fun z hz h => SiteCost.recorded_of_none (q u) z (fun h' => h (he.symm ▸ Finset.mem_inter.mpr ⟨h',hz⟩)))).symm.trans ?_)
  rw [← Finset.sum_attach A]; exact Finset.sum_congr rfl fun z _ => by rw [SiteCost.recorded,shape_label hU ω σ g u (ha ▸ z.property)]; rfl
