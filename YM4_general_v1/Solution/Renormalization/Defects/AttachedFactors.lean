import Solution.PolymerEstimates.ComponentRule
/-! Separating the factors of a recorded state from its residual integral. No division by a cluster weight is involved. In particular a zero factor annihilates the entire fibre, including configurations of zero Haar mass. -/  noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.RG.LocalRecords  section  section  section  open Construction TorusFields Blocking MeasureTheory  open TorusLumps (storedBlocks chainComponents IsBlockTorusSide mem_chainComponents_of_closed)  open StepCosts (BaseChoice)  open StepSetup (mirrorMarks imageWeight)  open ColdStepAtMirrorFrames (IsCutoff)
open scoped Classical ENNReal  variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] (hR : Fits R) (hp : R.params.Admissible) (hc : IsCutoff R.ballRadius R.barrierFn) (V : S.Links n) (Y : Finset (TorusSite (n*R.params.side))) (B : Finset (TorusBond (n*R.params.side))) (b : BaseChoice R.params.side n) (W : S.Links (n*R.params.side)) (ω : Y → R.labels.Ω)
local notation "C" => hotCoreSites R V
local notation "Z" => storedBlocks R.params.side R.range B Y C
/-- The free factors of a configuration, with the original conditional kernel on the coarse bonds and the full interaction on the fine lattice. -/ def freeWeight : ℝ≥0∞ := if b ∈ bases R.params (hot S R.params W) then
    ENNReal.ofReal (R.functional (n*R.params.side) 1 * Real.exp (-R.coupling * cutAction S R.params R.depth W + ∑ z, R.siteDensity _ z W Y ω) * (∏ K ∈ chainComponents R.range Y \ chainComponents R.range (savedSites (R:=R) C Y B), R.clusterFactor _ W Y ω K) * (∏ c ∈ markedBonds R C \ savedBonds (R:=R) C Y B, bondPrice hp hc V W B c) * (∏ y ∈ Finset.univ \ Z, basePrice (R:=R) W b y) * ∏ c : TorusBond n, S.D.linkDensity (R.params.coupling*R.coupling) (mean S R.params (hot S R.params W) b c W) (V c.1 c.2))
  else 0
variable (hL : R.params.side ≤ R.range) (hn : IsBlockTorusSide R.params n)
include hR hL hn in
theorem split_weight (hB : B ⊆ markedBonds R C) (hW : IsHullState S R.params R.range W Y) : configurationWeight C (mirrorMarks hp hc n V) V Y B b W ω = ENNReal.ofReal (retained hp hc V (coarseStateOf R C W Y ω B b)) * freeWeight hp hc V Y B b W ω := by
  have hf := IsBlockTorusSide.of_coarse_floor hn.coarse_floor; have hl := hR.hasExpansions.2.nonneg _ hf W Y ω hW
  have hm : 0 ≤ ∏ c ∈ markedBonds R C, bondPrice hp hc V W B c := Finset.prod_nonneg fun c _ => by
    dsimp only [bondPrice]; split
    · exact sub_nonneg.mpr (mirrorMarks hp hc n V W c).property.2
    exact (mirrorMarks hp hc n V W c).property.1
  have hr := retained_nonneg hR hp hc V hn (coarseStateOf R C W Y ω B b)
  have hk : chainComponents R.range (savedSites (R:=R) C Y B) ⊆ chainComponents R.range Y := fun _ h => mem_chainComponents_of_closed (Finset.filter_subset _ _)
      (fun _ hz _ hu hd => saved_closed hR C Y B hz hu hd) h
  have hb' : savedBonds (R:=R) C Y B ⊆ markedBonds R C := Finset.inter_subset_left; rw [configurationWeight,fineWeight,ite_eq_left hW,markProduct,baseTerm,baseTermAt,freeWeight]; by_cases hb : b ∈ bases R.params (hot S R.params W)
  · rw [ite_eq_left hb,ite_eq_left hb]; change ENNReal.ofReal _ * (ENNReal.ofReal (∏ c ∈ markedBonds R C, bondPrice hp hc V W B c) * _) = _; rw [← ENNReal.ofReal_mul hm,← ENNReal.ofReal_mul hl,← ENNReal.ofReal_mul hr]; apply congrArg ENNReal.ofReal; have hform := hR.hasExpansions.2.form _ hf W Y ω hW; unfold HullExpansion.FactorizationAt at hform; rw [retained_product hR hp hc V W Y ω B b hL hn hB hW hb,hform,base_product (R:=R) W b hb]; unfold cutAction; unfold StepSetup.range at hk ⊢; rw [← Finset.prod_sdiff hk, ← Finset.prod_sdiff hb', ← Finset.prod_sdiff (Finset.subset_univ Z)]
    ac_rfl
  · simp only [ite_eq_right hb, ENNReal.ofReal_zero,mul_zero]
/-- Locations of defects which are not already attached to the record. -/ def loose (R : StepSetup S) (D : Finset (TorusSite n)) (B : Finset (TorusBond (n*R.params.side))) (Y : Finset (TorusSite (n*R.params.side))) := (B.image Prod.fst ∪ Y).image (TorusLumps.parentBlock R.params.side) \
    storedBlocks R.params.side R.range B Y D
/-- Suppress the free defects meeting the prescribed set of blocks. -/ def heldMass (U : Finset (TorusSite n)) (q : CoarseState R n) : ℝ≥0∞ := ∑ B ∈ (markedBonds R C).powerset, ∑ Y : Finset (TorusSite (n*R.params.side)), if Disjoint (loose R C B Y) U then
      ∑ b : BaseChoice R.params.side n, configurationMass C (mirrorMarks hp hc n V) V B Y b q
    else 0
def freeMass (U : Finset (TorusSite n)) (q : CoarseState R n) : ℝ≥0∞ := ∑ B ∈ (markedBonds R C).powerset, ∑ Y : Finset (TorusSite (n*R.params.side)), if Disjoint (loose R C B Y) U then
      ∑ b : BaseChoice R.params.side n, ShapeMass.stateMass C B Y b (freeWeight hp hc V Y B b) q
    else 0
theorem held_empty (q : CoarseState R n) : heldMass hp hc V ∅ q = coarseStateMass C (mirrorMarks hp hc n V) V q := by simp only [heldMass,Finset.disjoint_empty_right,ite_true,coarseStateMass]
theorem held_anti (q : CoarseState R n) : Antitone (fun U => heldMass hp hc V U q) := by
  intro U U' h; unfold heldMass; refine Finset.sum_le_sum fun B _ => Finset.sum_le_sum fun Y _ => ?_
  split
  · rename_i he; rw [ite_eq_left (he.mono_right h)]
  exact bot_le
include hR hL hn
theorem split_mass (U : Finset (TorusSite n)) (q : CoarseState R n) : heldMass hp hc V U q = ENNReal.ofReal (retained hp hc V q) * freeMass hp hc V U q := by
  rw [heldMass, freeMass, Finset.mul_sum]; refine Finset.sum_congr rfl fun B hB => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Y _ => ?_
  split
  case isFalse => exact (mul_zero _).symm
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; unfold configurationMass ShapeMass.stateMass; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_congr fun W => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_congr fun ω => ?_
  split
  · rename_i h; rw [split_weight hR hp hc V Y B b _ _ hL hn (Finset.mem_powerset.mp hB) h.1,h.2]
  exact (mul_zero _).symm
theorem split_image (q : CoarseState R n) : imageWeight hp hc n V q.1 q.2 = (freeMass hp hc V ∅ q).toReal * retained hp hc V q := by simp only [imageWeight,coarseDensity,dite_eq_right (NeZero.ne n)]; change (coarseStateMass C (mirrorMarks hp hc n V) V q).toReal = _; rw [← held_empty,split_mass hR hp hc V hL hn ∅ q,ENNReal.toReal_mul, ENNReal.toReal_ofReal (retained_nonneg hR hp hc V hn q),mul_comm]
end  /-! When every block has been cleared, both sums over the locations of defects reduce to the entries of the given record. -/  open Construction TorusFields Blocking  open TorusLumps (parentBlock storedBlocks coarseHull)  open StepCosts (BaseChoice)  open scoped Classical ENNReal
variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] (C : Finset (TorusSite n)) (W : S.Links (n*R.params.side)) (Y : Finset (TorusSite (n*R.params.side))) (ω : Y → R.labels.Ω) (B : Finset (TorusBond (n*R.params.side))) (b : BaseChoice R.params.side n) (hp : R.params.Admissible) (hc : ColdStepAtMirrorFrames.IsCutoff R.ballRadius R.barrierFn) (V : S.Links n) (q : CoarseState R n)
local notation "Z" => storedBlocks R.params.side R.range B Y C
local notation "A" => coarseHull R.params.side R.range R.nextRange B Y C
local notation "p" => coarseStateOf R C W Y ω B b
theorem cleared_iff : Disjoint (loose R C B Y) Finset.univ ↔ (∀ c ∈ B, parentBlock R.params.side c.1 ∈ Z) ∧ ∀ z ∈ Y, parentBlock R.params.side z ∈ Z := by
  rw [Finset.disjoint_iff_ne,loose]; constructor
  · intro h; have hf (x) (hx : x ∈ B.image Prod.fst ∪ Y) : parentBlock R.params.side x ∈ Z := (by by_contra hn; exact h _ (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hx,hn⟩) _ (Finset.mem_univ _) rfl); exact ⟨fun c hc => hf _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)), fun z hz => hf z (Finset.mem_union_right _ hz)⟩
  rintro ⟨hb,hy⟩ y h; obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp h; obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi; rcases Finset.mem_union.mp hz with h|h
  · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp h; exact absurd (hb c hc) hn
  exact absurd (hy z h) hn
theorem cleared_record : Disjoint (loose R C B Y) Finset.univ ↔ B = (p).storedBadBonds ∧ Y = (p).labelSet := by
  have zone {y : TorusSite n} : y ∈ (p).markedZone ↔ y ∈ Z := (piece_zone C W Y ω B b A).trans (and_iff_left_of_imp (fun h => storedBlocks_subset_coarseHull C Y B h)); rw [cleared_iff]; constructor
  · rintro ⟨hb,hy⟩; constructor
    · ext c; exact (and_iff_left_of_imp (fun h => zone.mpr (hb c h))).symm.trans (piece_bad C W Y ω B b A).symm
    ext z; exact (and_iff_left_of_imp (fun h => zone.mpr (hy z h))).symm.trans (piece_label C W Y ω B b A).symm
  rintro ⟨hb,hy⟩; exact ⟨fun c hc => zone.mp ((piece_bad C W Y ω B b A).mp (hb ▸ hc : c ∈ (p).storedBadBonds)).2, fun z hz => zone.mp ((piece_label C W Y ω B b A).mp (hy ▸ hz : z ∈ (p).labelSet)).2⟩
local notation "D" => hotCoreSites R V
theorem free_at_full : freeMass hp hc V Finset.univ q = if q.storedBadBonds ⊆ markedBonds R D then
      ∑ b : BaseChoice R.params.side n, ShapeMass.stateMass D q.storedBadBonds q.labelSet b (freeWeight hp hc V q.labelSet q.storedBadBonds b) q
    else 0 := by
  let term := fun B Y b => ShapeMass.stateMass D B Y b (freeWeight hp hc V Y B b) q; have key (B Y) : (if Disjoint (loose R D B Y) Finset.univ then ∑ b, term B Y b else 0) = if B = q.storedBadBonds ∧ Y = q.labelSet then ∑ b, term B Y b else 0 := by
    open Classical in refine if h : Disjoint (loose R D B Y) Finset.univ ↔ B = q.storedBadBonds ∧ Y = q.labelSet then (by simp only [h]) else ?_
    suffices hz : ∑ b, term B Y b = 0 by simp only [hz,ite_self]
    refine Finset.sum_eq_zero fun b _ => ShapeMass.stateMass_eq_zero_of_not_reached _ _ _ _ _ _
      fun W ν hw => h ?_
    have ht := cleared_record D (q.fieldWithStoredLinks W) Y (q.fillLabels Y ν) B b; rwa [hw.2] at ht
  change (∑ B ∈ (markedBonds R D).powerset, ∑ Y, if Disjoint (loose R D B Y) Finset.univ then ∑ b, term B Y b else 0) = _; simp only [key]; simp [ite_and,Finset.sum_ite_irrel,Finset.mem_powerset,term]
end  /-! At full deletion the fine bases and labels are fixed. The remaining integral is just over the unrecorded links, with the prescribed links inserted before evaluating its integrand. -/  open Construction TorusFields Blocking BlockPlaces LumpContours BlockTrees TorusBlocks TopLevelSites BlockAverages MeasureTheory  section  open TorusLumps (parentBlock storedBlocks stepBlockFrame toTorusSite subset_thickening_self)  open StepCosts (BaseChoice torusSiteInFrame)  open StepSettings (blockSite)
open ClusterExpansionOfAStep (parentBlock_mem_storedBlocks_of_near mem_attachedSites_of_parentBlock_mem)  open scoped Classical ENNReal  variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] (hR : Fits R) (hL : R.params.side ≤ R.range) (C : Finset (TorusSite n)) (W : S.Links (n*R.params.side)) (Y : Finset (TorusSite (n*R.params.side))) (ω : Y → R.labels.Ω) (B : Finset (TorusBond (n*R.params.side))) (b : BaseChoice R.params.side n) (hp : R.params.Admissible) (hc : ColdStepAtMirrorFrames.IsCutoff R.ballRadius R.barrierFn) (V : S.Links n) (q : CoarseState R n)
local notation "Z" => storedBlocks R.params.side R.range B Y C
local notation "p" => coarseStateOf R C W Y ω B b
local notation "𝓕" => stepBlockFrame R.params.side n
def recordBase : BaseChoice R.params.side n := fun y => match q.markAt (toTorusSite n y) with
  | some s => torusSiteInFrame 𝓕 0 (blockSite (toTorusSite n y) s.basePoint)
  | none => cellCentre (𝓕).depth y
include hR hL in
private theorem near_record (h : Disjoint (loose R C B Y) Finset.univ) {y : TorusSite n} {z : TorusSite (n*R.params.side)} (hzY : z ∈ Y) (hd : TorusFields.supDist y (parentBlock R.params.side z) ≤ 2) : y ∈ Z := by have ha := mem_attachedSites_of_parentBlock_mem R.range B Y C hR.range_ge_side (Finset.mem_union_left _ (Finset.mem_union_right _ hzY)) (((cleared_iff C Y B).mp h).2 z hzY); let v := blockSite (L:=R.params.side) y (fun _ => ⟨0, NeZero.pos _⟩); obtain ⟨hv, he⟩ := (show parentBlock R.params.side v = y from parentBlock_blockSite _ _), supDist_le_mul_supDist_parentBlock_add_one hR.admissible.L_odd v z; rw [hv] at he; rw [← hv]; exact parentBlock_mem_storedBlocks_of_near _ _ _ _ ha ((he.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hd))).trans (by omega))
include hR hL in
theorem remote_cold (hW : IsHullState S R.params R.range W Y) (h : Disjoint (loose R C B Y) Finset.univ) {y : TorusSite n} (hy : y ∉ Z) : nearbyLumps (F:=𝓕) (hot S R.params W) (torusSiteInFrame 𝓕 1 y) = ∅ := Finset.eq_empty_of_forall_notMem fun l hl => hy (by
  obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hl
  have hi := Finset.mem_image_of_mem (fun a => Finset.image (toTorusSite (n*R.params.side)) a) hm
  rw [hot_image] at hi
  obtain ⟨z,hz,hd,_⟩ := corner hR.admissible hi ht
  have hs : z ∈ torusHotSites S R.params W := mem_torusHotSites_iff.mpr ⟨_,hi,hz⟩
  erw [TorusFields.supDist_comm,toTorusSite_torusSiteInFrame stepBlockFrame_period_one] at hd
  exact near_record hR hL C Y B h (hW.1 (subset_thickening_self _ _ hs)) hd)
include hR hL in
theorem base_unique (hW : IsHullState S R.params R.range W Y) (hb : b ∈ bases R.params (hot S R.params W)) (h : Disjoint (loose R C B Y) Finset.univ) : recordBase (p) = b := by
  funext c; obtain ⟨y,rfl⟩ := torusSiteInFrame_surjective 𝓕 1 stepBlockFrame_period_one c; unfold recordBase; erw [toTorusSite_torusSiteInFrame stepBlockFrame_period_one,markAt_coarseStateOf]; have hbase := (Finset.mem_filter.mp hb).2
  open Classical in refine if hy : y ∈ Z then (by rw [ite_eq_left hy]; exact torusSiteInFrame_blockSite_baseOffset (R:=R) W b hR.admissible.L_odd hbase y) else ?_
  rw [ite_eq_right hy]; exact ((hbase _).1 (Or.inl (remote_cold hR hL C W Y B hW h hy))).symm
local notation "D" => hotCoreSites R V
include hR hL in
theorem reduce_bases : freeMass hp hc V Finset.univ q = if q.storedBadBonds ⊆ markedBonds R D then
        ShapeMass.stateMass D q.storedBadBonds q.labelSet (recordBase q) (freeWeight hp hc V q.labelSet q.storedBadBonds (recordBase q)) q
      else 0 := by
  rw [free_at_full]
  split
  case isFalse => rfl
  refine Finset.sum_eq_single_of_mem (recordBase q) (Finset.mem_univ _) fun b _ hn => ?_; unfold ShapeMass.stateMass; refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun W => lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun ν => ?_)); dsimp only
  split
  case isFalse => rfl
  rename_i hw; unfold freeWeight
  split
  case isFalse => rfl
  rename_i hb; have he := cleared_record D (q.fieldWithStoredLinks W) q.labelSet (q.fillLabels q.labelSet ν) q.storedBadBonds b; rw [hw.2] at he; have ht := base_unique hR hL D _ _ (q.fillLabels q.labelSet ν) _ b hw.1 hb (he.mpr ⟨rfl,rfl⟩); rw [hw.2] at ht; exact absurd ht.symm hn
end  /-! The integral of a completely cleared record. Its integrand has no free polymer labels, base probabilities, or incoming cluster factors. -/  open TorusLumps (storedBlocks)  open StepSettings (blockBaseWeight)  open ClusterExpansionOfAStep (parentBlock_mem_storedBlocks_of_near mem_attachedSites_of_parentBlock_mem)  open StepSetup (mirrorMarks)  open ColdStepAtMirrorFrames (IsCutoff)  open scoped Classical ENNReal
variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] (hR : Fits R) (hL : R.params.side ≤ R.range) (hp : R.params.Admissible) (hc : IsCutoff R.ballRadius R.barrierFn) (V : S.Links n) (q : CoarseState R n) (W : S.Links (n*R.params.side)) (Y : Finset (TorusSite (n*R.params.side))) (ω : Y → R.labels.Ω) (B : Finset (TorusBond (n*R.params.side))) (b : StepCosts.BaseChoice R.params.side n)
local notation "C" => hotCoreSites R V
local notation "Z" => storedBlocks R.params.side R.range B Y C
def groundWeight : ℝ≥0∞ := ENNReal.ofReal (R.functional (n*R.params.side) 1 * Real.exp (-R.coupling * cutAction S R.params R.depth W + ∑ z, R.siteDensity _ z W Y ω) * (∏ c ∈ markedBonds R C \ savedBonds (R:=R) C Y B, (mirrorMarks hp hc n V W c).val) * ∏ c : TorusBond n, S.D.linkDensity (R.params.coupling*R.coupling) (mean S R.params (hot S R.params W) b c W) (V c.1 c.2))
include hR hL in
theorem cleared_weight (hW : IsHullState S R.params R.range W Y) (h : Disjoint (loose R C B Y) Finset.univ) (hb : b ∈ bases R.params (hot S R.params W)) : freeWeight hp hc V Y B b W ω = groundWeight hp hc V W Y ω B b := by
  obtain ⟨hB,hY⟩ := (cleared_iff C Y B).mp h; have hsites : savedSites (R:=R) C Y B = Y := Finset.filter_true_of_mem hY
  have hbase : ∏ y ∈ Finset.univ \ Z, basePrice (R:=R) W b y = 1 := Finset.prod_eq_one fun y hy => by have hk := remote_cold hR hL C W Y B hW h (Finset.mem_sdiff.mp hy).2; simp [basePrice,blockBaseWeight,TorusLumps.baseSitesAt,hk,((((Finset.mem_filter.mp hb).2 _).1 (Or.inl hk)))]; exact Finset.mem_singleton_self _
  have hm : (∏ c ∈ markedBonds R C \ savedBonds (R:=R) C Y B, bondPrice hp hc V W B c) =
      ∏ c ∈ markedBonds R C \ savedBonds (R:=R) C Y B, (mirrorMarks hp hc n V W c).val := Finset.prod_congr rfl fun c hc' => by
    simp [bondPrice,(show c ∉ B by intro ht; have ha := mem_attachedSites_of_parentBlock_mem R.range B Y C hR.range_ge_side (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))) (hB c ht); have hr := hR.range_ge; exact (Finset.mem_sdiff.mp hc').2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hc').1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB c ht,parentBlock_mem_storedBlocks_of_near _ _ _ _ ha ((TorusFields.supDist_comm _ _).le.trans ((supDist_add_unitStep_le _ _).trans (by omega)))⟩⟩))]
  simp only [freeWeight,ite_eq_left hb,groundWeight,hsites,Finset.sdiff_self,Finset.prod_empty, hbase,hm,mul_one]
local notation "T" => q.labelSet
local notation "M" => q.storedBadBonds
local notation "b₀" => recordBase q
def groundIntegral : ℝ≥0∞ := if M ⊆ markedBonds R C then
    ∫⁻ W, let U := q.fieldWithStoredLinks W
          if IsHullState S R.params R.range U T ∧ coarseStateOf R C U T q.labeling M b₀ = q ∧ b₀ ∈ bases R.params (hot S R.params U)
          then groundWeight hp hc V U T q.labeling M b₀ else 0
          ∂(linkHaar S (n*R.params.side))
  else 0
include hR hL in
theorem ground_eq : freeMass hp hc V Finset.univ q = groundIntegral hp hc V q := by
  rw [reduce_bases hR hL,groundIntegral]
  split
  case isFalse => rfl
  have : IsEmpty ↥(q.unlabelled T) := by rw [unlabelled_eq_sdiff,Finset.sdiff_self]; infer_instance
  let ν : q.unlabelled T → R.labels.Ω := isEmptyElim; have hf : q.fillLabels T ν = q.labeling := funext fun z => fillLabels_of_mem q T ν z z.2 z.2; unfold ShapeMass.stateMass; refine lintegral_congr fun W => ?_; rw [Measure.pi_of_empty _ ν,lintegral_dirac,hf]; dsimp only; by_cases hw : IsHullState S R.params R.range (q.fieldWithStoredLinks W) T ∧ coarseStateOf R C (q.fieldWithStoredLinks W) T q.labeling M b₀ = q
  · rw [ite_eq_left hw]; have hh := cleared_record C (q.fieldWithStoredLinks W) T q.labeling M b₀; rw [hw.2] at hh
    open Classical in exact if hb : b₀ ∈ bases R.params (hot S R.params (q.fieldWithStoredLinks W)) then (by rw [ite_eq_left ⟨hw.1,hw.2,hb⟩]; exact cleared_weight hR hL hp hc V _ T q.labeling M b₀ hw.1 (hh.mpr ⟨rfl,rfl⟩) hb) else (by simp only [freeWeight,hb,and_false,ite_false])
  rw [ite_eq_right hw,ite_eq_right (fun h => hw ⟨h.1,h.2.1⟩)]
end  /-! The local admission tests of a live record determine the global attachment set, the stored zone and the hull. This direction does not assume that any fine configuration with the given record has positive mass. -/  open Construction TorusFields Blocking BlockPlaces  section  section  open TorusLumps (parentBlock storedBlocks attachedSites coarseHull chainComponents subset_of_mem_chainComponents exists_mem_chainComponents mem_of_chainConnected_of_mem_chainComponents chainConnected_of_mem_chainComponents chainConnected_mono)
open ClusterExpansionOfAStep (mem_sitesInBlocks clusterSites clusterSites_cut mem_attachedSites_iff attachedSites_subset mem_storedBlocks_iff)  open StepSetup (coarseFactor weightAt classWeight)  open scoped Classical  variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {hp : R.params.Admissible} {hc : ColdStepAtMirrorFrames.IsCutoff R.ballRadius R.barrierFn} {V : S.Links n} {q : CoarseState R n} {X : Finset (TorusSite n)}
def restrictTo (q : CoarseState R n) {X : Finset (TorusSite n)} (hs : X ⊆ q.1) : CoarseState R n := ⟨X,fun z => q.2 ⟨z,hs z.2⟩⟩
variable (hs : X ⊆ q.1)
local notation "u" => restrictTo q hs
omit [NeZero n] in
theorem restrict_mark (y : TorusSite n) : (u).markAt y = if y ∈ X then q.markAt y else none := by exact if h : y ∈ X then (by simp [restrictTo,CoarseState.markAt,h,hs h]) else (by simp [restrictTo,CoarseState.markAt,h])
theorem restrict_zone {y : TorusSite n} : y ∈ (u).markedZone ↔ y ∈ q.markedZone ∧ y ∈ X := by rw [mem_controlRegion,restrict_mark,mem_controlRegion]; by_cases hm : y ∈ X <;> simp [hm]
theorem restrict_bad (b : TorusBond (n*R.params.side)) : b ∈ (u).storedBadBonds ↔ b ∈ q.storedBadBonds ∧ parentBlock R.params.side b.1 ∈ X := by rw [mem_storedBadBonds,mem_storedBadBonds,flags_eq,flags_eq,restrict_mark]; by_cases hm : parentBlock R.params.side b.1 ∈ X <;> simp [hm]
theorem restrict_label (z : TorusSite (n*R.params.side)) : z ∈ (u).labelSet ↔ z ∈ q.labelSet ∧ parentBlock R.params.side z ∈ X := by rw [mem_labelSet,mem_labelSet,CoarseState.labelAt,CoarseState.labelAt,restrict_mark]; by_cases hm : parentBlock R.params.side z ∈ X <;> simp [hm]
variable (hR : Fits R) (hn : R.params.side ∣ n) (hV : IsHullState S R.params R.nextRange V q.1) (hl : ∀ K ∈ chainComponents R.nextRange q.1, coarseFactor hp hc n V q.1 q.2 K ≠ 0) (hX : X ∈ chainComponents R.nextRange q.1)
local notation "C" => hotCoreSites R V
local notation "CX" => hotNeighbourhoodOn R X V
local notation "A" => clusterSites q.storedBadBonds q.labelSet C
include hl hX in
theorem admissible_part : allowed V (u) := by have hh := hl X hX; rw [coarseFactor,dite_eq_left (And.intro (NeZero.ne n) hs)] at hh; change classWeight hp hc V (u) ≠ 0 at hh; unfold classWeight weightAt at hh; exact of_not_not fun h => hh (ite_eq_right h)
include hn hV hl hR in
theorem live_bad_subset : q.storedBadBonds ⊆ markedBonds R C := @fun b hb => by obtain ⟨X,hX,hx⟩ := exists_mem_chainComponents (r:=R.nextRange) (Finset.mem_filter.mp (parentBlock_mem_markedZone_of_bad hb)).1; have hs := subset_of_mem_chainComponents hX; have ht := (admissible_part hs hl hX).badBonds_subset ((restrict_bad hs b).mpr ⟨hb,hx⟩); change b ∈ markedBonds R (hotNeighbourhoodOn R X V) at ht; rw [core_inter X hR hn V hV.1 hX] at ht; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, fun h => (Finset.mem_filter.mp ht).2 (Finset.mem_inter.mpr ⟨h,hx⟩)⟩
include hn hV hR hX in
theorem cluster_part (z : TorusSite (n*R.params.side)) : z ∈ clusterSites (u).storedBadBonds (u).labelSet CX ↔ z ∈ A ∧ parentBlock R.params.side z ∈ X := by apply clusterSites_cut (fun y => y ∈ X) (restrict_bad hs) (restrict_label hs); intro y; rw [core_inter X hR hn V hV.1 hX,Finset.mem_inter]
include hn hV hl hR in
theorem live_attached : attachedSites R.params.side R.range q.storedBadBonds q.labelSet C = A := by
  refine Finset.Subset.antisymm (attachedSites_subset ..) ?_; intro z hz
  obtain ⟨X,hX,hzX⟩ := exists_mem_chainComponents (r:=R.nextRange) (show parentBlock R.params.side z ∈ q.1 by
    rcases Finset.mem_union.mp hz with h|h
    · rcases Finset.mem_union.mp h with h|h
      · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h; exact (Finset.mem_filter.mp (parentBlock_mem_markedZone_of_bad hb)).1
      exact (Finset.mem_filter.mp (parentBlock_mem_markedZone_of_label h)).1
    exact hV.1 (mem_sitesInBlocks.mp h))
  have hs := subset_of_mem_chainComponents hX; obtain ⟨ha, hp⟩ := (admissible_part hs hl hX).attached_eq, cluster_part hs hR hn hV hX; have hi := (hp z).mpr ⟨hz,hzX⟩; obtain ⟨B,hB,hzB,w,hw⟩ := (mem_attachedSites_iff ..).mp (show z ∈ attachedSites R.params.side R.range (restrictTo q hs).storedBadBonds (restrictTo q hs).labelSet (hotNeighbourhoodOn R X V) by erw [ha]; exact hi); obtain ⟨hwB,hwC⟩ := Finset.mem_inter.mp hw; have hm (a) (h : a ∈ clusterSites (restrictTo q hs).storedBadBonds (restrictTo q hs).labelSet (hotNeighbourhoodOn R X V)) := ((hp a).mp h).1; have hc' := mem_sitesInBlocks.mp hwC; rw [core_inter X hR hn V hV.1 hX] at hc'; obtain ⟨D,hD,hzD⟩ := exists_mem_chainComponents (r:=10*R.range) hz; exact (mem_attachedSites_iff ..).mpr ⟨D,hD,hzD,w,Finset.mem_inter.mpr ⟨mem_of_chainConnected_of_mem_chainComponents hD hzD (hm _ (subset_of_mem_chainComponents hB hwB)) (chainConnected_mono (fun {a} => hm a) (chainConnected_of_mem_chainComponents hB hzB hwB)), mem_sitesInBlocks.mpr (Finset.mem_inter.mp hc').1⟩⟩
include hn hV hl hR in
theorem live_zone : storedBlocks R.params.side R.range q.storedBadBonds q.labelSet C = q.markedZone := by
  ext y; rw [mem_storedBlocks_iff,live_attached hR hn hV hl]; constructor
  · rintro ⟨v,rfl,z,hz,hd⟩
    obtain ⟨X,hX,hzX⟩ := exists_mem_chainComponents (r:=R.nextRange) (show parentBlock R.params.side z ∈ q.1 by
      rcases Finset.mem_union.mp hz with h|h
      · rcases Finset.mem_union.mp h with h|h
        · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h; exact (Finset.mem_filter.mp (parentBlock_mem_markedZone_of_bad hb)).1
        exact (Finset.mem_filter.mp (parentBlock_mem_markedZone_of_label h)).1
      exact hV.1 (mem_sitesInBlocks.mp h))
    have hs := subset_of_mem_chainComponents hX; have ha := admissible_part hs hl hX; refine ((restrict_zone hs).mp ?_).1; erw [CoarseState.markedZone,← ha.storedBlocks_eq,mem_storedBlocks_iff,ha.attached_eq]; exact ⟨v,rfl,z,(cluster_part hs hR hn hV hX z).mpr ⟨hz,hzX⟩,hd⟩
  intro hy; obtain ⟨X,hX,hyX⟩ := exists_mem_chainComponents (r:=R.nextRange) (Finset.mem_filter.mp hy).1; have hs := subset_of_mem_chainComponents hX; obtain ⟨ha, hm⟩ := admissible_part hs hl hX, (restrict_zone hs).mpr ⟨hy,hyX⟩; erw [CoarseState.markedZone,← ha.storedBlocks_eq,mem_storedBlocks_iff,ha.attached_eq] at hm; obtain ⟨v,hv,z,hz,hd⟩ := hm; exact ⟨v,hv,z,((cluster_part hs hR hn hV hX z).mp hz).1,hd⟩
include hn hV hl hR in
theorem live_hull : coarseHull R.params.side R.range R.nextRange q.storedBadBonds q.labelSet C = q.1 := by
  rw [coarseHull,live_zone hR hn hV hl]; ext y; rw [mem_thickening]; constructor
  · rintro ⟨z,hz,hd⟩; obtain ⟨X,hX,hzX⟩ := exists_mem_chainComponents (r:=R.nextRange) (Finset.mem_filter.mp hz).1; have hs := subset_of_mem_chainComponents hX; apply hs; change y ∈ (restrictTo q hs).1; rw [(admissible_part hs hl hX).eq_thickening,mem_thickening]; exact ⟨z,(restrict_zone hs).mpr ⟨hz,hzX⟩,hd⟩
  intro hy; obtain ⟨X,hX,hyX⟩ := exists_mem_chainComponents (r:=R.nextRange) hy; have hs := subset_of_mem_chainComponents hX; have ha := admissible_part hs hl hX; change y ∈ (restrictTo q hs).1 at hyX; rw [ha.eq_thickening,mem_thickening] at hyX; obtain ⟨z,hz,hd⟩ := hyX; exact ⟨z,((restrict_zone hs).mp hz).1,hd⟩
open StepSettings (bondsOverBlocks)
include hl in
theorem live_field (hL : 2 ≤ R.params.side) (hr : 1 ≤ R.nextRange) : q.storedFieldBonds = bondsOverBlocks R.params.side q.markedZone := by
  ext b; refine if hm : parentBlock R.params.side b.1 ∈ q.markedZone then ?_ else iff_of_false (fun h => hm (marked_of_field h)) (fun h => hm (Finset.mem_filter.mp h).2.1)
  · obtain ⟨X,hX,hx⟩ := exists_mem_chainComponents (r:=R.nextRange) (Finset.mem_filter.mp hm).1; have hs := subset_of_mem_chainComponents hX; have he : b ∈ q.storedFieldBonds ↔ b ∈ R.storedFieldBonds (restrictTo q hs).flags := show _ ↔ b ∈ (restrictTo q hs).storedFieldBonds by rw [mem_storedFieldBonds,mem_storedFieldBonds,flags_eq,flags_eq,restrict_mark,ite_eq_left hx]
    rw [he,(admissible_part hs hl hX).fieldBonds_eq]; change b ∈ bondsOverBlocks _ (restrictTo q hs).markedZone ↔ _; simp only [bondsOverBlocks,Finset.mem_filter,Finset.mem_univ,true_and,restrict_zone,hm,hx]
    exact and_iff_left_of_imp fun h => TorusLumps.mem_of_mem_chainComponents_of_supDist_le hX hx
      (Finset.mem_filter.mp h).1 ((supDist_parentBlock_le_one hL b.1 _ (supDist_add_unitStep_le _ _)).trans hr)
include hn hV hl hR in
theorem live_core (y : TorusSite n) {s : BlockLabels S R.labels.Ω R.params.side} (hy : q.markAt y = some s) : s.isCore = decide (y ∈ C) := by obtain ⟨X,hX,hx⟩ := exists_mem_chainComponents (r:=R.nextRange) (Finset.mem_filter.mp (mem_controlRegion.mpr (by rw [hy]; rfl) : y ∈ q.markedZone)).1; have hs := subset_of_mem_chainComponents hX; have he := (admissible_part hs hl hX).isCore_eq y _ (show (restrictTo q hs).flags y = some s.shape by rw [flags_eq,restrict_mark,ite_eq_left hx,hy]; rfl); change s.isCore = decide (y ∈ hotNeighbourhoodOn R X V) at he; simpa only [core_inter X hR hn V hV.1 hX,Finset.mem_inter,hx,and_true] using he
open TopLevelSites BlockAverages BlockTrees
include hR hn hV hl in
/-- Replacing the links away from the stored bonds leaves the coarse record unchanged. -/ theorem live_replay (hL : 2 ≤ R.params.side) (hr : 1 ≤ R.nextRange) (W : S.Links (n*R.params.side)) : coarseStateOf R C (q.fieldWithStoredLinks W) q.labelSet q.labeling q.storedBadBonds (recordBase q) = q := by
  apply coarseState_ext _ _ (live_hull hR hn hV hl); intro y; rw [markAt_coarseStateOf,live_zone hR hn hV hl]
  cases hy : q.markAt y with
  | none => simp [mem_controlRegion,hy]
  | some s =>
    have hm : y ∈ q.markedZone := mem_controlRegion.mpr (by rw [hy]; rfl); rw [ite_eq_left hm]; apply congrArg some; refine blockConfig_ext (live_core hR hn hV hl y hy).symm (funext fun b => by simp [blockConfigAt,mem_storedBadBonds,flags_eq,parentBlock_blockSite,siteOffset_blockSite, hy,BlockLabels.shape]) ?_ ?_ ?_
    · funext o; simp only [blockConfigAt]
      split; · { rename_i h; exact (labelAt_eq_inr_labeling q ⟨_,h⟩).symm.trans (labelAt_blockSite hy o) }; · { rename_i h; exact (of_not_not (mt mem_labelSet.mpr h)).symm.trans (labelAt_blockSite hy o) }
    · simp only [blockConfigAt,baseOffset,recordBase]; erw [toTorusSite_torusSiteInFrame stepBlockFrame_period_one,hy]; simp only; erw [toTorusSite_torusSiteInFrame stepBlockFrame_period_zero,siteOffset_blockSite]
    · funext b; have he := mem_storedFieldBonds (p:=q) (b:=(StepSettings.blockSite y b.1,b.2)); rw [live_field hl hL hr] at he; simp [bondsOverBlocks,parentBlock_blockSite,siteOffset_blockSite,hm,flags_eq,hy, TorusLumps.storedBonds,BlockLabels.shape] at he; simp only [blockConfigAt,CoarseState.fieldWithStoredLinks,parentBlock_blockSite,hy,siteOffset_blockSite]
      cases hb : s.linkValue b <;> simp [hb] at he ⊢ <;> simp_all
end  /-! The nonzero components of the image control the recorded marks before we know that the proposed fine field has the correct hot set. -/  open BlockTrees  open TorusLumps (parentBlock storedBlocks coarseHull chainComponents sitesInBlocks subset_of_mem_chainComponents nonempty_of_mem_chainComponents exists_mem_chainComponents mem_of_mem_chainComponents_of_supDist_le restrict_chainComponents_of_closed stepBlockFrame toTorusSite baseSitesAt supDist_le_four_of_mem_plaquetteVertices)  open StepCosts (BaseChoice torusSiteInFrame)  open StepSettings (blockBaseWeight blockSite)
open ClusterExpansionOfAStep (mem_sitesInBlocks)  open StepSetup (coarseFactor classWeight weightAt)  open scoped Classical
variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {hp : R.params.Admissible} {hc : ColdStepAtMirrorFrames.IsCutoff R.ballRadius R.barrierFn} {V : S.Links n} (hR : Fits R) (hn : TorusLumps.IsBlockTorusSide R.params n) {W : S.Links (n*R.params.side)} {Y : Finset (TorusSite (n*R.params.side))} {ω : Y → R.labels.Ω} {B : Finset (TorusBond (n*R.params.side))} {b : BaseChoice R.params.side n} (hl : retained hp hc V (coarseStateOf R (hotCoreSites R V) W Y ω B b) ≠ 0)
local notation "C" => hotCoreSites R V
local notation "Z" => storedBlocks R.params.side R.range B Y C
local notation "A" => coarseHull R.params.side R.range R.nextRange B Y C
local notation "Q" => piece (R:=R) C W Y ω B b
local notation "𝓕" => stepBlockFrame R.params.side n
include hl
theorem live_piece {X} (hX : X ∈ chainComponents R.nextRange A) : classWeight hp hc V (Q X) ≠ 0 := by obtain ⟨hm, hs⟩ := Finset.prod_ne_zero_iff.mp hl X hX, (show X ⊆ (coarseStateOf R C W Y ω B b).1 from subset_of_mem_chainComponents hX); rw [coarseFactor,dite_eq_left (And.intro (NeZero.ne n) hs)] at hm; exact hm
theorem live_tests {X} (hX : X ∈ chainComponents R.nextRange A) : allowed V (Q X) := by have hm := live_piece hl hX; unfold classWeight weightAt at hm; exact of_not_not fun h => hm (ite_eq_right h)
include hR hn in
theorem live_saved : (∏ K ∈ chainComponents R.range (savedSites (R:=R) C Y B), R.clusterFactor (n*R.params.side) W Y ω K) * (∏ c ∈ savedBonds (R:=R) C Y B, bondPrice hp hc V W B c) ≠ 0 := by rw [saved_clusters hR C W Y ω B b,saved_marks hR C W Y ω B b,← Finset.prod_mul_distrib]; refine Finset.prod_ne_zero_iff.mpr fun X hX => ?_; have hm := live_piece hl hX; erw [classWeight,weightAt,ite_eq_left (live_tests hl hX)] at hm; have he := left_ne_zero_of_mul hm; intro hz; apply he; exact (congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ hK => piece_old hR V W Y ω B b X hn hK) (piece_marks hR hp hc V W Y ω B b X hn hX)).trans hz
include hR
theorem live_fine_hull (hs : savedSites (R:=R) C Y B = Y) (hhot : ∀ x i j, i < j → R.params.threshold ≤ curvature S W x i j → ∀ u ∈ plaquetteVertices x i j, parentBlock R.params.side u ∈ Z) : IsHullState S R.params R.range W Y := by
  have hp' := hR.admissible; have hdiv : R.params.side ∣ n * R.params.side := dvd_mul_left _ _; have hsub {X} : (Q X).labelSet ⊆ Y := fun _ h => ((piece_label ..).mp h).1; constructor
  · intro z hz; obtain ⟨w,hw,hd⟩ := (mem_thickening _ _ _).mp hz; obtain ⟨l,hl',hw'⟩ := mem_torusHotSites_iff.mp hw; obtain ⟨x,i,j,hij,hc',u,hu,he⟩ := (mem_torusHotLumps_iff _ hp' hdiv W l).mp hl'; have hz' := hhot x i j hij hc'; obtain ⟨X,hX,hx⟩ := exists_mem_chainComponents (r:=R.nextRange) (storedBlocks_subset_coarseHull C Y B (hz' u hu))
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (show l ∈ (heat (Q X)).image (fun a => a.image (toTorusSite (n*R.params.side))) by
      rw [piece_heat C W Y ω B b X hp']; refine (mem_hotLumpsOn_iff _ hp' hdiv _ _ _).mpr ⟨x,i,j,hij,hc',fun v hv => ?_,_,hu,he⟩; refine mem_sitesInBlocks.mpr ((piece_zone ..).mpr ⟨hz' _ hv, mem_of_mem_chainComponents_of_supDist_le hX hx (storedBlocks_subset_coarseHull C Y B (hz' _ hv)) (supDist_parentBlock_le_nextRange hR ?_)⟩); have := hR.range_ge
      exact (supDist_le_four_of_mem_plaquetteVertices (x,i,j) hu hv).trans (by omega))
    apply hsub (X:=X); apply (live_tests hl hX).hotHull_subset; exact (mem_thickening _ _ _).mpr ⟨w,Finset.mem_biUnion.mpr ⟨a,ha,hw'⟩,hd⟩
  intro K hK; obtain ⟨u,hu⟩ := nonempty_of_mem_chainComponents hK; have hz (v) (hv : v ∈ Y) : parentBlock R.params.side v ∈ Z := (Finset.mem_filter.mp (show v ∈ savedSites (R:=R) C Y B by rwa [hs])).2; have huY := subset_of_mem_chainComponents hK hu; obtain ⟨X,hX,hx⟩ := exists_mem_chainComponents (r:=R.nextRange) (storedBlocks_subset_coarseHull C Y B (hz u huY))
  obtain ⟨l,hl',hw⟩ := (live_tests hl hX).component_meets K (show K ∈ chainComponents R.range (Q X).labelSet by
    refine restrict_chainComponents_of_closed (hsub (X:=X)) ?_ hK hu ((saved_piece ..).mpr ⟨hs.symm ▸ huY,hx⟩); intro y hy v hv hd
    exact (saved_piece ..).mpr ⟨hs.symm ▸ hv,mem_of_mem_chainComponents_of_supDist_le hX ((saved_piece ..).mp hy).2 (storedBlocks_subset_coarseHull C Y B (hz v hv)) (supDist_parentBlock_le_nextRange hR (by omega))⟩)
  refine ⟨l.image (toTorusSite (n*R.params.side)),hotLumpsOn_subset_torusHotLumps hp' hdiv (sitesInBlocks R.params.side (Q X).markedZone) W ?_,hw⟩; rw [← piece_heat C W Y ω B b X hp']; exact Finset.mem_image_of_mem _ hl'
theorem live_bases (hL : R.params.side ≤ R.range) (hd : Disjoint (loose R C B Y) Finset.univ) (hW : IsHullState S R.params R.range W Y) : recordBase (coarseStateOf R C W Y ω B b) ∈ bases R.params (hot S R.params W) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,TorusLumps.isBaseChoice_iff_membership.mpr ?_⟩; intro v; obtain ⟨y,rfl⟩ := torusSiteInFrame_surjective 𝓕 1 stepBlockFrame_period_one v; unfold recordBase; erw [TopLevelSites.toTorusSite_torusSiteInFrame stepBlockFrame_period_one,markAt_coarseStateOf]; by_cases hy : y ∈ Z
  · rw [ite_eq_left hy]; obtain ⟨X,hX,hx⟩ := exists_mem_chainComponents (r:=R.nextRange) (storedBlocks_subset_coarseHull C Y B hy); have hz := (piece_zone C W Y ω B b X).mpr ⟨hy,hx⟩; have hm := live_piece hl hX; erw [classWeight,weightAt,ite_eq_left (live_tests hl hX)] at hm; have ha := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hm) y hz; rw [flags_eq,piece_mark C W Y ω B b X ⟨hy,hx⟩] at ha; change blockBaseWeight R.params (heat (Q X)) _ (torusSiteInFrame 𝓕 0 (blockSite y (baseOffset R b y))) ≠ 0 at ha; unfold blockBaseWeight at ha; rw [InBoxTransfer.baseSitesAt_congr (J₀:=R.params.baseDepth) (piece_nearby hR hL C W Y ω B b hW hX hz)] at ha; exact of_not_not fun h => ha (ite_eq_right h)
  rw [ite_eq_right hy]; simp only [baseSitesAt,ite_eq_left (Or.inl (remote_cold hR hL C W Y B hW hd hy))]; exact Finset.mem_singleton_self _
end  /-! The factor estimate used when integrating a selection of coarse components. Every fine cluster retained by the selection is counted once. Suppressing the probabilities of the marks and of the base choices can only increase its contribution. -/  open TorusLumps (attachedSites attachedInBlocks coarseHull chainComponents subset_of_mem_chainComponents nonempty_of_mem_chainComponents IsBlockTorusSide)  open ClusterExpansionOfAStep (clusterSites parentBlock_mem_storedBlocks mem_sitesInBlocks)  open ClusterExpansionOfAStep.CoarseFactors (eq_of_mem_chainComponents_of_mem)
open StepSetup (classWeight weightAt coarseFactor)  open scoped Classical  variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] (hR : Fits R) (hn : IsBlockTorusSide R.params n) {hp : R.params.Admissible} {hc : ColdStepAtMirrorFrames.IsCutoff R.ballRadius R.barrierFn}
include hR hn in
theorem classWeight_le (V : S.Links n) (q : CoarseState R n) : classWeight hp hc V q ≤ ∏ K ∈ chainComponents R.range q.labelSet, R.clusterFactor (n*R.params.side) q.storedField q.labelSet q.labeling K := (StepSetup.classWeight_bounds hp hc hR.hasExpansions hn V q).2
variable (V : S.Links n) (W : S.Links (n*R.params.side)) (Y : Finset (TorusSite (n*R.params.side))) (ω : Y → R.labels.Ω) (B : Finset (TorusBond (n*R.params.side))) (b : StepCosts.BaseChoice R.params.side n) (P : Finset (Finset (TorusSite n)))
local notation "C" => hotCoreSites R V
local notation "A" => coarseHull R.params.side R.range R.nextRange B Y C
local notation "I" => chainComponents R.nextRange A
local notation "D" => attachedInBlocks R.params.side R.range B Y C (P.biUnion id)
local notation "Q" => piece (R:=R) C W Y ω B b
include hR in
theorem selected_clusters (ha : attachedSites R.params.side R.range B Y C = clusterSites B Y C) (hP : P ⊆ I) (g : Finset (TorusSite (n*R.params.side)) → ℝ) : (∏ K ∈ (chainComponents R.range Y).filter (· ⊆ D), g K) = ∏ X ∈ P, ∏ K ∈ chainComponents R.range (Q X).labelSet, g K := by
  have hy {u} (hu : u ∈ Y) : u ∈ attachedSites R.params.side R.range B Y C := ha.symm ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hu); have hs : savedSites (R:=R) C Y B = Y := Finset.filter_true_of_mem fun _ h => parentBlock_mem_storedBlocks _ _ _ _ (hy h); have he := saved_clusters hR C W Y ω B b (fun K => if K ⊆ D then g K else 1); rw [hs,← Finset.prod_filter] at he; rw [he]; refine (Finset.prod_subset hP (f:=fun X => ∏ K ∈ chainComponents R.range (Q X).labelSet, if K ⊆ D then g K else 1) ?_).symm.trans ?_
  · { intro X hX hx; refine Finset.prod_eq_one fun K hK => ite_eq_right (fun hd => hx ?_); obtain ⟨u,hu⟩ := nonempty_of_mem_chainComponents hK; obtain ⟨Z,hZ,hz⟩ := Finset.mem_biUnion.mp (mem_sitesInBlocks.mp (Finset.mem_inter.mp (hd hu)).2); exact (eq_of_mem_chainComponents_of_mem (hP hZ) hX hz ((saved_piece ..).mp (subset_of_mem_chainComponents hK hu)).2) ▸ hZ }; · { refine Finset.prod_congr rfl fun X hX => Finset.prod_congr rfl fun K hK => ite_eq_left fun u hu => ?_; obtain ⟨h,hx⟩ := (saved_piece ..).mp (subset_of_mem_chainComponents hK hu); rw [hs] at h; exact Finset.mem_inter.mpr ⟨hy h,mem_sitesInBlocks.mpr (Finset.mem_biUnion.mpr ⟨X,hX,hx⟩)⟩ }
include hR hn in
theorem attached_factors (q : CoarseState R n) (he : coarseStateOf R C W Y ω B b = q) (ha : attachedSites R.params.side R.range B Y C = clusterSites B Y C) (hP : P ⊆ chainComponents R.nextRange q.1) : ∏ X ∈ P, coarseFactor hp hc n V q.1 q.2 X ≤ ∏ K ∈ (chainComponents R.range Y).filter (· ⊆ D), R.clusterFactor _ W Y ω K := by subst q; rw [selected_clusters hR V W Y ω B b P ha hP]; refine Finset.prod_le_prod₀ (fun X _ => StepSetup.coarseFactor_nonneg hp hc hR.hasExpansions hn _ _ _ _) fun X hX => ?_; have hs : X ⊆ (coarseStateOf R C W Y ω B b).1 := subset_of_mem_chainComponents (hP hX); rw [coarseFactor,dite_eq_left (And.intro (NeZero.ne n) hs)]; exact (classWeight_le (hp:=hp) (hc:=hc) hR hn V (Q X)).trans_eq (Finset.prod_congr rfl fun _ hK => piece_old hR V W Y ω B b X hn hK)
