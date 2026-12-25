import Solution.Renormalization.Conditioning.MovingLocalRead
/-! Disintegrate the ordinary empty-cut integral on the free axial links. The fixed multiplier cancels before the change of variables. -/  noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.RG.StepSetup.Pinned  section  section  section  open Construction TorusFields TorusLumps Blocking MeasureTheory LocalRecords  open StepCosts (chartBonds)  open ColdStepAtMirrorFrames GaugeDatum.ExponentialLocalCharts  open scoped Classical ENNReal
variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {V : S.Links n} {d : R.Defects n} {q : R.CoreData d} (hp : R.params.Admissible) (hc : IsCutoff R.ballRadius R.barrierFn) (hL : R.params.side ≤ R.range) (hn : R.params.n₀ ≤ n) (hR : R.HasExpansions)
local notation "L" => R.params.side
local notation "κ" => mirrorMarks hp hc
def free (d : R.Defects n) := markedBonds R (∅ : Finset (TorusSite n)) \ R.pinSet d
local notation "Z" => free d
theorem free_subset : Z ⊆ chartBonds L n := fun _ h => (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
theorem free_mem (c : TorusBond (n*L)) : c ∈ Z ↔ c ∈ chartBonds L n ∧ c ∉ R.pinSet d := by simp [free,markedBonds]
theorem free_good (c : Z) : c.val ∉ d.1 := by intro h; exact (Finset.mem_sdiff.mp c.property).2 (reserved_pinned (subset_thickening_self _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))) c.val.2)
theorem field_idem (q : R.CoreData d) (W : S.Links (n*L)) : field q (field q W) = field q W := by funext z i; by_cases h : (z,i) ∈ R.pinSet d <;> simp [field,pin,h]
theorem field_overwrite (q : R.CoreData d) (u : Z → S.D.G) (W : S.Links (n*L)) : field q (overwriteBonds Z (u,W)) = overwriteBonds Z (u,field q W) := by funext z i; open Classical in exact if h : (z,i) ∈ Z then (by simp [field,pin,overwriteBonds,h,(Finset.mem_sdiff.mp h).2]) else (by simp [field,pin,overwriteBonds,h])
include hp hn hR in
theorem fixed_positive (V : S.Links n) (hq : labels d q ≠ 0) : 0 < fixed V d q := by have hz : 0 ≤ labels d q := Finset.prod_nonneg fun K _ => hR.2.factor_nonneg _ (.of_coarse_floor hn) _ _ _ K; refine pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (hz.lt_of_ne hq.symm)).ne' (ENNReal.ofReal_pos.mpr ?_).ne'); unfold ratio; exact dite_pos (fun _ => div_pos (kernel_pos S R.params hp _ _ _) (plain_pos (R:=R) V _)) (fun _ => zero_lt_one)
include hp hL hn hR in
theorem weight_measurable (V : S.Links n) (hq : labels d q ≠ 0) : Measurable (weight (κ) V q) := by have h := (score_borel hR hn (mirrorMarks_measurable hp hc V) d).comp (((pin_preserving d).measurable.comp ((measurable_const (a:=q.2)).prodMk measurable_id)).prodMk (measurable_const (a:=q.1))); change Measurable fun W => fineWeight (R:=R) d.2 (field q W) q.1 * transfer (κ) V d (field q W) at h; have ht := h.const_mul (fixed V d q)⁻¹; simp only [split hp hL hn hR,← mul_assoc, ENNReal.inv_mul_cancel (fixed_positive hp hn hR V hq).ne' (fixed_finite V d q),one_mul] at ht; exact ht
def fixedMarks (V : S.Links n) (d : R.Defects n) (P : S.Links (n*L)) := ENNReal.ofReal (∏ c ∈ markedBonds R (∅ : Finset (TorusSite n)) \ free d, bondPrice hp hc V P d.1 c)
theorem free_marks (V : S.Links n) (P : S.Links (n*L)) : markProduct (R:=R) ∅ ((κ) n V) d.1 P = fixedMarks hp hc V d P * ∏ c : Z, ENNReal.ofReal (S.D.linkCutoff hc (mirrorFrames hp n V c.val) (axialLink S L V P c.val)).val := by let g := bondPrice hp hc V P d.1; have hn (c : Z) : g c = (S.D.linkCutoff hc (mirrorFrames hp n V c.val) (axialLink S L V P c.val)).val := (by simp only [g,bondPrice,ite_eq_right (free_good c),mirrorMarks,axialMarks,dite_eq_right (NeZero.ne n)]); have hp' (c : Z) : 0 ≤ g c := (hn c).symm ▸ (S.D.linkCutoff hc (mirrorFrames hp n V c.val) (axialLink S L V P c.val)).property.1; change ENNReal.ofReal (∏ c ∈ markedBonds R ∅, g c) = _; rw [← Finset.prod_sdiff (show Z ⊆ markedBonds R ∅ from Finset.sdiff_subset),← Finset.prod_coe_sort (Z) g, ENNReal.ofReal_mul' (Finset.prod_nonneg fun c _ => hp' c), ENNReal.ofReal_prod_of_nonneg fun c _ => hp' c]; simp only [hn]; rfl
def bulk (V : S.Links n) (q : R.CoreData d) (P : S.Links (n*L)) := if IsHullState S R.params R.range P d.2 then
    ENNReal.ofReal (R.functional (n*L) 1 * Real.exp (-R.coupling * cutAction S R.params R.depth P + ∑ x, R.siteDensity _ x P d.2 q.1)) * (fixedMarks hp hc V d P * ENNReal.ofReal (plainProduct R.params R.coupling P V))
  else 0
theorem weight_free (V : S.Links n) (q : R.CoreData d) (W : S.Links (n*L)) : weight (κ) V q W = bulk hp hc V q (field q W) * ∏ c : Z, ENNReal.ofReal (S.D.linkCutoff hc (mirrorFrames hp n V c.val) (axialLink S L V (field q W) c.val)).val := by
  by_cases h : live q W
  · simp only [weight,bulk,ite_eq_left h,ite_eq_left (show IsHullState S R.params R.range (field q W) d.2 from h),free_marks hp hc V (d:=d)]
    ac_rfl
  simp only [weight,bulk,ite_eq_right h,ite_eq_right (show ¬IsHullState S R.params R.range (field q W) d.2 from h),zero_mul]
variable [MeasurableSpace S.D.traceLieAlgebra] [BorelSpace S.D.traceLieAlgebra]
def sample (V : S.Links n) (q : R.CoreData d) (W : S.Links (n*L)) (w : Z → S.D.traceLieAlgebra) := fieldOfFree V (field q W) (free d) fun c => expToGroup (w c)
include hp hL hn hR in
theorem chart (V : S.Links n) (hq : labels d q ≠ 0) {f : S.Links (n*L) → ℝ≥0∞} (hf : Measurable f) {vol : ℝ} (hvol : (S.D.chartMeasure vol).map expToGroup = S.D.haar.restrict (Set.range S.D.ballExp)) : (∫⁻ W, f (field q W) * weight (κ) V q W ∂linkHaar S (n*L)) = ∫⁻ W, ∫⁻ w : Z → S.D.traceLieAlgebra, f (sample V q W w) * bulk hp hc V q (sample V q W w) * ∏ c : Z, ENNReal.ofReal (cutoffFactor R.ballRadius R.barrierFn ‖(w c : S.D.TraceMatrix) - mirrorFrames hp n V c.val‖) ∂Measure.pi (fun _ : Z => S.D.chartMeasure vol) ∂linkHaar S (n*L) := by
  have hm := (hf.comp ((pin_preserving d).measurable.comp ((measurable_const (a:=q.2)).prodMk measurable_id) : Measurable (field q))).mul (weight_measurable hp hc hL hn hR V hq); change Measurable (fun W => f (field q W) * weight (κ) V q W) at hm; simp only [weight_free hp hc,← mul_assoc] at hm ⊢
  exact chartWithFill hp.L_odd ((by decide : 2 ≤ 4096).trans (hp.n₀_ge.trans hn))
    free_subset V hc (fun c => mirrorFrames hp n V c.val) (field q) (field_idem q) (field_overwrite q)
    (f:=fun P => f P * bulk hp hc V q P) hm hvol
end  /-! Tree gauges of an empty-cut fibre are trivial on every held block. The density is consequently independent of the remaining Haar variables. A general test function still depends on these variables. -/  open MeasureTheory Construction TorusFields TorusLumps LocalRecords TorusBlocks BlockTrees StepCosts ColdStepAtMirrorFrames GaugeDatum.ExponentialLocalCharts  open scoped Classical ENNReal
variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {d : R.Defects n} (hp : R.params.Admissible) (hc : IsCutoff R.ballRadius R.barrierFn) (hL : R.params.side < R.range) (hn : R.params.n₀ ≤ n) (V : S.Links n) (q : R.CoreData d)
local notation "L" => R.params.side
local notation "Z" => free d
local notation "P" => sample V q
theorem sample_filled (W : S.Links (n*L)) (w : Z → S.D.traceLieAlgebra) : field q ((P) W w) = (P) W w := by unfold sample fieldOfFree; rw [field_overwrite,field_idem]
theorem sample_pinned (W W' : S.Links (n*L)) (w w' : Z → S.D.traceLieAlgebra) {e : TorusBond (n*L)} (he : e ∈ R.pinSet d) : (P) W w e.1 e.2 = (P) W' w' e.1 e.2 := by simp only [sample,fieldOfFree,overwriteBonds,dite_eq_right (show e ∉ Z from fun h => (Finset.mem_sdiff.mp h).2 he),field,pin,dite_eq_left he]
include hp hL hn
theorem tree_held (W W' : S.Links (n*L)) (w w' : Z → S.D.traceLieAlgebra) {x : TorusSite (n*L)} (hx : parentBlock L x ∈ supportCore L R.range d) : treeGauge S L ((P) W w) x = treeGauge S L ((P) W' w') x := by refine treeGauge_in_block hp.L_odd ((by decide : 2 ≤ 4096).trans (hp.n₀_ge.trans hn)) _ _ x fun e he hex => sample_pinned V q W W' w w' ?_; have hf := parentBlock_add_unitStep_of_not_crossing (x:=e.1) (i:=e.2) (show BlockAverages.IsAxialTreeBond (torusSiteInFrame (stepBlockFrame L n) 0 e.1,e.2) from Classical.byContradiction fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).1; rw [pinSet,ite_eq_left hL]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hf,hex]; exact ⟨hx,hx⟩⟩
theorem axial_pinned (W W' : S.Links (n*L)) (w w' : Z → S.D.traceLieAlgebra) {e : TorusBond (n*L)} (he : e ∈ R.pinSet d) : axialLink S L V ((P) W w) e = axialLink S L V ((P) W' w') e := by have heq := sample_pinned V q W W' w w' he; rw [pinSet,ite_eq_left hL] at he; obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp he).2; dsimp only [axialLink]; rw [heq,tree_held hp hL hn V q W W' w w' hl,tree_held hp hL hn V q W W' w w' hr]
theorem sample_orbit (W W' : S.Links (n*L)) (w : Z → S.D.traceLieAlgebra) : let U := (P) W w; let U' := (P) W' w
    ∃ g : TorusSite (n*L) → S.D.G, (∀ y, g (blockCentreSite L y) = 1) ∧ (∀ x, parentBlock L x ∈ supportCore L R.range d → g x = 1) ∧ gaugeTransform S g U = U' := by
  intro U U'; have hn₂ := (by decide : 2 ≤ 4096).trans (hp.n₀_ge.trans hn); have ha (e) : axialLink S L V U e = axialLink S L V U' e := by
    open Classical in refine if he : e ∈ chartBonds L n then ?_ else (by rw [axialLink_tree hp.L_odd hn₂ V U e he,axialLink_tree hp.L_odd hn₂ V U' e he])
    · by_cases hf : e ∈ Z
      · exact (axialLink_of_free hp.L_odd hn₂ V (field q W) free_subset (fun c => expToGroup (w c)) ⟨e,hf⟩).trans (axialLink_of_free hp.L_odd hn₂ V (field q W') free_subset (fun c => expToGroup (w c)) ⟨e,hf⟩).symm
      exact axial_pinned hp hL hn V q W W' w w (Classical.byContradiction fun h => hf ((free_mem _).mpr ⟨he,h⟩))
  exact ⟨_,fun y => (by rw [treeGauge_centre,treeGauge_centre,inv_one,one_mul]),fun x h => (by rw [(show treeGauge S L U x = treeGauge S L U' x from tree_held hp hL hn V q W W' w w h),inv_mul_cancel]),relates_of_axial (R:=R) V U U' ha⟩
theorem fixedMarks_steady (W W' : S.Links (n*L)) (w w' : Z → S.D.traceLieAlgebra) : fixedMarks hp hc V d ((P) W w) = fixedMarks hp hc V d ((P) W' w') := by refine congrArg ENNReal.ofReal (Finset.prod_congr rfl fun e h => ?_); have he : e ∈ R.pinSet d := Classical.byContradiction fun hh => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1,hh⟩); simp only [bondPrice,mirrorMarks,axialMarks,dite_eq_right (NeZero.ne n), axial_pinned hp hL hn V q W W' w w' he]
end  /-! With all free axial links specified, the density is the same on each tree orbit. This holds even on fibres of zero thermal mass. -/  open MeasureTheory Construction TorusFields TorusLumps Blocking LocalRecords TorusBlocks  section  open ClusterExpansionOfAStep (mem_coreBlocks_iff_exists)  open ColdStepAtMirrorFrames GaugeDatum.ExponentialLocalCharts  open scoped Classical ENNReal
variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {d : R.Defects n} (hp : R.params.Admissible) (hc : IsCutoff R.ballRadius R.barrierFn) (hL : R.params.side < R.range) (hn : R.params.n₀ ≤ n) (hR : R.HasExpansions) (V : S.Links n) (q : R.CoreData d)
local notation "L" => R.params.side
local notation "Z" => free d
local notation "P" => sample V q
private theorem plainProduct_pinned (W : S.Links (n*L)) (g : TorusSite (n*L) → S.D.G) (hg : ∀ y, g (blockCentreSite L y) = 1) : plainProduct R.params R.coupling (gaugeTransform S g W) V = plainProduct R.params R.coupling W V := Finset.prod_congr rfl fun c _ => by have he := S.fieldMean_gauge g (fun b => W b.1 b.2) c; rw [hg,hg] at he; rw [(show S.plainMean L (gaugeTransform S g W) c = S.plainMean L W c by refine he.trans ?_; change S.D.toSpace 1 * _ * S.D.toSpace (1:S.D.G)⁻¹ = _; rw [inv_one,toSpace_one,one_mul,mul_one]; rfl)]
include hn hR in
private theorem bulk_split {U : S.Links (n*L)} (he : field q U = U) : ENNReal.ofReal (labels d q) * bulk hp hc V q U = fineWeight (R:=R) d.2 U q.1 * (fixedMarks hp hc V d U * ENNReal.ofReal (plainProduct R.params R.coupling U V)) := by
  by_cases h : IsHullState S R.params R.range U d.2
  swap
  · simp only [bulk,fineWeight,ite_eq_right h,ENNReal.ofReal_zero,mul_zero,zero_mul]
  have hl := labels_eq hn hR q U; rw [he] at hl; have hf := hR.2.form _ (.of_coarse_floor hn) U d.2 q.1 h; change R.labelWeight _ U d.2 q.1 = R.functional (n*L) 1 * Real.exp (-R.coupling * cutAction S R.params R.depth U + ∑ x, R.siteDensity _ x U d.2 q.1) * ∏ K ∈ chainComponents R.range d.2, R.clusterFactor _ U d.2 q.1 K at hf; have hz : 0 ≤ labels d q := Finset.prod_nonneg fun K _ => hR.2.factor_nonneg _ (.of_coarse_floor hn) _ _ _ K; rw [← hl] at hf; simp only [bulk,fineWeight,ite_eq_left h,hf,ENNReal.ofReal_mul' hz]
  ac_rfl
include hL hn hR in
theorem bulk_steady (hq : labels d q ≠ 0) (W W' : S.Links (n*L)) (w : Z → S.D.traceLieAlgebra) : bulk hp hc V q ((P) W w) = bulk hp hc V q ((P) W' w) := by
  have hz : 0 ≤ labels d q := Finset.prod_nonneg fun K _ => hR.2.factor_nonneg _ (.of_coarse_floor hn) _ _ _ K; have ht := (ENNReal.ofReal_pos.mpr (hz.lt_of_ne hq.symm)).ne'; apply (ENNReal.mul_right_inj ht ENNReal.ofReal_ne_top).mp; rw [bulk_split hp hc hn hR V q (sample_filled V q W w), bulk_split hp hc hn hR V q (sample_filled V q W' w),fixedMarks_steady hp hc hL hn V q W W' w w]; obtain ⟨g,hg,hf,he⟩ := sample_orbit hp hL hn V q W W' w; have hω : R.labels.act d.2 g q.1 = q.1 := funext fun y => by exact R.labels.act_free _ _ _ _ fun x hx => hf _ (mem_coreBlocks_iff_exists.mpr ⟨x,rfl,y,Finset.mem_union_right _ y.property,by omega⟩)
  obtain ⟨hu, hb⟩ := fineWeight_gauge hp hR hn g d.2 ((P) W w) q.1, plainProduct_pinned V ((P) W w) g hg; rw [hω,he] at hu; rw [he] at hb; rw [hu,hb]
end  /-! All changing plaquettes are cold throughout the displacement ball. This uses the centre bound at the given coarse field, with no condition on divisibility of its period. -/  open StepCosts (chartBonds)  open ColdStepAtMirrorFrames GaugeDatum.ExponentialLocalCharts  open scoped Classical ENNReal  variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {d : R.Defects n} (hp : R.params.Admissible) (hc : IsCutoff R.ballRadius R.barrierFn) (hL : R.params.side < R.range) (hn : R.params.n₀ ≤ n) (V : S.Links n) (q : R.CoreData d)
local notation "L" => R.params.side
local notation "Z" => free d
local notation "E" => (free d → S.D.traceLieAlgebra)
def centre (V : S.Links n) (d : R.Defects n) : free d → S.D.traceLieAlgebra := fun i => mirrorFrames hp n V i.val
def point (W : S.Links (n*L)) (η : E) := sample V q W (η + centre hp V d)
local notation "U" => point hp V q 1
def retained := fixedMarks hp hc V d ((U) 0)
include hL hn in
theorem mark_eq (W : S.Links (n*L)) (η : E) : fixedMarks hp hc V d (point hp V q W η) = retained hp hc V q := fixedMarks_steady hp hc hL hn V q W 1 _ _
include hn in
theorem free_axial (W : S.Links (n*L)) (η : E) (c : Z) : axialLink S L V (point hp V q W η) c.val = expToGroup (η c + mirrorFrames hp n V c.val) := axialLink_of_free hp.L_odd ((by decide : 2 ≤ 4096).trans (hp.n₀_ge.trans hn)) V (field q W) free_subset (fun i => expToGroup ((η + centre hp V d) i)) c
include hn in
theorem free_distance (W : S.Links (n*L)) (η : E) (c : Z) : S.linkDistance (axialLink S L V (point hp V q W η) c.val) (axialLink S L V (axialField V (frameLogs (mirrorFrames hp) V)) c.val) ≤ ‖η c‖ := by have hn₂ := (by decide : 2 ≤ 4096).trans (hp.n₀_ge.trans hn); have ha : axialLink S L V (axialField V (frameLogs (mirrorFrames hp) V)) c.val = expToGroup (mirrorFrames hp n V c.val) := (axialLink_filled hp.L_odd hn₂ V 1 (fun i => expToGroup (frameLogs (mirrorFrames hp) V i)) c.val).trans (dite_eq_left (free_subset c.property)); rw [free_axial hp hn,ha]; exact (exp_distance_pair (S:=S) _ _).trans (by rw [add_sub_cancel_right])
variable {V q hp hc} (hm : retained hp hc V q ≠ 0) (hv : R.validCentre (mirrorFrames hp) V)
include hL hn hm in
private theorem held_mark {e : TorusBond (n*L)} (he : e ∈ chartBonds L n) (hf : e ∉ Z) (hb : e ∉ d.1) (η : E) : (mirrorMarks hp hc n V ((U) η) e).val ≠ 0 := by have h : e ∈ R.pinSet d := Classical.byContradiction fun hn => hf ((free_mem _).mpr ⟨he,hn⟩); have heq : axialLink S L V ((U) η) e = axialLink S L V ((U) 0) e := axial_pinned hp hL hn V q 1 1 _ _ h; have hh := Finset.prod_ne_zero_iff.mp ((ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hm)).ne') e (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨he,Finset.notMem_empty _⟩,hf⟩); simpa only [bondPrice,ite_eq_right hb,mirrorMarks,axialMarks,dite_eq_right (NeZero.ne n),heq] using hh
include hL hn hm in
theorem buffer {s t : ℝ} (hs : s + 4*R.ballRadius ≤ t) {η : E} (hη : ‖η‖ ≤ R.ballRadius) (x : TorusSite (n*L)) (i j : Fin 4) {e : TorusBond (n*L)} (he : e ∈ Z) (hx : supDist e.1 x ≤ 3*R.range) (ha : curvature S (axialField V (frameLogs (mirrorFrames hp) V)) x i j < s) : curvature S ((U) η) x i j < t := by
  have hn₂ := (by decide : 2 ≤ 4096).trans (hp.n₀_ge.trans hn); refine close_plaquette_at hs hp hn₂ x i j ha ?_; intro w hw k hk
  open Classical in refine if hf : (w,k) ∈ Z then (free_distance hp hn V q 1 η ⟨(w,k),hf⟩).trans ((norm_le_pi_norm η _).trans hη) else ?_
  refine (marked_distance hp hn₂ (hcut:=hc) (X:=mirrorFrames hp) (V:=V) (W:=(U) η) (w,k) (fun _ => held_mark hL hn hm hk hf ?_ η)).le; intro ht; refine (Finset.mem_sdiff.mp he).2 (reserved_pinned ((mem_thickening ..).mpr ⟨w,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(w,k),ht,rfl⟩),?_⟩) e.2)
  have hdist := (supDist_triangle e.1 x w).trans (Nat.add_le_add hx (supDist_le_four_of_mem_plaquetteVertices (x,i,j) (by simp [plaquetteVertices]) hw)); have := hp.L_ge; rw [ite_eq_left hL]; omega
include hL hn hm hv in
theorem cold {η : E} (hη : ‖η‖ ≤ R.ballRadius) (x : TorusSite (n*L)) (i j : Fin 4) (hij : i < j) {e : TorusBond (n*L)} (he : e ∈ Z) (hx : supDist e.1 x ≤ 3*R.range) : curvature S ((U) η) x i j < R.params.threshold := buffer hL hn hm (by unfold ballRadius; linarith [hp.σ_pos]) hη x i j he hx (hv.2 x i j hij)
theorem point_fixed {e : TorusBond (n*L)} (he : e ∉ Z) (η : E) : (U) η e.1 e.2 = (U) 0 e.1 e.2 := by simp only [point,sample,fieldOfFree,overwriteBonds,dite_eq_right he]
include hL hn hm hv in
theorem hull_iff {η : E} (hη : ‖η‖ ≤ R.ballRadius) : IsHullState S R.params R.range ((U) η) d.2 ↔ IsHullState S R.params R.range ((U) 0) d.2 := by
  unfold IsHullState Blocking.torusHotSites; rw [(show torusHotLumps S R.params ((U) η) = torusHotLumps S R.params ((U) 0) by
    refine torusHotLumps_eq_of_cold_changes hp (dvd_mul_left _ _) ?_; intro x i j hij w hw k ht; have hf : (w,k) ∈ Z := Classical.byContradiction fun h => ht (point_fixed h η); have hx : supDist w x ≤ 3*R.range := (supDist_le_four_of_mem_plaquetteVertices (x,i,j) hw (by simp [plaquetteVertices])).trans (by have := hp.L_ge; omega)
    exact ⟨cold hL hn hm hv hη x i j hij hf hx, cold hL hn hm hv (by rw [norm_zero]; exact hη.trans' (norm_nonneg _)) x i j hij hf hx⟩)]
end  /-! The thermal potential and its shares on the coarse torus. A zero coefficient covers inadmissible hulls and impossible retained marks. -/  section  section  open Construction TorusFields TorusLumps Blocking LocalRecords ColdStepAtMirrorFrames  open scoped Classical ENNReal  variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {d : R.Defects n} (hp : R.params.Admissible) (hc : IsCutoff R.ballRadius R.barrierFn) (hL : R.params.side < R.range) (hn : R.params.n₀ ≤ n) (hR : R.HasExpansions) (V : S.Links n) (q : R.CoreData d) (vol : ℝ)
local notation "L" => R.params.side
local notation "Z" => free d
local notation "E" => (free d → S.D.traceLieAlgebra)
local notation "U" => point hp V q 1
def coefficient := if IsHullState S R.params R.range ((U) 0) d.2 then
    ENNReal.ofReal (R.functional (n*L) 1) * retained hp hc V q
  else 0
theorem coefficient_live (h : coefficient hp hc V q ≠ 0) : IsHullState S R.params R.range ((U) 0) d.2 ∧ retained hp hc V q ≠ 0 := by rw [coefficient,ite_ne_right_iff] at h; exact ⟨h.1,right_ne_zero_of_mul h.2⟩
theorem coefficient_finite : coefficient hp hc V q ≠ ⊤ := by unfold coefficient; exact ite_ne_top (fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (fun _ => ENNReal.zero_ne_top)
def localPart (Y : TorusSite n) (η : E) := let P := (U) η
  (∑ u ∈ sitesInBlocks L {Y}, (-R.coupling * cutShare S R.params R.depth P u + liveSite R u P d.2 q.1)) + (∑ c : TorusBond n with c.1 = Y, Real.log (S.D.linkDensity (R.params.coupling*R.coupling)
      (S.plainMean L P c) (V c.1 c.2))) +
    ∑ c : Z with parentBlock L c.val.1 = Y,
      (S.D.logJacobian (η c + mirrorFrames hp n V c.val) - Real.log vol)
def phase (η : E) := ∑ Y, localPart hp V q vol Y η
def jacobian (η : E) := ∑ c : Z, (S.D.logJacobian (η c + mirrorFrames hp n V c.val) - Real.log vol)
def actionPart (η : E) := -R.coupling * cutAction S R.params R.depth ((U) η) + ∑ u, R.siteDensity _ u ((U) η) d.2 q.1
variable {hp hc V q}
include hn hR in
theorem phase_eq (hq : labels d q ≠ 0) {η : E} (he : IsHullState S R.params R.range ((U) η) d.2) : phase hp V q vol η = actionPart hp V q η + Real.log (plainProduct R.params R.coupling ((U) η) V) + jacobian hp V vol η := by
  obtain ⟨h₂, hl⟩ := ((by decide : 2 ≤ 4096).trans (hp.n₀_ge.trans hn)).trans (Nat.le_mul_of_pos_right n (NeZero.pos L)), labels_eq hn hR q ((U) η); rw [show field q ((U) η) = (U) η from sample_filled V q 1 _] at hl; have ht (u) : liveSite R u ((U) η) d.2 q.1 = R.siteDensity _ u ((U) η) d.2 q.1 := ite_eq_left ⟨he,Finset.prod_ne_zero_iff.mp (hl ▸ hq)⟩; have hp' (c : TorusBond n) : 0 < S.D.linkDensity (R.params.coupling*R.coupling) (S.plainMean L ((U) η) c) (V c.1 c.2) := (LinkLaw.density_pos_log S.D.haar _ _ (continuous_const.inner (GaugeDatum.ExponentialNeighbourhood.continuous_toSpace S.D)) 0 _).1
  simp only [phase,localPart,actionPart,jacobian,Finset.sum_add_distrib,(show ∀ f : TorusSite (n*L) → ℝ, (∑ a : TorusSite n, ∑ u ∈ sitesInBlocks L {a}, f u) = ∑ u, f u by
    intro f; simp only [sitesInBlocks,Finset.mem_singleton]
    exact Finset.sum_fiberwise _ _ _),← Finset.mul_sum, sum_cutShare S hp R.depth h₂,ht]
  rw [Finset.sum_fiberwise Finset.univ (fun c : TorusBond n => c.1), Finset.sum_fiberwise Finset.univ (fun c : Z => parentBlock L c.val.1), plainProduct,Real.log_prod (fun c _ => (hp' c).ne')]
include hn hL hR in
theorem bulk_phase (hq : labels d q ≠ 0) (hv : R.validCentre (mirrorFrames hp) V) (hc : IsCutoff R.ballRadius R.barrierFn) {η : E} (hη : ‖η‖ ≤ R.ballRadius) : ENNReal.ofReal (Real.exp (jacobian hp V vol η)) * bulk hp hc V q ((U) η) = coefficient hp hc V q * ENNReal.ofReal (Real.exp (phase hp V q vol η)) := by
  have hm := mark_eq hp hc hL hn V q 1 η; by_cases ht : retained hp hc V q = 0
  · simp only [bulk,coefficient,hm,ht,zero_mul,mul_zero,ite_self]
  have he := hull_iff hL hn ht hv hη; by_cases hh : IsHullState S R.params R.range ((U) η) d.2
  swap
  · simp only [bulk,coefficient,he,ite_eq_right (mt he.mpr hh),zero_mul,mul_zero]
  rw [phase_eq hn hR vol hq hh,Real.exp_add,Real.exp_add, Real.exp_log (plain_pos (R:=R) V ((U) η))]; simp only [bulk,coefficient,ite_eq_left hh,ite_eq_left (he.mp hh),hm,actionPart, ENNReal.ofReal_mul' (Real.exp_pos _).le,ENNReal.ofReal_mul (Real.exp_pos _).le]
  ac_rfl
end  /-! The unnormalized law on a fixed mark splits into a constant, the tree Haar law and the Gibbs law of the displaced axial links. -/  open MeasureTheory Construction Blocking ColdStepAtMirrorFrames GaugeDatum.ExponentialLocalCharts  open scoped Classical ENNReal
variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {d : R.Defects n} {hp : R.params.Admissible} (hc : IsCutoff R.ballRadius R.barrierFn) (hL : R.params.side < R.range) (hn : R.params.n₀ ≤ n) (hR : R.HasExpansions) {V : S.Links n} {q : R.CoreData d} {vol : ℝ} (hq : labels d q ≠ 0) (hv : R.validCentre (mirrorFrames hp) V)
local notation "L" => R.params.side
local notation "Z" => free d
local notation "E" => (free d → S.D.traceLieAlgebra)
local notation "κ" => mirrorMarks hp hc
local notation "C" => coefficient hp hc V q
def density (hp : R.params.Admissible) (V : S.Links n) (q : R.CoreData d) (vol : ℝ) (η : E) := ENNReal.ofReal (R.ballWeight η * Real.exp (phase hp V q vol η))
include hL hn hR hq hv in
private theorem integrand (W : S.Links (n*L)) (η : E) (a : ℝ≥0∞) : ENNReal.ofReal (Real.exp (jacobian hp V vol η)) * (a * bulk hp hc V q (point hp V q W η) * ∏ c : Z, ENNReal.ofReal (cutoffFactor R.ballRadius R.barrierFn ‖η c‖)) = C * (a * density hp V q vol η) := by
  rw [(show (∏ c : Z, ENNReal.ofReal (cutoffFactor R.ballRadius R.barrierFn ‖η c‖)) = ENNReal.ofReal (R.ballWeight η) from (ENNReal.ofReal_prod_of_nonneg fun _ _ => (hc.cutoffFactor_nonneg_le_one (norm_nonneg _)).1).symm),density,ENNReal.ofReal_mul' (Real.exp_pos _).le]
  open Classical in refine if hz : R.ballWeight η = 0 then (by rw [hz,ENNReal.ofReal_zero,mul_zero,mul_zero,zero_mul,mul_zero,mul_zero]) else ?_
  have hs : bulk hp hc V q (point hp V q W η) = bulk hp hc V q (point hp V q 1 η) := bulk_steady hp hc hL hn hR V q hq W 1 _; rw [hs,← mul_assoc,mul_left_comm _ a, bulk_phase hL hn hR vol hq hv hc (mem_ball_zero_iff.mp (show η ∈ Metric.ball 0 R.ballRadius by rw [← support_ballWeight hp]; exact hz)).le]
  ac_rfl
variable [MeasurableSpace S.D.traceLieAlgebra] [BorelSpace S.D.traceLieAlgebra] (hvol : 0 < vol) (hchart : (S.D.chartMeasure vol).map expToGroup = S.D.haar.restrict (Set.range S.D.ballExp))  include hL hn hR hq hv hvol hchart
theorem unnormalized {f : S.Links (n*L) → ℝ≥0∞} (hf : Measurable f) : (∫⁻ W, f (field q W) * weight (κ) V q W ∂linkHaar S (n*L)) = C * ∫⁻ W, ∫⁻ η : E, f (point hp V q W η) * density hp V q vol η ∂volume ∂linkHaar S (n*L) := by rw [chart hp hc hL.le hn hR V hq hf hchart, ← lintegral_const_mul' _ _ (coefficient_finite hp hc V q)]; refine lintegral_congr fun W => ?_; rw [← lintegral_const_mul' _ _ (coefficient_finite hp hc V q)]; have hs (i : Z) : R.ballRadius + ‖centre hp V d i‖ ≤ S.D.logRadius := hv.1 ⟨i.val,free_subset i.property⟩; exact (S.D.chart_displace hvol hchart R.barrierFn (centre hp V d) hs (fun w => f (sample V q W w) * bulk hp hc V q (sample V q W w))).trans (lintegral_congr fun η => integrand hc hL hn hR hq hv W η (f (point hp V q W η)))
theorem thermal_eq : thermal (κ) V d q = C * ∫⁻ η : E, density hp V q vol η := by
  have : IsProbabilityMeasure (linkHaar S (n*L)) := by unfold linkHaar; infer_instance
  simpa only [thermal,one_mul,lintegral_const,measure_univ,mul_one] using (unnormalized hc hL hn hR hq hv hvol hchart (f:=fun _ => 1) measurable_const)
theorem test_eq (ht : 0 < thermal (κ) V d q) {f : S.Links (n*L) → ℝ} (hf : Measurable f) : test (κ) V d q f = (∫⁻ W, ∫⁻ η : E, ENNReal.ofReal (f (point hp V q W η)) * density hp V q vol η ∂volume ∂linkHaar S (n*L)) / ∫⁻ η : E, density hp V q vol η := by
  have he := thermal_eq hc hL hn hR hq hv hvol hchart; have hm : C ≠ 0 := left_ne_zero_of_mul (he ▸ ht.ne'); unfold test; rw [he]
  conv_rhs => rw [← ENNReal.mul_div_mul_left _ _ hm (coefficient_finite hp hc V q)]
  congr 1; exact (lintegral_congr fun W => mul_comm _ _).trans (unnormalized hc hL hn hR hq hv hvol hchart hf.ennreal_ofReal)
end  end YangMills.GaugeGroups.SimpleModel.RG.StepSetup.Pinned  end  /-! Continuity of the total pinned potential follows from the incoming label weight. Its individual site densities need not be continuous. -/  namespace YangMills.GaugeGroups.SimpleModel.RG.StepSetup.Pinned  section  open Construction TorusFields TorusLumps Blocking ColdStepAtMirrorFrames  open scoped Classical ENNReal ContDiff
variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {d : R.Defects n} {hp : R.params.Admissible} {hc : IsCutoff R.ballRadius R.barrierFn} (hL : R.params.side < R.range) (hn : R.params.n₀ ≤ n) (hR : R.HasExpansions) {V : S.Links n} {q : R.CoreData d} (hq : labels d q ≠ 0) (hv : R.validCentre (mirrorFrames hp) V) (hC : coefficient hp hc V q ≠ 0)
local notation "Z" => free d
local notation "E" => (free d → S.D.traceLieAlgebra)
local notation "U" => point hp V q 1
local notation "𝒟" => Metric.closedBall (0 : E) R.ballRadius
theorem smooth_point {η : E} (w : TorusSite (n*R.params.side)) (i : Fin 4) : ContDiffAt ℝ ω (fun v => S.D.toSpace ((U) v w i)) η := by open Classical in exact if hw : (w,i) ∈ Z then (by simp only [point,sample,fieldOfFree,overwriteBonds,dite_eq_left hw]; exact smooth_move (S:=S) _ _ ((contDiffAt_pi.mp contDiffAt_id (⟨(w,i),hw⟩ : Z)).add contDiffAt_const)) else (by simp only [point,sample,fieldOfFree,overwriteBonds,dite_eq_right hw]; exact contDiffAt_const)
include hL hn hv hC in
theorem hull_on {η : E} (hη : ‖η‖ ≤ R.ballRadius) : IsHullState S R.params R.range ((U) η) d.2 := by obtain ⟨ht,h⟩ := coefficient_live hp hc V q hC; exact (hull_iff hL hn h hv hη).mpr ht
include hn hR in
theorem label_on {η : E} (hη : IsHullState S R.params R.range ((U) η) d.2) : R.labelWeight (n*R.params.side) ((U) η) d.2 q.1 = R.functional (n*R.params.side) 1 * Real.exp (actionPart hp V q η) * labels d q := by have hs := labels_eq hn hR q ((U) η); rw [show field q ((U) η) = (U) η from sample_filled V q 1 _] at hs; rw [hs]; exact hR.2.form _ (.of_coarse_floor hn) _ _ _ hη
include hn hR hq in
theorem label_pos {η : E} (hη : IsHullState S R.params R.range ((U) η) d.2) : 0 < R.labelWeight (n*R.params.side) ((U) η) d.2 q.1 := by have hN := hn.trans (Nat.le_mul_of_pos_right n (NeZero.pos R.params.side)); refine lt_of_le_of_ne (hR.2.nonneg _ (.of_coarse_floor hn) _ _ _ hη) ?_; rw [label_on hn hR hη]; exact (mul_ne_zero (mul_ne_zero (hR.1.positive _ hN 1 (cold_one hp.σ_pos)).ne' (Real.exp_pos _).ne') hq).symm
theorem far_from_pin {e : TorusBond (n*R.params.side)} (he : e ∈ Z) {a : TorusSite (n*R.params.side)} (ha : a ∈ d.2) : 3*R.range < supDist e.1 a := by refine lt_of_not_ge fun h => (Finset.mem_sdiff.mp he).2 (reserved_pinned ?_ e.2); exact (mem_thickening ..).mpr ⟨a,Finset.mem_union_right _ ha,by split <;> omega⟩
include hn hR hq in
theorem label_smooth {η : E} (hη : IsHullState S R.params R.range ((U) η) d.2) : ContDiffAt ℝ 3 (fun w => R.labelWeight (n*R.params.side) ((U) w) d.2 q.1) η := by let f := fun W => R.labelWeight (n*R.params.side) W d.2 q.1; refine smooth_in_bonds Z (f:=f) (W:=(U)) (fun w e he => (point_fixed he w).trans (point_fixed he η).symm) ?_ (smooth_point (q:=q) (hp:=hp)); intro k c X; refine (hR.2.smooth _ (.of_coarse_floor hn) _ _ _ hη (label_pos hn hR hq hη) k (fun i => (c i).val) X ?_).1; intro i a ha; change R.range ≤ supDist (c i).val.1 a; have := far_from_pin (c i).property ha; omega
private theorem split_log {A P : ℝ} (x : ℝ) (ha : A ≠ 0) (hp : P ≠ 0) : x = Real.log (A * Real.exp x * P) - Real.log P - Real.log A := by rw [Real.log_mul (mul_ne_zero ha (Real.exp_pos _).ne') hp, Real.log_mul ha (Real.exp_pos _).ne',Real.log_exp]; ring
include hL hn hR hq hv hC in
theorem action_continuous : ContinuousOn (actionPart hp V q) (𝒟) := by let f := fun η => R.labelWeight (n*R.params.side) ((U) η) d.2 q.1; have hh (z) (hz : z ∈ 𝒟) := hull_on hL hn hv hC (mem_closedBall_zero_iff.mp hz); have ht := (show ContinuousOn f (𝒟) from fun z hz => (label_smooth hn hR hq (hh z hz)).continuousAt.continuousWithinAt).log (fun z hz => (label_pos hn hR hq (hh z hz)).ne'); refine ((ht.sub (continuousOn_const (c:=Real.log (labels d q)))).sub (continuousOn_const (c:=Real.log (R.functional (n*R.params.side) 1)))).congr ?_; intro η hη; have hA := (hR.1.positive _ (hn.trans (Nat.le_mul_of_pos_right n (NeZero.pos R.params.side))) 1 (cold_one hp.σ_pos)).ne'; simp only [Pi.sub_apply,f,label_on hn hR (hh η hη)]; exact split_log _ hA hq
theorem plain_pinned_continuous : Continuous fun η => plainProduct R.params R.coupling ((U) η) V := by refine continuous_finsetProd _ fun c _ => link_comp S continuous_const (continuous_iff_continuousAt.mpr fun η => ?_) continuous_const; exact (S.fieldMean_smooth (L:=R.params.side) (X:=fun ξ b => (U) ξ b.1 b.2) (fun b => smooth_point (η:=η) b.1 b.2) c).continuousAt
include hL hn hR hq hv hC in
theorem phase_continuous (vol : ℝ) : ContinuousOn (phase hp V q vol) (𝒟) := by
  refine (((action_continuous hL hn hR hq hv hC).add (show Continuous fun η => Real.log (plainProduct R.params R.coupling ((U) η) V) from (plain_pinned_continuous (q:=q) (hp:=hp)).log (fun _ => (plain_pos (R:=R) V _).ne')).continuousOn).add (show ContinuousOn (jacobian hp V vol) (𝒟) by
    refine continuousOn_finsetSum _ fun c _ => ContinuousOn.sub ?_ continuousOn_const; intro η hη
    exact ((jacobian_smooth S.D (show ‖η c + mirrorFrames hp n V c.val‖ ≤ S.D.logRadius from (norm_add_le _ _).trans ((add_le_add_left ((norm_le_pi_norm η c).trans (mem_closedBall_zero_iff.mp hη)) _).trans (hv.1 ⟨c.val,free_subset c.property⟩)))).continuousAt.comp (f:=fun v : E => v c + mirrorFrames hp n V c.val) ((continuous_apply c).add continuous_const).continuousAt).continuousWithinAt)).congr ?_
  exact fun η hη => phase_eq hn hR vol hq (hull_on hL hn hv hC (mem_closedBall_zero_iff.mp hη))
end  /-! Exact factorization of the pinned integral. The activation assigned to a site uses only the free links based in that block. -/  open MeasureTheory Construction TorusFields TorusLumps Blocking ColdStepAtMirrorFrames GaugeDatum.ExponentialLocalCharts  open ClusterExpansionOfAStep (AEBounded)  open scoped Classical ENNReal
variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {d : R.Defects n} {hp : R.params.Admissible} {hc : IsCutoff R.ballRadius R.barrierFn} (hL : R.params.side < R.range) (hn : R.params.n₀ ≤ n) (hR : R.HasExpansions) {V : S.Links n} {q : R.CoreData d} (hq : labels d q ≠ 0) (hv : R.validCentre (mirrorFrames hp) V) (hC : coefficient hp hc V q ≠ 0) [MeasurableSpace S.D.traceLieAlgebra] [BorelSpace S.D.traceLieAlgebra] {vol : ℝ} (hvol : 0 < vol) (hchart : (S.D.chartMeasure vol).map expToGroup = S.D.haar.restrict (Set.range S.D.ballExp))
local notation "L" => R.params.side
local notation "Z" => free d
local notation "E" => (free d → S.D.traceLieAlgebra)
noncomputable def owner (c : Z) := parentBlock L c.val.1
noncomputable def piece (hp : R.params.Admissible) (V : S.Links n) (q : R.CoreData d) (vol a : ℝ) (Y : TorusSite n) := localPart hp V q vol Y 0 + StepSetup.charge (owner (d:=d)) (fun _ => R.singleLog a) Y + R.tiltAt owner (phase hp V q vol) a Y
include hL hn hR hq hv hC in
theorem partition (vol a : ℝ) : 0 < R.ballMass (phase hp V q vol) ∧ Real.log (R.ballMass (phase hp V q vol)) = ∑ Y, piece hp V q vol a Y := by
  have hg : AEBounded (R.ballLaw Z) (gaussian a) := bounded_ballLaw (continuous_gaussian a).continuousOn; have ha (Y) : AEBounded (R.ballLaw Z) (activation owner (phase hp V q vol) a Y) := by refine activation_ae _ _ ?_ a Y; intro f hf hf'; exact bounded_ballLaw ((phase_continuous hL hn hR hq hv hC vol).comp hf.continuousOn (by intro η hη; exact mem_closedBall_zero_iff.mpr ((hf' η).trans (mem_closedBall_zero_iff.mp hη))))
  obtain ⟨hpos,he⟩ := log_ballMass hp hc (phase hp V q vol) hg (activation owner (phase hp V q vol) a) ha (sum_activation owner (phase hp V q vol) a); refine ⟨hpos,?_⟩; rw [he]; simp only [piece,Finset.sum_add_distrib,sum_charge,Finset.sum_const, Finset.card_univ,nsmul_eq_mul,reference_gaussian hp]; rfl
include hL hn hR hq hv hC in
theorem density_mass (vol a : ℝ) : (∫⁻ η : E, density hp V q vol η) = ∏ Y, ENNReal.ofReal (Real.exp (piece hp V q vol a Y)) := by obtain ⟨ht,he⟩ := partition hL hn hR hq hv hC vol a; rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),← Real.exp_sum, ← he,Real.exp_log ht]; exact (ENNReal.ofReal_toReal (show (∫⁻ η : E, density hp V q vol η) ≠ ⊤ from (ENNReal.toReal_pos_iff.mp ht).2.ne)).symm
include hL hn hR hq hv hvol hchart
theorem product (hc : IsCutoff R.ballRadius R.barrierFn) (a : ℝ) : thermal (mirrorMarks hp hc) V d q = coefficient hp hc V q * ∏ Y, ENNReal.ofReal (Real.exp (piece hp V q vol a Y)) := by rw [thermal_eq hc hL hn hR hq hv hvol hchart]; open Classical in exact if hm : coefficient hp hc V q = 0 then (by rw [hm,zero_mul,zero_mul]) else (by rw [density_mass hL hn hR hq hv hm vol a])
theorem thermal_pos_iff (hc : IsCutoff R.ballRadius R.barrierFn) : 0 < thermal (mirrorMarks hp hc) V d q ↔ coefficient hp hc V q ≠ 0 := by rw [product hL hn hR hq hv hvol hchart hc 0,pos_iff_ne_zero]; exact ⟨left_ne_zero_of_mul,fun h => mul_ne_zero h (Finset.prod_ne_zero_iff.mpr fun _ _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')⟩
end YangMills.GaugeGroups.SimpleModel.RG.StepSetup.Pinned  /-! Agreement of the coarse field and all data in components touching a common box. -/  noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.RG.StepSetup.Pinned  section  open Construction TorusFields  open scoped Classical ENNReal  variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {Y : TorusSite n} {k r : ℕ}
abbrev Record (R : StepSetup S) (n : ℕ) [NeZero n] := S.Links n × R.Draw n
def Near (Y : TorusSite n) (k : ℕ) (u v : Record R n) : Prop := ∀ X, supDist Y X ≤ k → u.1 X = v.1 X ∧ SharesAt u.2 v.2 X
variable {u v : Record R n}
theorem Near.refl : Near Y k u u := fun _ _ => ⟨rfl,fun _ _ => ⟨Iff.rfl,fun _ _ => rfl⟩⟩
theorem Near.mono (h : Near Y k u v) (hr : r ≤ k) : Near Y r u v := fun X hx => h X (hx.trans hr)
end  /-! Retained cutoff factors are a genuine local product, including the rejected marks whose failure probabilities can vanish. -/  open Construction TorusFields TorusLumps Blocking LocalRecords ColdStepAtMirrorFrames  open scoped Classical ENNReal  section  variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] (hp : R.params.Admissible) (hc : IsCutoff R.ballRadius R.barrierFn) {u : Record R n}
local notation "L" => R.params.side
local notation "P" => point hp (Prod.fst u) (Sigma.snd (Prod.snd u)) 1
def closedBonds (d : R.Defects n) := markedBonds R (∅ : Finset (TorusSite n)) \ free d
def marksAt (p : Record R n) (X : TorusSite n) := ∏ e ∈ closedBonds p.2.1 with parentBlock L e.1 = X,
    ENNReal.ofReal (bondPrice hp hc p.1 (point hp p.1 p.2.2 1 0) p.2.1.1 e)
theorem prod_marksAt : (∏ X, marksAt hp hc u X) = retained hp hc u.1 u.2.2 := by unfold marksAt; rw [Finset.prod_fiberwise _ (fun e : TorusBond (n*L) => parentBlock L e.1)]; symm; unfold retained fixedMarks; refine ENNReal.ofReal_prod_of_nonneg fun c _ => ?_; unfold bondPrice; dsimp only; exact ite_nonneg (sub_nonneg.mpr (mirrorMarks hp hc n u.1 ((P) 0) c).property.2) (mirrorMarks hp hc n u.1 ((P) 0) c).property.1
end  /-! Each chain of incoming labels belongs to a single occupied component. Its hot witness is therefore fixed even for a chain larger than the comparison box. -/  variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {hp : R.params.Admissible} {u v : Record R n} (hr : 2^16 ≤ R.range) (hu : u.2.1 ∈ R.allowed ∅)
local notation "L" => R.params.side
local notation "P" => point hp (Prod.fst u) (Sigma.snd (Prod.snd u)) 1 0
local notation "Q" => point hp (Prod.fst v) (Sigma.snd (Prod.snd v)) 1 0
omit [NeZero n] in
theorem closed_component {t d : R.Defects n} (ht : R.present t d) (x) (hx : x ∈ t.2) (y) (hy : y ∈ d.2) (h : supDist x y ≤ R.range) : y ∈ t.2 := by by_contra hh; have hy' : y ∈ (d \ t).2 := Finset.mem_sdiff.mpr ⟨hy,hh⟩; have := ht.2 _ (Finset.mem_union_right _ hx) _ (Finset.mem_union_right _ hy'); omega
include hr hu in
theorem component_witness {X : Finset (TorusSite (n*L))} (hX : X ∈ chainComponents R.range u.2.1.2) {z : TorusSite (n*L)} (hz : z ∈ X) (hs : SharesAt u.2 v.2 (parentBlock L z)) (hh : IsHullState S R.params R.range (Q) v.2.1.2) : ∃ l ∈ Blocking.torusHotLumps S R.params (P), (l ∩ X).Nonempty := by have hz' := subset_of_mem_chainComponents hX hz; obtain ⟨t,ht,hz₀,hz₁⟩ := present_covering hu (Finset.mem_union_right _ hz'); obtain ⟨he,hq⟩ := hs t (Finset.mem_image_of_mem _ hz₀); obtain ⟨ht', hK⟩ := he.mp ht, restrict_chainComponents_of_closed ht.1.2 (closed_component ht) hX hz (hz₁ hz'); have hK' := mem_chainComponents_of_closed ht'.1.2 (closed_component ht') hK; obtain ⟨l,hl,w,hw⟩ := hh.2 _ hK'; obtain ⟨hlw,hw'⟩ := Finset.mem_inter.mp hw; refine ⟨l,hot_lump_agree hp (dvd_mul_left _ _) hl hlw ?_,w,hw⟩; intro x hx; have hz'' : x ∈ R.reserved t.val := (mem_thickening ..).mpr ⟨w, Finset.mem_union_right _ (subset_of_mem_chainComponents hK hw'),by split <;> omega⟩; obtain ⟨hv₁, hu₁⟩ := field_keep ht'.1 v.2.2 (Q) 1 _ hz'', field_keep ht.1 u.2.2 (P) 1 _ hz''; rw [show field v.2.2 (Q) = (Q) from sample_filled v.1 v.2.2 1 _] at hv₁; rw [show field u.2.2 (P) = (P) from sample_filled u.1 u.2.2 1 _,hq ht ht'] at hu₁; exact hv₁.trans hu₁.symm
