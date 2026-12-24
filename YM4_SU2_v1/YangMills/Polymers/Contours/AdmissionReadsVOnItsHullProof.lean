import YangMills.Polymers.Contours.ContoursFromBases
import YangMills.Polymers.Contours.LabelsByShapesProof
import YangMills.Polymers.Contours.ChartCoordinateIsBorelProof
import YangMills.Polymers.Contours.TopFieldOffTheHull
import YangMills.Polymers.Contours.ImageStateIsBorelProof
import YangMills.Polymers.Contours.CalculusOfASplit
import YangMills.Polymers.Contours.CostsOfTwoSettings
import YangMills.Polymers.Contours.ZonesOfAGround
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace YangMills.Construction
open MeasureTheory TorusFields TorusLumps StepSettings StepCosts
namespace ClusterExpansionOfAStep
variable {R : StepSetup} {n : ℕ} [NeZero n]
namespace HullLocality
open Set BlockAverages LumpContours ColdStepAtMirrorFrames TopLevelSites BlockPlaces TorusBalls
private theorem measurable_fixed_marks (hcut : IsCutoff R.ballRadius R.barrierFn) (C : Finset (TorusSite n))
    (V : TorusField n) (bad : Finset (TorusBond (n * R.params.side))) : Measurable fun W => markProduct R C V W bad :=
  ChartMarkMeasurability.measurable_product_marks hcut StepCosts.chartCoordMeasurable_holds V (markedBonds R C) bad
theorem measurable_fieldWithStoredLinks (q : CoarseState R n) : Measurable q.fieldWithStoredLinks :=
  (StateMeasurability.measurable_fieldWithStoredLinks (R := R) q.1).comp (measurable_const.prodMk measurable_id)
variable (R) in
abbrev heldSites (q : CoarseState R n) (C : Finset (TorusSite n)) : Finset (TorusSite (n * R.params.side)) :=
  q.storedBadBonds.image Prod.fst ∪ q.labelSet ∪ sitesInBlocks R.params.side C
theorem bondMark_eq_of_near (hFr : FrameLocality.FrameCoordLocal) (hR : R.IsWellPosed) {V V' : TorusField n}
    (q : CoarseState R n) {W₀ W : TorusField (n * R.params.side)} {Yt : Finset (TorusSite (n * R.params.side))}
    {ω₀ : Yt → R.labels.Ω} {bad₀ : Finset (TorusBond (n * R.params.side))} {b : BaseChoice R.params.side n}
    (hst : coarseStateOf R (hotCoreSites R V) W₀ Yt ω₀ bad₀ b = q)
    (hV : ∀ c : TorusBond n, (c.1 ∈ q.1 ∨ c.1 + TorusFields.unitStep n c.2 ∈ q.1) → V' c.1 c.2 = V c.1 c.2)
    {c : TorusBond (n * R.params.side)} (hc : parentBlock R.params.side c.1 ∈ q.markedZone ∨
      ∃ u ∈ heldSites R q (hotCoreSites R V), _root_.YangMills.Construction.TorusFields.supDist c.1 u ≤ 10 * R.range) :
    bondMark R V' W c = bondMark R V W c := by
  have hzone : q.markedZone = storedBlocks R.params.side R.range bad₀ Yt (hotCoreSites R V) :=
    hst ▸ markedZone_coarseStateOf _ _ _ _ _ _
  have hq1 : q.1 = thickening (R.nextRange / 2) q.markedZone := by rw [hzone, ← hst]; rfl
  have hheld (u) (hu : u ∈ heldSites R q (hotCoreSites R V)) : parentBlock R.params.side u ∈ q.markedZone := by
    rw [hzone]
    rw [← hst] at hu; rcases Finset.mem_union.mp hu with hu | hu
    · rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
        rw [mem_storedBadBonds_coarseStateOf] at hd; exact hd.2
      · rw [mem_labelSet_coarseStateOf] at hu; exact hu.2
    · exact Finset.mem_union_left _ (mem_sitesInBlocks.mp hu)
  obtain ⟨z, hz, hd⟩ : ∃ z ∈ q.markedZone,
      _root_.YangMills.Construction.TorusFields.supDist (parentBlock R.params.side c.1) z ≤ 10 * R.range / R.params.side + 1 := by
    rcases hc with hc | ⟨u, hu, hd⟩
    · exact ⟨_, hc, by rw [supDist_self]; exact Nat.zero_le _⟩
    · exact ⟨_, hheld u hu, (supDist_parentBlock_le_div_add_one _ _ _).trans
        (Nat.add_le_add_right (Nat.div_le_div_right hd) 1)⟩
  have hr := hR.range_ge_side; have hr1 := hR.range_le
  have hL := hR.admissible.L_ge
  have h3 : R.frameReach = R.range / 2 ^ 11 := rfl
  refine TorusFieldLocality.bondMark_eq_of_agree_on_parent_balls hFr hR.admissible c
    (by omega) (fun d hd' _ => hV d (Or.inl ?_)) (fun _ _ _ => rfl)
  refine hq1.symm ▸ (mem_thickening _ _ _).mpr ⟨z, hz, ?_⟩
  have h1 := _root_.YangMills.Construction.TorusFields.supDist_triangle d.1 (parentBlock R.params.side c.1) z
  have h2 : 10 * R.range / R.params.side ≤ 10 * R.range / 2 ^ 16 := Nat.div_le_div_left hL (by norm_num); omega
theorem sum_markProduct_congr (hA : AdmissionIffComponentTests) (hFr : FrameLocality.FrameCoordLocal)
    (hR : R.IsWellPosed) (hs : IsBlockTorusSide R.params n) {V V' : TorusField n} (q : CoarseState R n)
    (hq : IsHullState R.params R.nextRange V q.1)
    (hV : ∀ c : TorusBond n, (c.1 ∈ q.1 ∨ c.1 + TorusFields.unitStep n c.2 ∈ q.1) → V' c.1 c.2 = V c.1 c.2)
    (W : TorusField (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side)))
    (ω : Yt → R.labels.Ω) (b : BaseChoice R.params.side n) : ∑ bad ∈ (markedBonds R (hotCoreSites R V)).powerset,
        (if IsHullState R.params R.range W Yt ∧ coarseStateOf R (hotCoreSites R V) W Yt ω bad b = q then
          ENNReal.ofReal (markProduct R (hotCoreSites R V) V' W bad) else 0) =
      ∑ bad ∈ (markedBonds R (hotCoreSites R V)).powerset,
        (if IsHullState R.params R.range W Yt ∧ coarseStateOf R (hotCoreSites R V) W Yt ω bad b = q then
          ENNReal.ofReal (markProduct R (hotCoreSites R V) V W bad) else 0) := by
  set C := hotCoreSites R V with hCdef
  set M := markedBonds R C with hMdef
  by_cases hex : ∃ bad₀ ∈ M.powerset, IsHullState R.params R.range W Yt ∧ coarseStateOf R C W Yt ω bad₀ b = q
  · obtain ⟨bad₀, hb₀, hhull, hst⟩ := hex; have hb₀M := Finset.mem_powerset.mp hb₀
    obtain ⟨htest, hcase⟩ := (hA R hR.readsCaseTests n hs V q hq W Yt ω bad₀ b hb₀M hhull).mp hst
    let must : TorusBond (n * R.params.side) → Prop := fun c => c ∈ q.storedBadBonds
    let may : TorusBond (n * R.params.side) → Prop := fun c =>
      c ∈ q.storedBadBonds ∨ (parentBlock R.params.side c.1 ∉ q.markedZone ∧
        ∀ u ∈ heldSites R q C, 10 * R.range < _root_.YangMills.Construction.TorusFields.supDist c.1 u)
    have hbz : ∀ c, c ∈ q.storedBadBonds → parentBlock R.params.side c.1 ∈ q.markedZone := fun c hc =>
      ((hcase.mem_badBonds_iff c).mp hc).2
    have hP (bad) (hbad : bad ∈ M.powerset) : (IsHullState R.params R.range W Yt ∧ coarseStateOf R C W Yt ω bad b = q) ↔
        ((∀ c ∈ M, must c → c ∈ bad) ∧ (∀ c ∈ bad, may c)) := by
      have hbM := Finset.mem_powerset.mp hbad; refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
      · rintro ⟨-, h⟩; have hc := ((hA R hR.readsCaseTests n hs V q hq W Yt ω bad b hbM hhull).mp h).2
        refine ⟨fun c _ hm => ((hc.mem_badBonds_iff c).mp hm).1, fun c hcb => ?_⟩
        by_cases hz : parentBlock R.params.side c.1 ∈ q.markedZone
        · exact Or.inl ((hc.mem_badBonds_iff c).mpr ⟨hcb, hz⟩)
        · exact Or.inr ⟨hz, fun u hu => hc.far_badBonds c hcb hz u hu⟩
      · refine ⟨hhull, (hA R hR.readsCaseTests n hs V q hq W Yt ω bad b hbM hhull).mpr ⟨htest, ?_⟩⟩
        refine
          { field_eq := hcase.field_eq
            mem_support_iff := hcase.mem_support_iff
            labeling_eq := hcase.labeling_eq
            mem_badBonds_iff := fun c => ⟨fun hc => ⟨h1 c (hb₀M ((hcase.mem_badBonds_iff c).mp hc).1) hc, hbz c hc⟩, ?_⟩
            baseOffset_eq := hcase.baseOffset_eq
            far_badBonds := fun c hc hz => ?_
            far_support := hcase.far_support }
        · exact fun ⟨hc, hz⟩ => Or.elim (h2 c hc) (fun h => h) (fun h => absurd hz h.1)
        · exact Or.elim (h2 c hc) (fun h => absurd (hbz c h) hz) (fun h => h.2)
    have key (U : TorusField n) : ∑ bad ∈ M.powerset,
        (if IsHullState R.params R.range W Yt ∧ coarseStateOf R C W Yt ω bad b = q then
          ENNReal.ofReal (markProduct R C U W bad) else 0) =
        ENNReal.ofReal (∏ c ∈ M, (if must c then 1 - bondMark R U W c else if may c then 1
          else bondMark R U W c)) := by
      have hU := congrArg ENNReal.ofReal
        (sum_powerset_constrained_prod M (fun c => bondMark R U W c) must may (fun c h => Or.inl h))
      refine Eq.trans ?_ (hU.trans (by congr!)); rw [ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun bad hbad => ?_
        by_cases hok : (∀ c ∈ M, must c → c ∈ bad) ∧ (∀ c ∈ bad, may c)
        · rw [if_pos ((hP bad hbad).mpr hok), if_pos hok]; unfold markProduct
          congr!
        · rw [if_neg (fun h => hok ((hP bad hbad).mp h)), if_neg hok, ENNReal.ofReal_zero]
      · intro bad _
        if hok : (∀ c ∈ M, must c → c ∈ bad) ∧ (∀ c ∈ bad, may c) then ?pos else rw [if_neg hok]
        · rw [if_pos hok]
          have := R.markProduct_nonneg_of_cutoff hR.isCutoff C U W bad; unfold markProduct at this
          convert this
    rw [key V', key V]; apply congrArg ENNReal.ofReal
    refine Finset.prod_congr rfl fun c _ => ?_; by_cases hm : must c
    · rw [if_pos hm, if_pos hm, bondMark_eq_of_near hFr hR q hst hV (c := c) (Or.inl (hbz c hm))]
    · rw [if_neg hm, if_neg hm]
      if hy : may c then rw [if_pos hy, if_pos hy] else ?neg
      · rw [if_neg hy, if_neg hy]; refine bondMark_eq_of_near hFr hR q hst hV (c := c) ?_
        by_contra! hcon; exact hy (Or.inr ⟨hcon.1, hcon.2⟩)
  · push Not at hex
    have hz (U : TorusField n) : ∑ bad ∈ M.powerset,
        (if IsHullState R.params R.range W Yt ∧ coarseStateOf R C W Yt ω bad b = q then
          ENNReal.ofReal (markProduct R C U W bad) else 0) = 0 := by
      refine Finset.sum_eq_zero fun bad hbad => if_neg fun h => hex bad hbad h.1 h.2
    rw [hz V', hz V]
variable (hw : ConfigurationWeightMeasurable) (hR : R.IsWellPosed) (hn₀ : R.params.n₀ ≤ n)
  (q : CoarseState R n) (C : Finset (TorusSite n)) (U : TorusField n)
  (bad : Finset (TorusBond (n * R.params.side))) (Yt : Finset (TorusSite (n * R.params.side)))
  (b : BaseChoice R.params.side n) (p : TorusField (n * R.params.side) × (q.unlabelled Yt → R.labels.Ω))
def fill : TorusField (n * R.params.side) × (Yt → R.labels.Ω) := (q.fieldWithStoredLinks p.1, q.fillLabels Yt p.2)
theorem measurable_fill : Measurable (fill q Yt) :=
  (measurable_fieldWithStoredLinks q).prodMap (StateMeasurability.measurable_fillLabels q Yt)
def fillWeight : ENNReal :=
  if IsHullState R.params R.range (fill q Yt p).1 Yt ∧
      coarseStateOf R C (fill q Yt p).1 Yt (fill q Yt p).2 bad b = q then
    ENNReal.ofReal (stepWeight R C U (fill q Yt p).1 Yt (fill q Yt p).2 bad b) else 0
def fillMarks : ENNReal :=
  if IsHullState R.params R.range (fill q Yt p).1 Yt ∧
      coarseStateOf R C (fill q Yt p).1 Yt (fill q Yt p).2 bad b = q then
    ENNReal.ofReal (markProduct R C U (fill q Yt p).1 bad) else 0
theorem measurableSet_fill_eq :
    MeasurableSet {p : TorusField (n * R.params.side) × (q.unlabelled Yt → R.labels.Ω) |
      coarseStateOf R C (fill q Yt p).1 Yt (fill q Yt p).2 bad b = q} := by
  have : StandardBorelSpace (CoarseLabel R.labels.Ω R.params.side) := standardBorelSpace_coarseLabel
  exact CoarseMeasurability.measurableSet_coarseStateOf_eq C bad b Yt q.1 (ω := fun _ => q.2) measurable_const
    (measurable_fst.comp (measurable_fill q Yt)) (measurable_snd.comp (measurable_fill q Yt))
include hR
include hw hn₀ in
theorem measurable_fillWeight : Measurable (fillWeight q C U bad Yt b) := by
  have hmeas := @Measurable.ite _ _ _ _ _ _ _ (fun _ => Classical.propDecidable _) (measurableSet_fill_eq q C bad Yt b)
    ((hw R hR n hn₀ C U bad Yt b).comp (measurable_fill q Yt)) (measurable_const (a := (0 : ENNReal)))
  convert hmeas using 1; funext p
  by_cases h : coarseStateOf R C (fill q Yt p).1 Yt (fill q Yt p).2 bad b = q <;> simp [Function.comp, h, fillWeight, configurationWeight]
theorem measurable_fillMarks : Measurable (fillMarks q C U bad Yt b) := by
  have hfst := measurable_fst.comp (measurable_fill q Yt)
  exact Measurable.ite ((hfst (measurableSet_setOf_isHullState R.params R.range Yt)).inter
    (measurableSet_fill_eq q C bad Yt b))
    (((measurable_fixed_marks hR.isCutoff C U bad).comp hfst).ennreal_ofReal) measurable_const
end HullLocality
open HullLocality in
theorem coarseWeight_smooth (hA : AdmissionIffComponentTests) (hw : ConfigurationWeightMeasurable)
    (hFr : FrameLocality.FrameCoordLocal)
    (hC : KernelMassCumulantBound) (hK : BondKernelBorel) : coarseWeightSmoothStatement := by
  intro R hR hs hCd hx' hx n _ hB V Y ω hull hpos k c X hfar; let q : CoarseState R n := ⟨Y, ω⟩
  have hn₀ := hB.coarse_floor
  -- Integrate the labels once. Only the product of bond kernels can
  -- still depend on a new coarse field agreeing on the hull.
  let D (Yt : Finset (TorusSite (n * R.params.side)))
      (p : TorusField (n * R.params.side) × (q.unlabelled Yt → R.labels.Ω)) :=
    if IsHullState R.params R.range (fill q Yt p).1 Yt then
      R.labelWeight (n * R.params.side) (fill q Yt p).1 Yt (fill q Yt p).2 else 0
  let adm (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n) (W : TorusField
    (n * R.params.side)) := ∫⁻ ν : q.unlabelled Yt → R.labels.Ω, (∑ bad ∈ (markedBonds R (hotCoreSites R V)).powerset,
    fillMarks q (hotCoreSites R V) V bad Yt b (W, ν)) * ENNReal.ofReal (D Yt (W, ν)) ∂(Measure.pi fun _ => R.labels.μ)
  have hmeas (Yt b) : Measurable (adm Yt b) := by
    have hD : Measurable (D Yt) := (hR.hasExpansions.2.borel (n * R.params.side) hB.mul_side Yt).1.comp (measurable_fill q Yt)
    have hadm := Finset.measurable_fun_sum (markedBonds R (hotCoreSites R V)).powerset fun bad _ =>
      measurable_fillMarks hR q (hotCoreSites R V) V bad Yt b
    exact (hadm.mul hD.ennreal_ofReal).lintegral_prod_right'
  let J := Finset (TorusSite (n * R.params.side)) × BaseChoice R.params.side n; letI : MeasurableSpace J := ⊤
  haveI : DiscreteMeasurableSpace J := ⟨fun _ => trivial⟩
  let μ : Measure (TorusField (n * R.params.side) × J) := (fieldHaar (n * R.params.side)).prod Measure.count
  let Wf (ξ : TorusField (n * R.params.side) × J) :=
    readAtLevel (stepBlockFrame R.params.side n) 0 (q.fieldWithStoredLinks ξ.1)
  let bf (ξ : TorusField (n * R.params.side) × J) := ξ.2.2
  let ρ (ξ : TorusField (n * R.params.side) × J) :=
    adm ξ.2.1 (bf ξ) ξ.1 * ENNReal.ofReal (baseLaw (R := R) (q.fieldWithStoredLinks ξ.1) (bf ξ))
  have hρ : Measurable ρ := measurable_from_prod_countable_left fun j : J =>
    (hmeas j.1 j.2).mul (((CoarseMeasurability.measurable_baseLaw hK j.2).comp
      (measurable_fieldWithStoredLinks q)).ennreal_ofReal)
  have hk (V' : TorusField n) (c' : (stepBlockFrame R.params.side n).Cell × Fin 4) : Measurable fun ξ =>
      bondKernel R.params R.coupling (Wf ξ) (readAtLevel (stepBlockFrame R.params.side n) 1 V') (bf ξ) c' := by
    refine measurable_from_prod_countable_left fun j : J => ?_
    simpa only [Function.comp_def, fineLevelField, coarseLevelField] using!
      (hK.bond R.params R.coupling n j.2 c').comp
        ((measurable_fieldWithStoredLinks q).prodMk (measurable_const (a := V')))
  have hmass (V' : TorusField n) (h1 : hotCoreSites R V' = hotCoreSites R V)
      (h2 : ∀ c' : TorusBond n, (c'.1 ∈ q.1 ∨ c'.1 + unitStep n c'.2 ∈ q.1) → V' c'.1 c'.2 = V c'.1 c'.2) :
      coarseWeightExpansion R n V' Y ω = kernelMass R.params R.coupling μ ρ Wf bf V' := by
    have hrow : coarseWeightExpansion R n V' Y ω = (coarseStateMass R (hotCoreSites R V') V' q).toReal := by
      rw [coarseWeightExpansion, dif_neg (NeZero.ne n)]; rfl
    rw [hrow, h1]; unfold kernelMass; congr 1
    have hmK := Finset.measurable_fun_prod Finset.univ fun c' _ => hk V' c'
    unfold μ; rw [lintegral_prod_symm' _ ?_, lintegral_count, tsum_fintype, Fintype.sum_prod_type]
    swap
    · exact hρ.mul hmK.ennreal_ofReal
    dsimp only [ρ, Wf, bf, adm]
    have hG := fun bad Yt b => measurable_fillWeight hw hR hn₀ q (hotCoreSites R V) V' bad Yt b
    unfold coarseStateMass; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun Yt _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    change (∑ bad ∈ (markedBonds R (hotCoreSites R V)).powerset,
      ∫⁻ W, ∫⁻ ν : q.unlabelled Yt → R.labels.Ω, fillWeight q (hotCoreSites R V) V' bad Yt b (W, ν)
      ∂(Measure.pi fun _ => R.labels.μ) ∂(fieldHaar (n * R.params.side))) = _
    rw [← lintegral_finsetSum (f := fun bad W => ∫⁻ ν : q.unlabelled Yt → R.labels.Ω,
      fillWeight q (hotCoreSites R V) V' bad Yt b (W, ν) ∂(Measure.pi fun _ => R.labels.μ)) _
      fun bad _ => (hG bad Yt b).lintegral_prod_right']
    refine lintegral_congr fun W => ?_
    rw [← lintegral_finsetSum (f := fun bad ν => fillWeight q (hotCoreSites R V) V' bad Yt b (W, ν)) _
      fun bad _ => (hG bad Yt b).comp measurable_prodMk_left]
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ν => ?_
    have hagree := sum_markProduct_congr hA hFr hR hB q hull h2 (fill q Yt (W, ν)).1 Yt (fill q Yt (W, ν)).2 b
    unfold fillMarks; rw [← hagree, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun bad _ => ?_; unfold fillWeight; split_ifs with hp
    · unfold D; rw [if_pos hp.1]; simp only [fill, stepWeight]
      have hK0 := R.bondKernelProduct_nonneg V' (q.fieldWithStoredLinks W) b
      rw [ENNReal.ofReal_mul' (R.markProduct_nonneg_of_cutoff hR.isCutoff _ V' _ bad), ENNReal.ofReal_mul' hK0,
        ENNReal.ofReal_mul' (SmoothOffHull.baseLaw_nonneg_of_field (R := R) _ _)]
      ac_rfl
    · simp
  have hfit : R.params.Admissible := hR.admissible
  have hr1 : 1 ≤ R.nextRange := le_trans (by norm_num) hR.nextRange_ge
  have hr2 : 2 ≤ R.nextRange := le_trans (by norm_num) hR.nextRange_ge
  have hsub : torusHotSites R.params V ⊆ Y := fun z hz => hull.1 (subset_thickening_self _ _ hz)
  have hev := eventually_torusHotLumps_perturb_eq (r := R.nextRange) hfit hB.1 hr1 c X fun l z hz => hfar l z (hsub hz)
  have hoff (σ : Fin k → ℝ) (c' : TorusBond n) (hc' : (c'.1 ∈ q.1 ∨ c'.1 + unitStep n c'.2 ∈ q.1)) :
      perturb c X σ V c'.1 c'.2 = V c'.1 c'.2 := perturb_apply_of_ne c X σ V c' fun l hl => by
    rcases hc' with h1 | h1 <;> have h2 := hfar l _ h1
    · rw [hl, supDist_self] at h2; omega
    · suffices h3 : supDist (c l).1 (c'.1 + unitStep n c'.2) ≤ 1 by omega
      · rw [hl]; exact TorusFields.supDist_add_unitStep_le _ _
  have hEq : (fun σ : Fin k → ℝ => coarseWeightExpansion R n (perturb c X σ V) Y ω) =ᶠ[nhds 0]
      fun σ => kernelMass R.params R.coupling μ ρ Wf bf (perturb c X σ V) := by
    filter_upwards [hev] with σ hσ
    refine hmass _ ?_ (hoff σ); simp only [hotCoreSites, torusHotSites, hσ]
  obtain ⟨hsm, hbd⟩ := hC R.params R.coupling n _ μ ρ Wf bf V hs hρ hk
    ((hmass V rfl fun _ _ => rfl) ▸ hpos) k c X
  refine ⟨hsm.congr_of_eventuallyEq hEq, fun h1 h3 hX => ?_⟩; unfold mixedDeriv
  have he := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) (hEq.fun_comp Real.log) k).eq_of_nhds
  simp only [Function.comp_def] at he; rw [he]
  refine (hbd h1 h3 hX).trans (pow_le_pow_left₀ (by linarith) ?_ k)
  have ha : 1 ≤ R.params.coupling := hfit.a_ge
  calc 60 * (R.params.coupling * R.coupling) ≤ 60 * (R.params.coupling * (1.01 * R.nextCoupling)) := by gcongr
    _ ≤ 2 ^ 6 * (R.params.coupling + 1) * R.nextCoupling := by nlinarith [mul_pos (lt_of_lt_of_le one_pos ha) hx']
    _ ≤ R.params.derivBound * R.nextCoupling := by gcongr
open BlockAverages ColdStepAtMirrorFrames
open StepGas StepGas.ActivityMeasurable in
theorem allowedStatesMeasurable (hC : ChartCoordMeasurable) (hK : BondKernelBorel) : AllowedStatesMeasurable := by
  intro R hfit hrow hp n _ G i hG
  have hside : IsBlockTorusSide R.params (n * R.params.side) :=
    IsBlockTorusSide.of_coarse_floor (StepGas.GasGround.canonical_side_le hG)
  have hm := measurable_frame_single G i.1
  simp only [GasGround.IsAllowed, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · have hY (s : SupportState i.1) : (G.settingOf (GasFamily.single i.1 s)).support =
        G.sitesInsert GasFamily.empty i.1 := G.support_settingOf_insertClass (γ := GasFamily.empty) s
    simp only [hY]; exact hm (ClusterExpansionOfAStep.measurableSet_setOf_isHullState R.params _ _)
  · refine Finset.measurableSet_biInter _ fun X _ => ?_
    exact (measurable_cluster_single G hrow hside i.1 X) (measurableSet_singleton (0 : ℝ)).compl
  · refine Finset.measurableSet_biInter _ fun b _ => MeasurableSet.iInter fun _ => ?_
    exact ((ChartMarkMeasurability.measurable_bondMark_fixed hp hC G.coarse b).comp hm) (measurableSet_singleton (0 : ℝ)).compl
  · refine Finset.measurableSet_biInter _ fun y _ => ?_
    exact (measurable_base_single G hK i.1 y) (measurableSet_singleton (0 : ℝ)).compl
open Set LumpContours
theorem configurationWeight_measurable_of_cutoff (hK : BondKernelBorel) (hrow : R.HasExpansions)
    (hcut : IsCutoff R.ballRadius R.barrierFn) (hside : IsBlockTorusSide R.params (n * R.params.side))
    (C : Finset (TorusSite n)) (V : TorusField n) (bad : Finset (TorusBond (n * R.params.side)))
    (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n) : Measurable fun p : TorusField
    (n * R.params.side) × (Yt → R.labels.Ω) => configurationWeight R C V bad Yt b p.1 p.2 := by
  have hmk : Measurable fun p : TorusField (n * R.params.side) × (Yt → R.labels.Ω) => markProduct R C V p.1 bad :=
    (HullLocality.measurable_fixed_marks hcut C V bad).comp measurable_fst
  have h := CoarseMeasurability.measurable_stepWeight_on_hull hK hrow hside Yt b
    (v := fun _ => V) measurable_const (W := Prod.fst) measurable_fst (l := Prod.snd) measurable_snd hmk
  convert ENNReal.measurable_ofReal.comp h using 1
  funext p
  by_cases hh : IsHullState R.params R.range p.1 Yt <;> simp [configurationWeight, stepWeight, Function.comp_def, hh]
theorem configurationWeight_measurable (hK : BondKernelBorel) : ConfigurationWeightMeasurable := fun R hR n _ hn =>
    configurationWeight_measurable_of_cutoff hK hR.hasExpansions hR.isCutoff (IsBlockTorusSide.of_coarse_floor hn)
namespace DeepCutoff
theorem isNearIndex_mono {L k m : ℕ} {q : NearBondIndex} (hq : IsNearIndex L k q) (h : k ≤ m) : IsNearIndex L m q :=
  ⟨fun i => (hq.1 i).trans (by exact_mod_cast h), hq.2⟩
end DeepCutoff
end ClusterExpansionOfAStep
open BlockAverages BlockOffsets
namespace SettingShifts
open LumpContours ColdStepAtMirrorFrames
variable {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n']
theorem fineSite_add_siteOfInt (L : ℕ) [NeZero L] (Z : TorusSite n) (h h₂ o : Fin 4 → ℤ) :
    fineSite L (Z + siteOfInt h) h₂ o = fineSite L Z (h + h₂) o := by
  rw [ClusterExpansionOfAStep.BlockCosts.fineSite_shift _ h₂,
    ClusterExpansionOfAStep.BlockCosts.fineSite_shift Z (h + h₂), BlockOffsets.siteOfInt_add, add_assoc]
theorem nearBond_add_siteOfInt (L : ℕ) [NeZero L] (Z : TorusSite n) (h h₂ o : Fin 4 → ℤ) (i : Fin 4) :
    nearBond L (Z + siteOfInt h) (h₂, o, i) = nearBond L Z (h + h₂, o, i) := by
  simp only [nearBond, fineSite_add_siteOfInt]
theorem offsetInBox_add {m j : ℕ} {h h₂ : Fin 4 → ℤ} (hh : ∀ l, |h l| + j ≤ m) (h2 : OffsetInBox j h₂) :
    OffsetInBox m (h + h₂) := fun l =>
  (abs_add_le (h l) (h₂ l)).trans ((add_le_add le_rfl (h2 l)).trans (hh l))
theorem settingsAgreeNear_shift {s : ChartSetting R n} {s' : ChartSetting R n'} {Y : TorusSite n}
    {Y' : TorusSite n'} {m j : ℕ} {h : Fin 4 → ℤ} (hag : SettingsAgreeNear s s' Y Y' m)
    (hh : ∀ l, |h l| + j ≤ m) : SettingsAgreeNear s s' (Y + siteOfInt h) (Y' + siteOfInt h) j := by
  have hjm : j ≤ m := by exact_mod_cast (le_add_of_nonneg_left (abs_nonneg (h 0))).trans (hh 0)
  refine ⟨⟨by have := hag.lt_extent; omega, by have := hag.lt_extent'; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro b hb
    have hb2 : OffsetInBox m ((h + b.1) + Pi.single b.2 1) := by rw [add_assoc]; exact offsetInBox_add hh hb.2
    have := hag.coarse_agree (h + b.1, b.2) ⟨offsetInBox_add hh hb.1, hb2⟩
    simpa only [bondFrom, BlockOffsets.siteOfInt_add, add_assoc] using this
  · rintro ⟨h₂, o, i⟩ hq; rw [nearBond_add_siteOfInt, nearBond_add_siteOfInt]
    exact hag.free_iff _ ⟨offsetInBox_add hh hq.1, hq.2⟩
  · rintro ⟨h₂, o, i⟩ hq hf; rw [nearBond_add_siteOfInt] at hf
    have := hag.fine_eq (h + h₂, o, i) ⟨offsetInBox_add hh hq.1, hq.2⟩ hf
    simpa only [nearBond, fineSite_add_siteOfInt] using this
  · intro h₂ o hb ho; rw [fineSite_add_siteOfInt, fineSite_add_siteOfInt]
    exact hag.support_iff _ o (offsetInBox_add hh hb) ho
  · intro h₂ o hz hz' hb ho; have e := fineSite_add_siteOfInt R.params.side Y h h₂ o
    have e' := fineSite_add_siteOfInt R.params.side Y' h h₂ o
    have h1 : fineSite R.params.side Y (h + h₂) o ∈ s.support := e ▸ hz
    have h2 : fineSite R.params.side Y' (h + h₂) o ∈ s'.support := e' ▸ hz'
    have := hag.labelling_eq _ o h1 h2 (offsetInBox_add hh hb) ho
    have c1 : s.labelling ⟨_, hz⟩ = s.labelling ⟨_, h1⟩ := by congr 2
    have c2 : s'.labelling ⟨_, hz'⟩ = s'.labelling ⟨_, h2⟩ := by congr 2
    rw [c1, c2, this]
  · intro h₂ hb; obtain ⟨o, ho, a, b⟩ := hag.bases_match _ (offsetInBox_add hh hb)
    refine ⟨o, ho, ?_, ?_⟩ <;> rwa [fineSite_add_siteOfInt, add_assoc, ← BlockOffsets.siteOfInt_add]
  · rintro ⟨h₂, o, i⟩ hq hf; rw [nearBond_add_siteOfInt] at hf
    rw [nearBond_add_siteOfInt, nearBond_add_siteOfInt]; exact hag.frame_eq _ ⟨offsetInBox_add hh hq.1, hq.2⟩ hf
theorem coordsByIndex_congr (s : ChartSetting R n) {Y Z : TorusSite n} (η : FreeCoords s.free)
    {q q₂ : NearBondIndex} (h : nearBond R.params.side Y q = nearBond R.params.side Z q₂) :
    s.coordsByIndex Y η q = s.coordsByIndex Z η q₂ := by simp only [ChartSetting.coordsByIndex, h]
theorem coordsAgreeNear_shift {s : ChartSetting R n} {s' : ChartSetting R n'} {Y : TorusSite n}
    {Y' : TorusSite n'} {k j : ℕ} {h : Fin 4 → ℤ} {η : FreeCoords s.free} {η' : FreeCoords s'.free}
    (hn : CoordsAgreeNear s s' Y Y' k η η') (hh : ∀ l, |h l| + j ≤ k) :
    CoordsAgreeNear s s' (Y + siteOfInt h) (Y' + siteOfInt h) j η η' := by
  rintro ⟨h₂, o, i⟩ hq
  rw [coordsByIndex_congr s η (nearBond_add_siteOfInt R.params.side Y h h₂ o i),
    coordsByIndex_congr s' η' (nearBond_add_siteOfInt R.params.side Y' h h₂ o i)]
  exact hn _ ⟨offsetInBox_add hh hq.1, hq.2⟩
theorem fineSite_unique {L N : ℕ} [NeZero L] (hodd : Odd L) (Z : TorusSite n) (hn : 2 * N + 2 < n)
    {a a' o o' : Fin 4 → ℤ} (ha : OffsetInBox N a) (ha' : OffsetInBox N a') (ho : o ∈ centredCube L)
    (ho' : o' ∈ centredCube L) (e : fineSite L Z a o = fineSite L Z a' o') : a = a' ∧ o = o' := by
  have he := congrArg (parentBlock L) e
  rw [parentBlock_fineSite hodd Z a o ho, parentBlock_fineSite hodd Z a' o' ho'] at he
  have h := offset_eq_of_box_lifts hn ha ha' he
  subst a'; exact ⟨rfl, fineSite_injective Z a hodd ho ho' e⟩
theorem eq_of_nearBond_eq (hodd : Odd R.params.side) {Y : TorusSite n} {k : ℕ} {q q₂ : NearBondIndex}
    (hk : 2 * k + 2 < n) (a : IsNearIndex R.params.side k q) (b : IsNearIndex R.params.side k q₂)
    (e : nearBond R.params.side Y q = nearBond R.params.side Y q₂) : q = q₂ := by
  obtain ⟨h, o, i⟩ := q
  obtain ⟨h₂, o₂, i₂⟩ := q₂
  obtain ⟨eh, eo⟩ := fineSite_unique hodd Y hk a.1 b.1 a.2 b.2 (congrArg Prod.fst e)
  have hi := congrArg Prod.snd e
  exact Prod.ext eh (Prod.ext eo hi)
theorem coordsAgreeNear_update (hodd : Odd R.params.side) {s : ChartSetting R n} {s' : ChartSetting R n'}
    {Y : TorusSite n} {Y' : TorusSite n'} {k : ℕ} {η : FreeCoords s.free} {η' : FreeCoords s'.free}
    {q₀ : NearBondIndex} {hb : nearBond R.params.side Y q₀ ∈ s.free} {hb' : nearBond R.params.side Y' q₀ ∈ s'.free}
    (hk : 2 * k + 2 < n) (hk' : 2 * k + 2 < n') (hfree : ∀ q, IsNearIndex R.params.side k q →
      (nearBond R.params.side Y q ∈ s.free ↔ nearBond R.params.side Y' q ∈ s'.free))
    (hn : CoordsAgreeNear s s' Y Y' k η η') (h0 : IsNearIndex R.params.side k q₀) (v : EuclideanSpace ℝ (Fin 3)) :
    CoordsAgreeNear s s' Y Y' k (Function.update η ⟨_, hb⟩ v) (Function.update η' ⟨_, hb'⟩ v) := by
  refine CoordsAgreeNear.of_free hfree fun q hq hf hf' => ?_
  by_cases h : q = q₀
  · subst q; rw [Function.update_self, Function.update_self]
  · have ne {N : ℕ} [NeZero N] (Z : TorusSite N) (hN : 2 * k + 2 < N) : nearBond R.params.side Z q ≠
      nearBond R.params.side Z q₀ := fun e => h (eq_of_nearBond_eq hodd hN hq h0 e)
    rw [Function.update_of_ne (fun e => ne Y hk (congrArg Subtype.val e)),
      Function.update_of_ne (fun e => ne Y' hk' (congrArg Subtype.val e))]
    exact hn.eq_of_free hq hf hf'
theorem settingsAgreeNear_refl (s : ChartSetting R n) (hs : s.IsAdmissible) (Z : TorusSite n) (j : ℕ)
    (hj : 2 * j + 2 < n) : SettingsAgreeNear s s Z Z j := by
  refine ⟨⟨hj, hj, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => rfl, fun h _ => ?_⟩, fun _ _ _ => rfl⟩
  obtain ⟨o, ho, e⟩ := TorusContours.exists_centredCube_of_isBaseChoice (F := stepBlockFrame R.params.side n)
    (NeZero.pos R.params.side) hs.isBaseChoice (torusSiteInFrame (stepBlockFrame R.params.side n) 1 (Z + siteOfInt h))
  refine ⟨o, ho, ?_, ?_⟩ <;> erw [e, ClusterExpansionOfAStep.BlockCosts.toTorusSite_siteAtOffset]
theorem inBalls_update (s : ChartSetting R n) {η : FreeCoords s.free} (hη : s.InBalls η) (b : s.free)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : coordNorm v ≤ R.ballRadius) : s.InBalls (Function.update η b v) := fun b' => by
  rcases (open Classical in Decidable.em (b' = b)) with rfl | h
  · simpa using hv
  · simpa only [Function.update_of_ne h] using hη b'
end SettingShifts
namespace BoxAgreement
open StepGas BlockTrees TopLevelSites SettingShifts BlockZones
section EvaluationMaps
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem mem_settingOf_support_iff (G : GasGround R n) (γ : GasFamily R n) (z : TorusSite (n * R.params.side)) :
    z ∈ (G.settingOf γ).support ↔ (G.state.labelAt z).isRight = true ∨ z ∈ γ.sites := by
  show z ∈ G.recordedSites ∪ γ.sites ↔ _; unfold GasGround.recordedSites; simp
theorem settingOf_labelling_of_mem_sites (G : GasGround R n) (γ : GasFamily R n) {z : TorusSite (n * R.params.side)}
    (hz : z ∈ (G.settingOf γ).support) (hs : z ∈ γ.sites) : (G.settingOf γ).labelling ⟨z, hz⟩ = γ.labelAt hs := by
  show dite (z ∈ γ.sites) _ _ = _; rw [dif_pos hs]
theorem labelAt_eq_settingOf_labelling (G : GasGround R n) (γ : GasFamily R n)
    {z : TorusSite (n * R.params.side)} (hz : z ∈ (G.settingOf γ).support)
    (hs : z ∉ γ.sites) : G.state.labelAt z = Sum.inr ((G.settingOf γ).labelling ⟨z, hz⟩) := by
  show G.state.labelAt z = Sum.inr (dite (z ∈ γ.sites) _ _)
  rw [dif_neg hs]; exact (Sum.inr_getRight _ _).symm
theorem settingOf_fine_of_not_mem_free (G : GasGround R n) (γ : GasFamily R n)
    {b : TorusBond (n * R.params.side)} (hb : b ∉ (G.settingOf γ).free) :
    (G.settingOf γ).fine b.1 b.2 = match γ.fieldAt b with
      | Sum.inr g => g
      | Sum.inl _ => G.state.fieldWithStoredLinks (trivialField _) b.1 b.2 :=
  field_of_not_mem_free (s := G.settingWithFamily γ) (η := 0) hb
theorem toTorusSite_baseCell {L : ℕ} (y : TorusSite n) : toTorusSite n
    (torusSiteInFrame (stepBlockFrame L n) 1 y) = y := toTorusSite_torusSiteInFrame stepBlockFrame_period_one y
theorem settingOf_bases_torusSiteInFrame (G : GasGround R n) (γ : GasFamily R n) (y : TorusSite n) :
    (G.settingOf γ).bases (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) = match γ.baseAt y with
      | Sum.inr o => frameBlockSite R.params.side n y o
      | Sum.inl _ => G.groundBases (torusSiteInFrame (stepBlockFrame R.params.side n) 1 y) := by
  simp only [GasGround.settingOf, GasGround.settingWithFamily, toTorusSite_baseCell]
  cases γ.baseAt y <;> rfl
end EvaluationMaps
theorem siteOffset_fineSite {L n : ℕ} [NeZero L] [NeZero n] (Y : TorusSite n) (h o : Fin 4 → ℤ) : siteOffset
    (fineSite L Y h o : TorusSite (n * L)) = fun i => Fin.ofNat L (((o i + ((L : ℤ) - 1) / 2) % (L : ℤ)).toNat) := by
  rw [fineSite, CongruentBoxes.siteOffset_siteOfInt]
  funext i; simp only [CongruentBoxes.offsetInBlock]
  rw [add_assoc, add_comm ((L : ℤ) * _), Int.add_mul_emod_self_left]
-- Two Grounds
variable {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n']
theorem fineSite_mem_chartBonds_iff (hodd : Odd R.params.side) (hn : 2 ≤ n) (hn' : 2 ≤ n') (Y : TorusSite n)
    (Y' : TorusSite n') (h o : Fin 4 → ℤ) (ho : o ∈ centredCube R.params.side) (i : Fin 4) :
    ((fineSite R.params.side Y h o, i) : TorusBond (n * R.params.side)) ∈ chartBonds R.params.side n ↔
      ((fineSite R.params.side Y' h o, i) : TorusBond (n' * R.params.side)) ∈ chartBonds R.params.side n' := by
  rw [CongruentAdmission.mem_chartBonds_iff hodd hn,
    CongruentAdmission.mem_chartBonds_iff hodd hn', siteOffset_fineSite, siteOffset_fineSite]
theorem toTorusSite_frameBlockSite {L : ℕ} [NeZero L] (Y : TorusSite n) (h : Fin 4 → ℤ) (o : BlockOffset L) :
    toTorusSite (n * L) (frameBlockSite L n (Y + siteOfInt h) o) =
      fineSite L Y h (CongruentBoxes.refinedOffset L 0 o) := by
  rw [frameBlockSite, CoarseFactorLocality.torusSiteInFrame_blockSite_eq]
  exact ClusterExpansionOfAStep.BlockCosts.toTorusSite_siteAtOffset Y h _
theorem toTorusSite_cellCentre (Y : TorusSite n) (h : Fin 4 → ℤ) :
    toTorusSite (n * R.params.side) (cellCentre (F := stepBlockFrame R.params.side n) 0
      (torusSiteInFrame (stepBlockFrame R.params.side n) 1 (Y + siteOfInt h))) = fineSite R.params.side Y h 0 :=
  ClusterExpansionOfAStep.BlockCosts.cellCentreOnTorus_eq_fineSite (L := R.params.side) Y h
section
variable {G : GasGround R n} {G' : GasGround R n'} {Y : TorusSite n} {Y' : TorusSite n'} {m : ℕ}
theorem labelAt_eq_near (hodd : Odd R.params.side) (hag : GroundsAgreeNear G G' Y Y' m)
    {h o : Fin 4 → ℤ} (hh : OffsetInBox m h) (ho : o ∈ centredCube R.params.side) :
    G.state.labelAt (fineSite R.params.side Y h o) = G'.state.labelAt (fineSite R.params.side Y' h o) := by
  unfold CoarseState.labelAt
  rw [parentBlock_fineSite hodd Y h o ho, parentBlock_fineSite hodd Y' h o ho,
    hag.marking_eq h hh, siteOffset_fineSite, siteOffset_fineSite]
theorem markedBonds_iff_near (hodd : Odd R.params.side) (hn : 2 ≤ n) (hn' : 2 ≤ n')
    (hag : GroundsAgreeNear G G' Y Y' m) {q : NearBondIndex} (hq : IsNearIndex R.params.side m q) :
    nearBond R.params.side Y q ∈ markedBonds R G.cut ↔ nearBond R.params.side Y' q ∈ markedBonds R G'.cut := by
  obtain ⟨h, o, i⟩ := q; simp only [nearBond, markedBonds, Finset.mem_filter]
  rw [fineSite_mem_chartBonds_iff hodd hn hn' Y Y' h o hq.2 i,
    parentBlock_fineSite hodd Y h o hq.2, parentBlock_fineSite hodd Y' h o hq.2, hag.cut_iff h hq.1]
theorem freeBonds_iff_near (hodd : Odd R.params.side) (hn : 2 ≤ n) (hn' : 2 ≤ n')
    (hag : GroundsAgreeNear G G' Y Y' m) {q : NearBondIndex} (hq : IsNearIndex R.params.side m q) :
    nearBond R.params.side Y q ∈ G.freeBonds ↔ nearBond R.params.side Y' q ∈ G'.freeBonds := by
  simp only [GasGround.freeBonds, Finset.mem_filter]
  refine and_congr (markedBonds_iff_near hodd hn hn' hag hq) (not_congr ?_)
  obtain ⟨h, o, i⟩ := q; simp only [GasGround.IsRecorded, nearBond]
  rw [parentBlock_fineSite hodd Y h o hq.2, parentBlock_fineSite hodd Y' h o hq.2,
    hag.marking_eq h hq.1, siteOffset_fineSite, siteOffset_fineSite]
end
structure FamiliesMatchNear (γ : GasFamily R n) (γ' : GasFamily R n') (Y : TorusSite n) (Y' : TorusSite n')
    (m : ℕ) : Prop where
  fieldAt_eq : ∀ q, IsNearIndex R.params.side m q →
    γ.fieldAt (nearBond R.params.side Y q) = γ'.fieldAt (nearBond R.params.side Y' q)
  mem_sites_iff : ∀ h o, OffsetInBox m h → o ∈ centredCube R.params.side →
    (fineSite R.params.side Y h o ∈ γ.sites ↔ fineSite R.params.side Y' h o ∈ γ'.sites)
  labelAt_eq : ∀ h o (hz : fineSite R.params.side Y h o ∈ γ.sites) (hz' : fineSite R.params.side Y' h o ∈ γ'.sites),
    OffsetInBox m h → o ∈ centredCube R.params.side → γ.labelAt hz = γ'.labelAt hz'
  baseAt_eq : ∀ h, OffsetInBox m h → γ.baseAt (Y + siteOfInt h) = γ'.baseAt (Y' + siteOfInt h)
theorem settingsAgreeAwayFromFrames_of_match {G : GasGround R n} {G' : GasGround R n'} {γ : GasFamily R n}
    {γ' : GasFamily R n'} {Y : TorusSite n} {Y' : TorusSite n'} {m : ℕ} (hodd : Odd R.params.side) (hn : 2 ≤ n)
    (hn' : 2 ≤ n') (hag : GroundsAgreeNear G G' Y Y' m) (M : FamiliesMatchNear γ γ' Y Y' m) :
    SettingsAgreeAwayFromFrames (G.settingOf γ) (G'.settingOf γ') Y Y' m := by
  have hfree : ∀ (q : NearBondIndex), IsNearIndex R.params.side m q →
      (nearBond R.params.side Y q ∈ (G.settingOf γ).free ↔
        nearBond R.params.side Y' q ∈ (G'.settingOf γ').free) := fun q hq => by
    simp only [GasGround.settingOf, GasGround.settingWithFamily, Finset.mem_filter]
    rw [freeBonds_iff_near hodd hn hn' hag hq, M.fieldAt_eq q hq]
  refine ⟨hag.lt_extent, hag.lt_extent', hag.coarse_agree, hfree, ?_, fun h o hh ho => ?_, ?_, ?_⟩
  · rintro ⟨h, o, i⟩ ⟨hh, ho⟩ hf
    have hf' : nearBond R.params.side Y' (h, o, i) ∉ (G'.settingOf γ').free := fun h' => hf ((hfree _ ⟨hh, ho⟩).mpr h')
    have e1 := settingOf_fine_of_not_mem_free G γ hf
    show (G.settingOf γ).fine (nearBond R.params.side Y (h, o, i)).1 (nearBond R.params.side Y (h, o, i)).2 =
      (G'.settingOf γ').fine (nearBond R.params.side Y' (h, o, i)).1 (nearBond R.params.side Y' (h, o, i)).2
    rw [e1, settingOf_fine_of_not_mem_free G' γ' hf', M.fieldAt_eq _ ⟨hh, ho⟩]
    cases γ'.fieldAt (nearBond R.params.side Y' (h, o, i)) with
    | inr g => rfl
    | inl u =>
      show G.state.fieldWithStoredLinks (trivialField _) (fineSite R.params.side Y h o) i =
        G'.state.fieldWithStoredLinks (trivialField _) (fineSite R.params.side Y' h o) i
      unfold CoarseState.fieldWithStoredLinks
      have hplace : siteOffset (fineSite R.params.side Y h o) = siteOffset (fineSite R.params.side Y' h o) := by
        rw [siteOffset_fineSite, siteOffset_fineSite]
      rw [parentBlock_fineSite hodd Y h o ho, parentBlock_fineSite hodd Y' h o ho, ← hag.marking_eq h hh, hplace]
      cases G.state.markAt (Y + siteOfInt h) with
      | none => rfl
      | some s =>
        cases s.linkValue (siteOffset (fineSite R.params.side Y' h o), i) <;> rfl
  · rw [mem_settingOf_support_iff, mem_settingOf_support_iff, labelAt_eq_near hodd hag hh ho, M.mem_sites_iff h o hh ho]
  · intro h o hz hz' hh ho; by_cases hs : fineSite R.params.side Y h o ∈ γ.sites
    · have hs' := (M.mem_sites_iff h o hh ho).mp hs
      rw [settingOf_labelling_of_mem_sites G γ hz hs, settingOf_labelling_of_mem_sites G' γ' hz' hs',
        M.labelAt_eq h o hs hs' hh ho]
    · have hs' : fineSite R.params.side Y' h o ∉ γ'.sites := fun c => hs ((M.mem_sites_iff h o hh ho).mpr c)
      have e1 := labelAt_eq_settingOf_labelling G γ hz hs
      rw [labelAt_eq_near hodd hag hh ho, (labelAt_eq_settingOf_labelling G' γ' hz' hs')] at e1
      exact (Sum.inr.inj e1).symm
  · intro h hh; have hst := hag.marking_eq h hh
    rw [settingOf_bases_torusSiteInFrame, settingOf_bases_torusSiteInFrame, ← M.baseAt_eq h hh]
    cases hb : γ.baseAt (Y + siteOfInt h) with
    | inr o₀ =>
      exact ⟨_, CongruentAdmission.refinedOffset_mem_centredCube hodd o₀,
        toTorusSite_frameBlockSite Y h o₀, toTorusSite_frameBlockSite Y' h o₀⟩
    | inl u =>
      cases hs : G.state.markAt (Y + siteOfInt h) with
      | none =>
        have hs' : G'.state.markAt (Y' + siteOfInt h) = none := by rw [← hst, hs]
        have h0 : (0 : Fin 4 → ℤ) ∈ centredCube R.params.side :=
          YangMills.Construction.BlockAverages.centredCube_origin (Nat.pos_of_ne_zero (NeZero.ne _))
        refine ⟨0, h0, ?_, ?_⟩ <;> unfold GasGround.groundBases
        · simp only [toTorusSite_baseCell, hs]; exact toTorusSite_cellCentre Y h
        · simp only [toTorusSite_baseCell, hs']; exact toTorusSite_cellCentre Y' h
      | some s =>
        have hs' : G'.state.markAt (Y' + siteOfInt h) = some s := by rw [← hst, hs]
        refine ⟨_, CongruentAdmission.refinedOffset_mem_centredCube hodd s.basePoint, ?_, ?_⟩
        · simpa only [GasGround.groundBases, toTorusSite_baseCell, hs] using toTorusSite_frameBlockSite Y h s.basePoint
        · simpa only [GasGround.groundBases, toTorusSite_baseCell, hs'] using toTorusSite_frameBlockSite Y' h s.basePoint
end BoxAgreement
end YangMills.Construction
end
namespace YangMills.Construction.TorusFieldLocality
open TorusFields TorusLumps StepSettings StepCosts BlockAverages LumpContours StepMarks
  BlockOffsets CongruentBoxes CongruentAdmission TopLevelSites BlockZones SettingShifts TorusBalls FrameLocality
theorem mem_thickening_hotSites_iff_agree (ℓ : StepParameters) (hfit : ℓ.Admissible) {n : ℕ} [NeZero n] (hLn : ℓ.side ∣ n)
    {W W' : TorusField n} {r : ℕ} {z : TorusSite n}
    (h : ∀ c : TorusBond n, TorusFields.supDist c.1 z ≤ r + 2 ^ 15 + 3 + ℓ.side →
      TorusFields.supDist (c.1 + TorusFields.unitStep n c.2) z ≤ r + 2 ^ 15 + 3 + ℓ.side → W c.1 c.2 = W' c.1 c.2) :
    z ∈ thickening r (torusHotSites ℓ W) ↔ z ∈ thickening r (torusHotSites ℓ W') := by
  have forward {V V' : TorusField n} (hV : ∀ c : TorusBond n, TorusFields.supDist c.1 z ≤ r + 2 ^ 15 + 3 + ℓ.side →
        TorusFields.supDist (c.1 + TorusFields.unitStep n c.2) z ≤ r + 2 ^ 15 + 3 + ℓ.side → V c.1 c.2 = V' c.1 c.2)
      (hz : z ∈ thickening r (torusHotSites ℓ V)) : z ∈ thickening r (torusHotSites ℓ V') := by
    obtain ⟨x, hx, hxz⟩ := (mem_thickening _ _ _).1 hz
    obtain ⟨l, hl, hxl⟩ := mem_torusHotSites_iff.mp hx
    obtain ⟨a, μ, ν, hμν, hcur, w, hw, rfl⟩ := (mem_torusHotLumps_iff ℓ hfit hLn _ _).mp hl
    have hwx := supDist_lt_of_mem_torusHotLumps hfit hLn hl (mem_torusLumpOf_self w) hxl
    have hv (u : TorusSite n) (hu : u ∈ plaquetteVertices a μ ν) :
        TorusFields.supDist u z ≤ r + 2 ^ 15 + 3 + ℓ.side := by
      have hwu := TorusLumps.supDist_le_four_of_mem_plaquetteVertices (a, μ, ν) hu hw
      have h2 := TorusFields.supDist_triangle u w x
      have h3 := TorusFields.supDist_triangle_right u x z; omega
    have e : TorusFields.curvature V a μ ν = TorusFields.curvature V' a μ ν := TorusFields.curvature_eq_on_vertices
      (P := fun u => TorusFields.supDist u z ≤ r + 2 ^ 15 + 3 + ℓ.side) (fun u i => hV (u, i)) hv
    rw [e] at hcur
    exact (mem_thickening _ _ _).2 ⟨x, mem_torusHotSites_iff.mpr ⟨_,
      (mem_torusHotLumps_iff ℓ hfit hLn _ _).mpr ⟨a, μ, ν, hμν, hcur, w, hw, rfl⟩, hxl⟩, hxz⟩
  exact ⟨forward h, forward fun c hs ht => (h c hs ht).symm⟩

end YangMills.Construction.TorusFieldLocality
