import YangMills.Response.Frames.HaarMeasureInLogarithmicCoordinatesProof
noncomputable section
open scoped Quaternion
open MeasureTheory Measure
namespace YangMills.Construction.ClusterExpansionOfAStep
open BlockAverages TorusFields TorusLumps StepSettings StepCosts ColdStepAtMirrorFrames
open HaarLogCoords (expLog measurable_expLog haarUnit_eq_map)
open BlockActivityMeasurability (measurable_haarLogDensity)
namespace FreeChart
open BlockTrees
open scoped Classical
abbrev ImCoords : Type := EuclideanSpace ℝ (Fin 3)
-- Haar
def haarOnCoords : Measure ImCoords := volume.withDensity fun v => ENNReal.ofReal (haarLogDensity v)
theorem haarOnCoords_probability : IsProbabilityMeasure haarOnCoords := by
  have hm : haarOnCoords.map expLog = haarUnit := haarUnit_eq_map.symm
  haveI : IsProbabilityMeasure (haarOnCoords.map expLog) := by rw [hm]; infer_instance
  exact Measure.isProbabilityMeasure_of_map measurable_expLog.aemeasurable
theorem ae_mem_piBall : ∀ᵐ v ∂haarOnCoords, ‖v‖ < Real.pi := by
  have hm : Measurable fun v : ImCoords => ENNReal.ofReal (haarLogDensity v) :=
    ENNReal.measurable_ofReal.comp measurable_haarLogDensity
  unfold haarOnCoords; rw [ae_withDensity_iff hm]
  filter_upwards with v hv
  by_contra h; exact hv (by simp [haarLogDensity, h])
theorem pi_haarOnCoords {ι : Type} [Fintype ι] : Measure.pi (fun _ : ι => haarOnCoords) =
      (volume : Measure (ι → ImCoords)).withDensity fun v => ∏ b, ENNReal.ofReal (haarLogDensity (v b)) := by
  haveI : IsFiniteMeasure ((volume : Measure ImCoords).withDensity
      fun v => ENNReal.ofReal (haarLogDensity v)) := by
    haveI := haarOnCoords_probability
    exact inferInstanceAs (IsFiniteMeasure haarOnCoords)
  exact FiniteProductMeasures.pi_withDensity_eq (X := fun _ : ι => ImCoords) (fun _ => volume)
    (fun _ v => ENNReal.ofReal (haarLogDensity v)) (fun _ => ENNReal.measurable_ofReal.comp measurable_haarLogDensity)
-- Chart
variable {R : StepSetup} {n : ℕ} [NeZero n] (s : ChartSetting R n) (A : Finset (TorusSite n))
def glueField (t : TorusField (n * R.params.side)) (g : s.free → UnitQuaternion) : TorusField (n * R.params.side) :=
  fun x i => if h : (x, i) ∈ s.free then g ⟨(x, i), h⟩ else t x i
def treeGauge (t : TorusField (n * R.params.side)) (x : TorusSite (n * R.params.side)) : UnitQuaternion :=
  blockGauge R.params.side (s.glueOver A t) x
def freeValue (t : TorusField (n * R.params.side)) (b : s.free) (u : UnitQuaternion) : UnitQuaternion :=
  (treeGauge s A t b.1.1)⁻¹ * (if IsCrossingBond (F := stepBlockFrame R.params.side n)
        (torusSiteInFrame (stepBlockFrame R.params.side n) 0 b.1.1, b.1.2)
      then u * s.coarse (parentBlock R.params.side b.1.1) b.1.2 else u) *
    treeGauge s A t (b.1.1 + TorusFields.unitStep (n * R.params.side) b.1.2)
def chartField (t : TorusField (n * R.params.side)) (v : s.free → ImCoords) : TorusField (n * R.params.side) :=
  glueField s t fun b => freeValue s A t b (expLog (v b))
def chartOffset (v : s.free → ImCoords) : FreeCoords s.free := fun b => (v b : ImCoords) - toCoords (s.frame b.1)
variable {s A}
theorem blockGauge_glueOver_glueField (hs : s.IsChartCover A) (hL : Odd R.params.side) (hn : 2 ≤ n)
    (t : TorusField (n * R.params.side)) (g : s.free → UnitQuaternion) (x : TorusSite (n * R.params.side)) :
    blockGauge R.params.side (s.glueOver A (glueField s t g)) x = treeGauge s A t x := by
  apply blockGauge_congr hL hn; intro z i _ ht
  simp [ChartSetting.glueOver, glueField, BlockZones.not_mem_free_of_isAxialTreeBond hs.subset_chart ht]
theorem glueOver_chartField_free (t : TorusField (n * R.params.side)) (v : s.free → ImCoords) (b : s.free) :
    s.glueOver A (chartField s A t v) b.1.1 b.1.2 = freeValue s A t b (expLog (v b)) := by
  simp [ChartSetting.glueOver, chartField, glueField, (b.2 : (b.1.1, b.1.2) ∈ s.free)]
theorem exists_gauge_glueOver_chartField (hs : s.IsChartCover A) (hL : Odd R.params.side) (hn : 2 ≤ n)
    (t : TorusField (n * R.params.side)) (v : s.free → ImCoords) : ∃ g, IsBlockGauge R.params.side A g ∧
      _root_.YangMills.Construction.TorusFields.gaugeTransform g (s.glueOver A (chartField s A t v)) = s.field (chartOffset s v) := by
  set Wo := s.glueOver A (chartField s A t v) with hWo
  have htau (x) : blockGauge R.params.side Wo x = treeGauge s A t x := blockGauge_glueOver_glueField hs hL hn t _ x
  have hoff (y) (hy : parentBlock R.params.side y ∉ A) :
      blockGauge R.params.side Wo y = blockGauge R.params.side s.fine y := by
    apply blockGauge_congr hL hn; intro z i hb ht
    have hnf := BlockZones.not_mem_free_of_isAxialTreeBond hs.subset_chart ht
    simp [hWo, ChartSetting.glueOver, hnf, axialTreeBonds, hb, hy]
  refine ⟨fun x => (blockGauge R.params.side s.fine x)⁻¹ * blockGauge R.params.side Wo x,
    ⟨fun x hx => ?_, fun x h0 => ?_⟩, ?_⟩
  · simp [hoff x hx]
  · simp [blockGauge_of_cellOffset_eq_zero _ x h0]
  · funext x i; unfold TorusFields.gaugeTransform ChartSetting.field
    show ((blockGauge R.params.side s.fine x)⁻¹ * blockGauge R.params.side Wo x) * Wo x i *
      ((blockGauge R.params.side s.fine (x + TorusFields.unitStep (n * R.params.side) i))⁻¹ *
        blockGauge R.params.side Wo (x + TorusFields.unitStep (n * R.params.side) i))⁻¹ = _
    by_cases hf : (x, i) ∈ s.free
    · rw [dif_pos hf]
      have e1 : Wo x i = freeValue s A t ⟨(x, i), hf⟩ (expLog (v ⟨(x, i), hf⟩)) :=
        glueOver_chartField_free (A := A) t v ⟨(x, i), hf⟩
      have e2 : s.frame (x, i) + toImaginary (chartOffset s v ⟨(x, i), hf⟩) =
          toImaginary (v ⟨(x, i), hf⟩ : ImCoords) := by
        apply Subtype.ext; unfold chartOffset
        show (s.frame (x, i) : ℍ[ℝ]) + (toImaginary _ : ℍ[ℝ]) = _
        rw [toImaginary_sub, toImaginary_toCoords]; simp
      rw [e1, e2, htau, htau]; unfold chartLink freeValue expLog
      simp only
      show _ = (blockGauge R.params.side s.fine x)⁻¹ * _ *
        blockGauge R.params.side s.fine (x + TorusFields.unitStep (n * R.params.side) i)
      split_ifs <;> group
    · rw [dif_neg hf]
      by_cases ht : IsAxialTreeBond (F := stepBlockFrame R.params.side n)
          (torusSiteInFrame (stepBlockFrame R.params.side n) 0 x, i)
      · rw [blockGauge_add_unitStep hL hn Wo x i ht, blockGauge_add_unitStep hL hn s.fine x i ht]; group
      · have hb : (x, i) ∈ chartBonds R.params.side n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
        obtain ⟨h1, h2⟩ := not_or.mp (mt (hs.mem_of_touching _ hb) hf)
        have hv : Wo x i = s.fine x i := by simp [hWo, ChartSetting.glueOver, hf, axialTreeBonds, ht]
        rw [hv, hoff x h1, hoff _ h2]; simp
theorem bondCutoff_glueOver_chartField (hs : s.IsChartCover A) (hL : Odd R.params.side) (hn : 2 ≤ n) (t : TorusField
    (n * R.params.side)) (v : s.free → ImCoords) (b : s.free) (hπ : ‖v b‖ < Real.pi) : s.bondCutoff (s.glueOver A
    (chartField s A t v)) b.1 = cutoffFactor R.ballRadius R.barrierFn (coordNorm (chartOffset s v b)) := by
  have hv : ‖(toImaginary (v b : ImCoords) : ℍ[ℝ])‖ < Real.pi := lt_of_eq_of_lt (norm_toImaginary _) hπ
  have hc : chartCoord R.params s.coarse (s.glueOver A (chartField s A t v)) b.1 = toImaginary (v b : ImCoords) := by
    rw [chartCoord_eq_minimalLog R.params s.coarse _ b.1 (expLog (v b)) ?_]
    · exact minimalLog_expUnit hv
    · have e1 (x) : blockGauge R.params.side (s.glueOver A (chartField s A t v)) x = treeGauge s A t x :=
        blockGauge_glueOver_glueField hs hL hn t _ x
      rw [glueOver_chartField_free, e1, e1]; rfl
  unfold ChartSetting.bondCutoff coordNorm chartOffset; rw [hc, toImaginary_sub, toImaginary_toCoords]
theorem measurePreserving_freeValue (t : TorusField (n * R.params.side)) (b : s.free) :
    MeasurePreserving (freeValue s A t b) haarUnit haarUnit := by
  change MeasurePreserving (fun u => freeValue s A t b u) haarUnit haarUnit
  unfold freeValue; split_ifs
  · exact (measurePreserving_mul_mul (treeGauge s A t b.1.1)⁻¹
      (treeGauge s A t (b.1.1 + TorusFields.unitStep (n * R.params.side) b.1.2))).comp
      (measurePreserving_mul_right haarUnit (s.coarse (parentBlock R.params.side b.1.1) b.1.2))
  · exact measurePreserving_mul_mul _ _
theorem measurable_glueOver (s : ChartSetting R n) (A : Finset (TorusSite n)) : Measurable (s.glueOver A) := by
  refine Measurable.of_eval fun x => Measurable.of_eval fun i => ?_
  unfold ChartSetting.glueOver; split_ifs
  · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  · exact measurable_const
theorem measurable_freeValue (b : s.free) :
    Measurable fun p : (TorusField (n * R.params.side)) × UnitQuaternion => freeValue s A p.1 b p.2 := by
  have hg (x) : Measurable fun p : TorusField (n * R.params.side) × UnitQuaternion => treeGauge s A p.1 x :=
    (measurable_blockGauge x).comp ((measurable_glueOver s A).comp measurable_fst)
  unfold freeValue; split_ifs
  · exact ((hg _).inv.mul (measurable_snd.mul_const _)).mul (hg _)
  · exact ((hg _).inv.mul measurable_snd).mul (hg _)
theorem measurePreserving_chartField : MeasurePreserving (fun p : (TorusField (n * R.params.side)) ×
    (s.free → ImCoords) => chartField s A p.1 p.2) ((fieldHaar (n * R.params.side)).prod
    (Measure.pi fun _ : s.free => haarOnCoords)) (fieldHaar (n * R.params.side)) := by
  haveI := haarOnCoords_probability
  have he : MeasurePreserving expLog haarOnCoords haarUnit := ⟨measurable_expLog, haarUnit_eq_map.symm⟩
  let rotate := fun (t : TorusField (n * R.params.side)) (v : s.free → ImCoords) (b : s.free) =>
    freeValue s A t b (expLog (v b))
  have hm : Measurable (Function.uncurry rotate) := Measurable.of_eval fun b => by
    have hstep : Measurable fun p : TorusField (n * R.params.side) × (s.free → ImCoords) =>
        expLog (p.2 b) := he.measurable.comp ((measurable_pi_apply b).comp measurable_snd)
    have h := (measurable_freeValue (s := s) (A := A) b).comp (measurable_fst.prodMk hstep)
    simpa only [Function.comp_def, Function.uncurry, rotate] using! h
  have hv (t) : MeasurePreserving (rotate t) (Measure.pi fun _ : s.free => haarOnCoords) (Measure.pi fun _ : s.free =>
    haarUnit) := measurePreserving_pi _ _ fun b => (measurePreserving_freeValue (s := s) (A := A) t b).comp he
  have hp := (MeasurePreserving.id (fieldHaar (n * R.params.side))).skew_product (g := rotate) hm
    (Filter.Eventually.of_forall fun t => (hv t).map_eq)
  exact (measurePreserving_overwriteBonds s.free).comp (Measure.measurePreserving_swap.comp hp)
theorem measurable_cutoffFactor_coordNorm (ρ : ℝ) (p : ℝ → ℝ) (hc : IsCutoff ρ p) :
    Measurable fun v : ImCoords => cutoffFactor ρ p (coordNorm v) := by apply ClusterExpansionOfAStep.measurable_cutoffFactor_coordNorm <;> assumption
theorem cutoffFactor_nonneg (ρ : ℝ) (p : ℝ → ℝ) (u : ℝ) : 0 ≤ cutoffFactor ρ p u := by apply CoarseFactorLocality.cutoffFactor_nonneg
end FreeChart
open FreeChart BlockTrees in
theorem FreeChart.haarInChartCoordinates_proof (hC : ChartCoordMeasurable) : HaarInChartCoordinates := by
  classical
  intro R hodd hcut n _ hn s A hs H hHm hHg
  haveI := haarOnCoords_probability
  have hp := measurePreserving_chartField (s := s) (A := A)
  have hsnd : MeasurePreserving Prod.snd ((fieldHaar (n * R.params.side)).prod
    (Measure.pi fun _ : s.free => haarOnCoords)) (Measure.pi fun _ : s.free => haarOnCoords) := measurePreserving_snd
  have heval : ∀ᵐ v ∂Measure.pi (fun _ : s.free => haarOnCoords), ∀ b, ‖v b‖ < Real.pi :=
    ae_all_iff.mpr fun b => (Measure.quasiMeasurePreserving_eval (fun _ : s.free => haarOnCoords) b).ae ae_mem_piBall
  set fr : FreeCoords s.free := fun b => toCoords (s.frame b.1) with hfr
  set G : FreeCoords s.free → ENNReal := fun w =>
    H (s.field (w - fr)) * ENNReal.ofReal (s.cutoffProduct (w - fr)) with hG
  have hcuts : Measurable fun η : FreeCoords s.free => s.cutoffProduct η := by
    exact Finset.measurable_prod _ fun b _ => (measurable_cutoffFactor_coordNorm _ _ hcut).comp (measurable_pi_apply b)
  have hGm : Measurable G := by
    have hsub : Measurable fun w : FreeCoords s.free => w - fr := measurable_id.sub_const _
    exact (hHm.comp ((ChartSetting.measurable_field s).comp hsub)).mul
      (ENNReal.measurable_ofReal.comp (hcuts.comp hsub))
  let F := fun W => H (s.glueOver A W) * ∏ b : s.free, ENNReal.ofReal (s.bondCutoff (s.glueOver A W) b)
  have hm := measurable_glueOver s A
  have hFm : Measurable F := (hHm.comp hm).mul (Finset.measurable_prod _ fun b _ =>
    ENNReal.measurable_ofReal.comp ((ChartMarkMeasurability.measurable_bondMark_fixed hcut hC s.coarse b.1).comp hm))
  have hval : (fun p : TorusField (n * R.params.side) × (s.free → ImCoords) => F (chartField s A p.1 p.2)) =ᵐ[
    (fieldHaar (n * R.params.side)).prod (Measure.pi fun _ : s.free => haarOnCoords)] fun p => G p.2 := by
    filter_upwards [hsnd.quasiMeasurePreserving.ae heval] with p hv
    obtain ⟨t, v⟩ := p; obtain ⟨g, hg, hgf⟩ := exists_gauge_glueOver_chartField hs hodd hn t v
    have h1 : H (s.glueOver A (chartField s A t v)) = H (s.field (chartOffset s v)) := hgf ▸ (hHg g hg _).symm
    have h2 : ∏ b : s.free, ENNReal.ofReal (s.bondCutoff (s.glueOver A (chartField s A t v)) b) =
        ENNReal.ofReal (s.cutoffProduct (chartOffset s v)) := by
      unfold ChartSetting.cutoffProduct; rw [ENNReal.ofReal_prod_of_nonneg fun b _ => cutoffFactor_nonneg _ _ _]
      exact Finset.prod_congr rfl fun b _ => by rw [bondCutoff_glueOver_chartField hs hodd hn t v b (hv b)]
    simp only [F, h1, h2]; rfl
  change ∫⁻ W, F W ∂fieldHaar (n * R.params.side) = _
  rw [← hp.lintegral_comp hFm, lintegral_congr_ae hval, hsnd.lintegral_comp hGm, pi_haarOnCoords]
  have hD : Measurable fun v : s.free → ImCoords => ∏ b, ENNReal.ofReal (haarLogDensity (v b)) :=
    Finset.measurable_prod _ fun b _ =>
      (ENNReal.measurable_ofReal.comp measurable_haarLogDensity).comp (measurable_pi_apply b)
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hGm]
  have hshift := lintegral_add_right_eq_self (μ := (volume : Measure (FreeCoords s.free)))
    (fun w => ((fun v : s.free → ImCoords => ∏ b, ENNReal.ofReal (haarLogDensity (v b))) * G) w) fr
  rw [← hshift]; refine lintegral_congr fun η => ?_
  simp only [Pi.mul_apply, hG, show η + fr - fr = η by simp]
  have hcut0 : 0 ≤ s.cutoffProduct η := Finset.prod_nonneg fun b _ => cutoffFactor_nonneg _ _ _
  rw [ENNReal.ofReal_mul hcut0]
  have hj : ∏ b, ENNReal.ofReal (haarLogDensity ((η + fr) b)) = ENNReal.ofReal (s.haarJacobian η) := by
    unfold ChartSetting.haarJacobian
    rw [ENNReal.ofReal_prod_of_nonneg fun b _ => HaarLogCoords.haarLogDensity_nonneg _]
    exact Finset.prod_congr rfl fun b _ => by rw [Pi.add_apply, add_comm]
  exact hj.symm ▸ (by ring)
end YangMills.Construction.ClusterExpansionOfAStep
end
