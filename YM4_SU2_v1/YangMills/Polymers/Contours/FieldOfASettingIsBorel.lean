import YangMills.Polymers.Contours.CostAndWideEnergy
noncomputable section
namespace YangMills.Construction
open scoped Quaternion Topology
variable {R : StepSettings.StepSetup} {n : ℕ} [NeZero n]
namespace StepSettings.ChartSetting
variable (s : ChartSetting R n) (w : WideCharts.FrameCoords R n) (η₀ : FreeCoords s.free)
abbrev chartedFieldAt : TorusFields.TorusField (n * R.params.side) :=
  TorusCharts.torusChart R.params.side (s.coordinates η₀) s.coarse
abbrev wideChartAt : TorusFields.TorusField (n * R.params.side) :=
  TorusCharts.torusChart R.params.side (s.wideCoords w η₀) s.coarse
abbrev regionActionMoves : (s.free → BlockAverages.imaginaryQuaternions) → ℝ := FreeBondMoves.alongMoves s.free
    (TorusFields.actionAtLevel R.params.coupling R.params.side R.depth s.coolRegion) (s.chartedFieldAt η₀)
abbrev coreActionMoves : (s.free → BlockAverages.imaginaryQuaternions) → ℝ := FreeBondMoves.alongMoves s.free
    (TorusFields.actionAtLevel R.params.coupling R.params.side R.depth s.sitesUnderRegion) (s.wideChartAt w η₀)
abbrev nearFitMoves : (s.free → BlockAverages.imaginaryQuaternions) → ℝ :=
  FreeBondMoves.alongMoves s.free s.nearFitSum (s.chartedFieldAt η₀)
def wideChartEnergy (η : FreeCoords s.free) : ℝ :=
  BlockAverages.blockEnergy R.params.coupling s.regionCells (WideCharts.topFrame R n).depth
    (BlockAverages.chartedField (s.wideFrameCoords w η₀ fun b => η b - η₀ b) s.topGaugeField) s.topGaugeField
end StepSettings.ChartSetting
variable {s : StepSettings.ChartSetting R n} {δ lam σA cg : ℝ} {N : ℕ → ℝ}
namespace ClusterExpansionOfAStep
section Measures
open MeasureTheory BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps StepCosts StepSettings
theorem continuous_partitionFn : Continuous partitionFn := by
  have hf : Continuous (Function.uncurry fun (s : ℝ) (g : UnitQuaternion) =>
      Real.exp (s * ((g : UnitQuaternion) : ℍ[ℝ]).re)) := by
    have h1 : Continuous fun g : UnitQuaternion => ((g : UnitQuaternion) : ℍ[ℝ]).re :=
      Quaternion.continuous_re.comp continuous_subtype_val
    exact Real.continuous_exp.comp (continuous_fst.mul (h1.comp continuous_snd))
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous (μ := haarUnit) hf (isCompact_univ (X := UnitQuaternion))
open TorusContours in
theorem continuous_meanKernel (s : ℝ) : Continuous (Function.uncurry (meanKernel s)) := by
  have hq : Continuous fun a : ℍ[ℝ] × UnitQuaternion => a.1 * ((a.2⁻¹ : UnitQuaternion) : ℍ[ℝ]) :=
    continuous_fst.mul (continuous_subtype_val.comp continuous_snd.inv)
  exact (Real.continuous_exp.comp (continuous_const.mul (Quaternion.continuous_re.comp hq))).div
    (ClusterExpansionOfAStep.continuous_partitionFn.comp (continuous_const.mul continuous_fst.norm))
    (fun _ => (KernelMass.zero_lt_partitionFn _).ne')
open TorusContours in
theorem continuous_meanKernel_right (s : ℝ) (p : ℍ[ℝ]) : Continuous (meanKernel s p) := by
  exact (continuous_meanKernel s).comp (f := fun u : UnitQuaternion => (p, u)) (continuous_const.prodMk continuous_id)
theorem measurable_logPartitionGap : Measurable logPartitionGap := by
  exact measurable_id.sub (Real.measurable_log.comp continuous_partitionFn.measurable)
end Measures
open scoped Classical
section Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem fderiv_const_add_add_eq {f g : E → ℝ} {x : E} (K : ℝ) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : fderiv ℝ (fun a => K + (f a + g a)) x = fderiv ℝ f x + fderiv ℝ g x :=
  ((hf.hasFDerivAt.add hg.hasFDerivAt).const_add K).fderiv
theorem second_fderiv_const_add_add {f g : E → ℝ} {x : E} (K : ℝ) (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fderiv ℝ fun a => K + (f a + g a)) x = fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
  have he : (fderiv ℝ fun a => K + (f a + g a)) =ᶠ[𝓝 x] fun a => fderiv ℝ f a + fderiv ℝ g a := by
    filter_upwards [LineCalculus.eventually_differentiable hf,
      LineCalculus.eventually_differentiable hg] with a h1 h2
    exact fderiv_const_add_add_eq K h1 h2
  rw [he.fderiv_eq]
  exact ((LineCalculus.hasFDerivAt_fderiv_of_contDiffAt_two hf).add
    (LineCalculus.hasFDerivAt_fderiv_of_contDiffAt_two hg)).fderiv
theorem second_fderiv_apply_of_eventuallyEq_sum {u : E → ℝ} {f g : F → ℝ} {l : E → F} {p : E} {o : F} {K : ℝ}
    (hu : u =ᶠ[𝓝 p] (fun a => K + (f a + g a)) ∘ l) (hl0 : l p = o) (hf : ContDiffAt ℝ 2 f o)
    (hg : ContDiffAt ℝ 2 g o) (hl : ContDiffAt ℝ 2 l p) (v w : E) : fderiv ℝ (fderiv ℝ u) p v w =
    fderiv ℝ (fderiv ℝ f) o (fderiv ℝ l p v) (fderiv ℝ l p w) + fderiv ℝ (fderiv ℝ g) o (fderiv ℝ l p v)
    (fderiv ℝ l p w) + (fderiv ℝ f o (fderiv ℝ (fderiv ℝ l) p v w) + fderiv ℝ g o (fderiv ℝ (fderiv ℝ l) p v w)) := by
  have hs : ContDiffAt ℝ 2 (fun a => K + (f a + g a)) (l p) := hl0.symm ▸ contDiffAt_const.add (hf.add hg)
  rw [LineCalculus.second_fderiv_of_eventuallyEq_comp hu hs hl v w, hl0, second_fderiv_const_add_add K hf hg,
    fderiv_const_add_add_eq K (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
  simp
end Calculus
theorem not_isBlockTreeBond_of_mem_free (c : s.ChainContext δ lam σA cg N) :
    ∀ b ∈ s.free, ¬ TorusCharts.IsBlockTreeBond R.params.side b.1 b.2 := fun b hb =>
  (WideCharts.mem_chartBonds_iff c b).mp (c.admissible.subset_chart hb)
omit [NeZero n] in
theorem coordinates_eq_shiftedCoords (s : StepSettings.ChartSetting R n) (η₀ η : StepSettings.FreeCoords s.free) :
    s.coordinates η = FreeBondCharts.shiftedCoords s.free (s.coordinates η₀) fun b => η b - η₀ b := by
  funext b
  unfold StepSettings.ChartSetting.coordinates FreeBondCharts.shiftedCoords
  if hb : b ∈ s.free then ?pos else simp only [dif_neg hb]
  · simp only [dif_pos hb]
    suffices h : ColdStepAtMirrorFrames.toImaginary (η ⟨b, hb⟩) = ColdStepAtMirrorFrames.toImaginary (η₀ ⟨b, hb⟩) +
          ColdStepAtMirrorFrames.toImaginary (η ⟨b, hb⟩ - η₀ ⟨b, hb⟩) by rw [h, add_assoc]
    · rw [← FreeBondMoves.toImaginary_add, add_sub_cancel]
theorem isNearFree_of_mem_free {b : TorusFields.TorusBond (n * R.params.side)} (hb : b ∈ s.free) : s.IsNearFree b :=
  ⟨b, hb, by rw [TorusFields.supDist_self]; exact Nat.zero_le _⟩
theorem wideCoords_eq_coordinates_of_mem_free (c : s.ChainContext δ lam σA cg N) (w : WideCharts.FrameCoords R n)
    (η₀ : StepSettings.FreeCoords s.free) {b : TorusFields.TorusBond (n * R.params.side)} (hb : b ∈ s.free) :
    s.wideCoords w η₀ b = s.coordinates η₀ b := by
  obtain ⟨h1, h2⟩ := WideCharts.mem_chordBonds_of_isNearFree c (isNearFree_of_mem_free hb)
    (not_isBlockTreeBond_of_mem_free c b hb)
  unfold StepSettings.ChartSetting.wideCoords; rw [if_pos ⟨h1, h2, isNearFree_of_mem_free hb⟩]
theorem costSum_eventuallyEq_moves (hS : StepCosts.SharesSumToAction) (c : s.ChainContext δ lam σA cg N)
    {η₀ : StepSettings.FreeCoords s.free} (hη₀ : s.InBalls η₀) :
    ∃ K : ℝ, s.costSum =ᶠ[𝓝 η₀] (fun a => K + (s.regionActionMoves η₀ a + s.nearFitMoves η₀ a)) ∘
      FreeBondCharts.leftMoveCoords s.free (fun b => s.coordinates η₀ b.1) (fun _ => 1) η₀ := by
  obtain ⟨K, hK⟩ := StepCostLocality.costSum_eventuallyEq_near hS c hη₀; refine ⟨K, ?_⟩
  filter_upwards [hK, FreeBondCharts.torusChart_shiftedCoords_eventually s.free (not_isBlockTreeBond_of_mem_free c)
    (s.coordinates η₀) s.coarse η₀] with η h1 h2
  rw [h1, coordinates_eq_shiftedCoords s η₀ η, h2]
  simp only [Function.comp, StepSettings.ChartSetting.regionActionMoves, StepSettings.ChartSetting.nearFitMoves,
    FreeBondMoves.alongMoves]
theorem wideChartEnergy_eventuallyEq_moves (hC : LumpContours.WholeCellCostEqualsMinimalAction)
    (hA : LumpContours.ActionAtLevelIsCutAction) (c : s.ChainContext δ lam σA cg N)
    (w : WideCharts.FrameCoords R n) (η₀ : StepSettings.FreeCoords s.free) :
    ∃ K : ℝ, s.wideChartEnergy w η₀ =ᶠ[𝓝 η₀] (fun a => K + (s.coreActionMoves w η₀ a + s.nearFitMoves η₀ a)) ∘
      FreeBondCharts.leftMoveCoords s.free (fun b => s.coordinates η₀ b.1) (fun _ => 1) η₀ := by
  obtain ⟨K, hK⟩ := StepCostLocality.blockEnergy_moves hC hA c (s.wideChartAt w η₀) (s.chartedFieldAt η₀)
  refine ⟨K, ?_⟩
  filter_upwards [FreeBondCharts.torusChart_shiftedCoords_eventually s.free (not_isBlockTreeBond_of_mem_free c)
    (s.wideCoords w η₀) s.coarse η₀] with η h2
  unfold StepSettings.ChartSetting.wideChartEnergy; rw [StepCostLocality.chartedField_wideFrameCoords c w η₀]
  have hcoord : (fun b : s.free => s.wideCoords w η₀ b.1) = fun b => s.coordinates η₀ b.1 :=
    funext fun b => wideCoords_eq_coordinates_of_mem_free c w η₀ b.2
  rw [StepSettings.ChartSetting.wideField, h2, hcoord]
  refine hK _ fun b _ x i hx => (WideCharts.torusChart_wideCoords c w η₀ ⟨b.1, b.2, ?_⟩).symm
  rw [TorusFields.supDist_comm]; change TorusFields.supDist x b.1.1 ≤ 2 * R.range + 2
  have := c.large_range.range_large; omega
end ClusterExpansionOfAStep
namespace WideChartFloor
open scoped Classical
theorem chartedField_minimizer_eq (c : s.ChainContext δ lam σA cg N) (w : WideCharts.FrameCoords R n) :
    BlockAverages.chartedField w s.topGaugeField =
      TorusFields.readAtLevel (WideCharts.topFrame R n) (WideCharts.topFrame R n).depth
        (TorusCharts.torusChart R.params.side (WideCharts.minimizerOnTorus R n w) s.coarse) := by
  have hext := WideCharts.topFrame_extent R n
  funext x i
  have hread : BlockAverages.chartedField w s.topGaugeField
      (WideCharts.topSite R n (TorusLumps.toTorusSite (n * R.params.side) x)) i =
      TorusCharts.torusChart R.params.side (WideCharts.minimizerOnTorus R n w) s.coarse
        (TorusLumps.toTorusSite (n * R.params.side) x) i :=
    TorusCharts.chartedField_readAtLevel (F := WideCharts.topFrame R n) hext c.params_admissible.L_odd c.two_le w
      s.coarse (TorusLumps.toTorusSite (n * R.params.side) x) i
  rwa [WideCharts.topSite_toTorusSite] at hread
theorem curvature_wideChartAt_lt (c : s.ChainContext δ lam σA cg N) {σ' : ℝ} {w : WideCharts.FrameCoords R n}
    (d : s.MinimizerData lam σA (N 0) σ' w) {η₀ : StepSettings.FreeCoords s.free} (hη₀ : s.InBalls η₀)
    {x : TorusFields.TorusSite (n * R.params.side)} {μ ν : Fin 4} (hp : ((WideCharts.topSite R n x, μ, ν) :
        (WideCharts.topFrame R n).Site (WideCharts.topFrame R n).depth × Fin 4 × Fin 4) ∈
      BlockAverages.innerPlaquettes s.regionCells (WideCharts.topFrame R n).depth) :
    TorusFields.curvature (s.wideChartAt w η₀) x μ ν < σA := by
  have hper := WideCharts.topFrame_period R n
  have hthr := c.params_admissible.σ_pos
  have hmin : TorusFields.curvature
      (TorusCharts.torusChart R.params.side (WideCharts.minimizerOnTorus R n w) s.coarse) x μ ν < σ' / 8 := by
    have hc := d.cold _ hp
    rw [chartedField_minimizer_eq c w, TopLevelSites.plaquetteDefect_readAtLevel_eq hper,
      WideCharts.toTorusSite_topSite] at hc
    exact hc
  have hclose (y : TorusFields.TorusSite (n * R.params.side)) (j : Fin 4) :
      ‖((s.wideChartAt w η₀ y j : BlockAverages.UnitQuaternion) : ℍ[ℝ]) -
        ((TorusCharts.torusChart R.params.side (WideCharts.minimizerOnTorus R n w) s.coarse y j :
          BlockAverages.UnitQuaternion) : ℍ[ℝ])‖ ≤ 2 * R.ballRadius :=
    (TorusCharts.norm_torusChart_sub_le _ _ _ _ _).trans (WideCharts.wideCoords_close c d hη₀ _)
  have hadd := TorusFields.curvature_le_add_of_close_on_vertices (W := s.wideChartAt w η₀) (ε := 2 * R.ballRadius)
    (W' := TorusCharts.torusChart R.params.side (WideCharts.minimizerOnTorus R n w) s.coarse)
    (P := fun _ => True) (x := x) (μ := μ) (ν := ν) (fun z i _ _ => hclose z i) (fun _ _ => trivial)
  rw [show R.ballRadius = R.params.threshold / 64 from rfl] at hadd
  linarith only [hadd, hmin, hthr, d.le_two_mul, c.threshold_le]
theorem mem_innerPlaquettes_of_mem_plaquettesIn (c : s.ChainContext δ lam σA cg N) {p : TorusFields.TorusPlaquette
    (n * R.params.side)} (hp : p ∈ TorusFields.plaquettesIn s.sitesUnderRegion) : ((WideCharts.topSite R n p.1,
    p.2.1, p.2.2) : (WideCharts.topFrame R n).Site (WideCharts.topFrame R n).depth × Fin 4 × Fin 4) ∈
    BlockAverages.innerPlaquettes s.regionCells (WideCharts.topFrame R n).depth := by
  have hsite : ∀ u ∈ s.sitesUnderRegion, WideCharts.topSite R n u ∈ BlockAverages.sitesOfCells s.regionCells
    (WideCharts.topFrame R n).depth := fun u hu => TopLevelSites.torusSiteInFrame_mem_sitesOfCells
    (WideCharts.topFrame_extent R n) c.params_admissible.L_odd c.two_le u (Finset.mem_filter.mp hu).2
  exact TopLevelSites.mem_innerPlaquettes_of_mem_torusPlaquettes (WideCharts.topFrame_period R n) hsite hp
theorem isColdOn_wideChartAt (c : s.ChainContext δ lam σA cg N) {σ' : ℝ} {w : WideCharts.FrameCoords R n}
    (d : s.MinimizerData lam σA (N 0) σ' w) {η₀ : StepSettings.FreeCoords s.free} (hη₀ : s.InBalls η₀) :
    LevelAction.IsColdOn σA s.sitesUnderRegion (s.wideChartAt w η₀) := fun _ hp =>
  curvature_wideChartAt_lt c d hη₀ (mem_innerPlaquettes_of_mem_plaquettesIn c hp)
theorem isColdOn_chartedFieldAt (c : s.ChainContext δ lam σA cg N) {η₀ : StepSettings.FreeCoords s.free}
    (hη₀ : s.InBalls η₀) : LevelAction.IsColdOn σA s.coolRegion (s.chartedFieldAt η₀) := by
  have hhot : TorusLumps.torusHotSites R.params (s.field η₀) = TorusLumps.torusHotSites R.params s.fine := by
    unfold TorusLumps.torusHotSites; rw [c.admissible.hotLumps_eq η₀ hη₀]
  have hcold : LevelAction.IsColdOn σA s.coolRegion (s.field η₀) := FreeBonds.isColdOn_coolRegion c.params_admissible
      (by linarith [c.params_admissible.σ_pos, c.threshold_le]) s hhot
  have hgauge := StepSettings.ChartSetting.gaugeTransform_field_eq_torusChart c.params_admissible.L_odd c.two_le s
    c.admissible.subset_chart η₀
  show LevelAction.IsColdOn σA s.coolRegion (TorusCharts.torusChart R.params.side (s.coordinates η₀) s.coarse)
  rw [← hgauge]; exact fun p hp => lt_of_eq_of_lt (TorusFields.curvature_gaugeTransform _ _ _ _ _) (hcold p hp)
theorem shiftedCoords_wideCoords_zero (w : WideCharts.FrameCoords R n) (η₀ : StepSettings.FreeCoords s.free) :
    FreeBondCharts.shiftedCoords s.free (s.wideCoords w η₀) 0 = s.wideCoords w η₀ := funext fun b => by
  unfold FreeBondCharts.shiftedCoords; split_ifs
  · simp [FreeBondMoves.toImaginary_zero]
  · rfl
theorem hessian_wideChartEnergy_ge (c : s.ChainContext δ lam σA cg N) {σ' : ℝ} {w : WideCharts.FrameCoords R n}
    (d : s.MinimizerData lam σA (N 0) σ' w) {η₀ : StepSettings.FreeCoords s.free} (hη₀ : s.InBalls η₀)
    (v : StepSettings.FreeCoords s.free) :
    lam * ∑ b, ‖v b‖ ^ 2 ≤ deriv (deriv fun τ : ℝ => s.wideChartEnergy w η₀ (η₀ + τ • v)) 0 := by
  have hper := WideCharts.topFrame_period R n
  have hlam : 0 < lam := c.chain.2.2.1
  set dw : WideCharts.FrameCoords R n := fun x i =>
    if h : (TorusLumps.toTorusSite (n * R.params.side) x, i) ∈ s.free then
      ColdStepAtMirrorFrames.toImaginary (v ⟨_, h⟩) else 0 with hdw
  have hfree (x : (WideCharts.topFrame R n).Site (WideCharts.topFrame R n).depth) (i : Fin 4)
      (hf : (TorusLumps.toTorusSite (n * R.params.side) x, i) ∈ s.free) :
      (x, i) ∈ BlockAverages.chordBonds s.regionCells := by
    have hchord := (WideCharts.mem_chordBonds_of_isNearFree c (ClusterExpansionOfAStep.isNearFree_of_mem_free hf)
      (ClusterExpansionOfAStep.not_isBlockTreeBond_of_mem_free c _ hf)).2
    simp only at hchord; rwa [WideCharts.topSite_toTorusSite] at hchord
  have hw0 (x : (WideCharts.topFrame R n).Site (WideCharts.topFrame R n).depth) (i : Fin 4) :
      s.wideFrameCoords w η₀ 0 x i = s.wideCoords w η₀ (TorusLumps.toTorusSite (n * R.params.side) x, i) := by
    rw [StepSettings.ChartSetting.wideFrameCoords, shiftedCoords_wideCoords_zero]
  have hz : ∀ b, b ∉ BlockAverages.chordBonds s.regionCells → s.wideFrameCoords w η₀ 0 b.1 b.2 = 0 := by
    rintro ⟨x, i⟩ hb; rw [hw0]
    unfold StepSettings.ChartSetting.wideCoords; rw [if_neg]
    · unfold WideCharts.minimizerOnTorus
      simp only
      rw [WideCharts.topSite_toTorusSite]; exact d.isMinimizing.1 (x, i) hb
    · rintro ⟨-, h2, -⟩; simp only at h2
      rw [WideCharts.topSite_toTorusSite] at h2; exact hb h2
  have hdz : ∀ b, b ∉ BlockAverages.chordBonds s.regionCells → dw b.1 b.2 = 0 := by
    rintro ⟨x, i⟩ hb; simp only [hdw]; rw [dif_neg fun hf => hb (hfree x i hf)]
  have hsize : ∀ b ∈ BlockAverages.chordBonds s.regionCells, ‖s.wideFrameCoords w η₀ 0 b.1 b.2‖ ≤ R.anchorRadius := by
    rintro ⟨x, i⟩ hb; rw [hw0]
    refine WideCharts.norm_wideCoords_le_anchor c d hη₀ (TorusLumps.toTorusSite (n * R.params.side) x, i) ?_
    simpa only [WideCharts.topSite_toTorusSite] using hb
  have hcold : BlockAverages.IsCold s.regionCells (WideCharts.topFrame R n).depth σA
      (BlockAverages.chartedField (s.wideFrameCoords w η₀ 0) s.topGaugeField) := by
    rintro ⟨x, μ, ν⟩ hp
    rw [StepCostLocality.chartedField_wideFrameCoords c w η₀ 0, TopLevelSites.plaquetteDefect_readAtLevel_eq hper]
    rw [StepSettings.ChartSetting.wideField, shiftedCoords_wideCoords_zero]
    refine curvature_wideChartAt_lt c d hη₀ ?_; rwa [WideCharts.topSite_toTorusSite]
  have hfl := d.hessian (s.wideFrameCoords w η₀ 0) dw hz hdz hsize hcold
  have hfun : (fun τ : ℝ => BlockAverages.blockEnergy R.params.coupling s.regionCells
      (WideCharts.topFrame R n).depth
      (BlockAverages.chartedField (fun x i => s.wideFrameCoords w η₀ 0 x i + τ • dw x i) s.topGaugeField)
      s.topGaugeField) = fun τ : ℝ => s.wideChartEnergy w η₀ (η₀ + τ • v) := funext fun τ => by
    unfold StepSettings.ChartSetting.wideChartEnergy; congr 2; funext x i
    rw [hw0]; simp only [StepSettings.ChartSetting.wideFrameCoords, FreeBondCharts.shiftedCoords, hdw]
    split_ifs with hf
    · simp only [Pi.add_apply, Pi.smul_apply, add_sub_cancel_left, FreeBondMoves.toImaginary_smul]
    · simp
  rw [hfun] at hfl; refine le_trans (mul_le_mul_of_nonneg_left ?_ hlam.le) hfl
  refine Finset.sum_le_sum_of_injOn (fun b : s.free => (WideCharts.topSite R n b.1.1, b.1.2))
    ?_ (Finset.image_subset_iff.mpr ?_) ?_ (fun _ _ _ => sq_nonneg _)
  · intro b _ b' _ h
    have hinj := Function.LeftInverse.injective (f := WideCharts.topSite R n)
      (g := TorusLumps.toTorusSite (n * R.params.side)) (WideCharts.toTorusSite_topSite R n)
    have hsnd := congrArg Prod.snd h; exact Subtype.ext (Prod.ext (hinj (congrArg Prod.fst h)) hsnd)
  · intro b _; apply hfree
    rw [WideCharts.toTorusSite_topSite]; exact b.2
  · rintro ⟨⟨x, i⟩, hx⟩ _; simp only [hdw, WideCharts.toTorusSite_topSite, dite_eq_left hx]
    exact le_of_eq (congrArg (fun r : ℝ => r ^ 2) (WideCharts.norm_toImaginary (v ⟨(x, i), hx⟩)).symm)
end WideChartFloor
section Derivatives
open BlockAverages FiniteDifferences LumpContours HoleSavings TorusFields LevelAction StepSettings RenormalizationStepParameters
  TorusLumps TorusContours TorusBlocks PlainAlignment StepCosts WideCharts WideChartFloor FreeBonds SettingFits
  NearFits QuaternionLogarithm
theorem StepSettings.ChartSetting.ChainContext.sixtyFour_le_mul_side (c : s.ChainContext δ lam σA cg N) :
    64 ≤ n * R.params.side := by nlinarith [c.params_admissible.n₀_ge, c.n₀_le, c.params_admissible.L_odd.pos]
namespace CostDerivatives
open scoped Classical
theorem contDiffThreeAt_action_coolRegion (c : s.ChainContext δ lam σA cg N) {CA : ℝ}
    (hF : ActionDerivativeBounds R.params.coupling δ σA CA R.params.side) {η₀ : FreeCoords s.free}
    (hη₀ : s.InBalls η₀) : ContDiffThreeAt (actionAtLevel R.params.coupling R.params.side R.depth s.coolRegion)
    (s.chartedFieldAt η₀) := (hF R.depth (n * R.params.side) c.sixtyFour_le_mul_side s.coolRegion _
    (isRegularRegion_coolRegion c.complement_regular c.params_admissible s) (isColdOn_chartedFieldAt c hη₀)).1
theorem contDiffThreeAt_action_sitesUnderRegion (c : s.ChainContext δ lam σA cg N) {CA : ℝ}
    (hF : ActionDerivativeBounds R.params.coupling δ σA CA R.params.side) {σ' : ℝ} {w : WideCharts.FrameCoords R n}
    (hmin : s.MinimizerData lam σA (N 0) σ' w) {η₀ : FreeCoords s.free} (hη₀ : s.InBalls η₀) :
    ContDiffThreeAt (actionAtLevel R.params.coupling R.params.side R.depth s.sitesUnderRegion) (s.wideChartAt w η₀) :=
  (hF R.depth (n * R.params.side) c.sixtyFour_le_mul_side s.sitesUnderRegion _
    (isRegularRegion_sitesUnderRegion c.params_admissible s (topFrame_extent R n) hmin.regular)
    (isColdOn_wideChartAt c hmin hη₀)).1
theorem half_le_norm_plainContourAverage (c : s.ChainContext δ lam σA cg N) {η₀ : FreeCoords s.free}
    (hη₀ : s.InBalls η₀) {e : TorusBond n} (he : e ∈ s.nearBonds) :
    1 / 2 ≤ ‖plainContourAverage R.params.side e.1 e.2 (s.chartedFieldAt η₀)‖ := by
  obtain ⟨b₀, hb₀, hbd⟩ := NearFits.mem_nearBonds.mp he
  have hsites : torusHotSites R.params (s.field η₀) = torusHotSites R.params s.fine := by
    unfold torusHotSites; rw [c.admissible.hotLumps_eq η₀ hη₀]
  have hm := StepCostLocality.contourMean_near c hsites he
  have hs := c.admissible.half_le_meanNorm η₀ hη₀ b₀ hb₀ e hbd
  unfold meanNorm at hs; rwa [hm] at hs
theorem plainContourAverage_ne_zero (c : s.ChainContext δ lam σA cg N) {η₀ : FreeCoords s.free}
    (hη₀ : s.InBalls η₀) {e : TorusBond n} (he : e ∈ s.nearBonds) :
    plainContourAverage R.params.side e.1 e.2 (s.chartedFieldAt η₀) ≠ 0 := fun h => by
  have := half_le_norm_plainContourAverage c hη₀ he
  rw [h, norm_zero] at this; norm_num at this
theorem contDiffThreeAt_nearFitSum (c : s.ChainContext δ lam σA cg N) {η₀ : FreeCoords s.free}
    (hη₀ : s.InBalls η₀) : ContDiffThreeAt s.nearFitSum (s.chartedFieldAt η₀) := fun k cc Xs =>
  contDiffAt_const.mul (ContDiffAt.sum fun _ hd =>
    contDiffThreeAt_plainAlignmentDefect _ _ _ (plainContourAverage_ne_zero c hη₀ hd) k cc Xs)
theorem mixedDeriv_nearFitSum (c : s.ChainContext δ lam σA cg N) {η₀ : FreeCoords s.free} (hη₀ : s.InBalls η₀)
    {k : ℕ} (hk : k ≤ 3) (cc : Fin k → TorusBond (n * R.params.side)) (Xs : Fin k → imaginaryQuaternions) :
    mixedDeriv s.nearFitSum (s.chartedFieldAt η₀) cc Xs = R.params.coupling * ∑ b ∈ s.nearBonds,
    mixedDeriv (plainAlignmentDefect R.params.side b.1 b.2 (s.coarse b.1 b.2)) (s.chartedFieldAt η₀) cc Xs := by
  unfold mixedDeriv
  have hs : ∀ b ∈ s.nearBonds, ContDiffAt ℝ k
      (fun σ => plainAlignmentDefect R.params.side b.1 b.2 (s.coarse b.1 b.2)
        (perturb cc Xs σ (s.chartedFieldAt η₀))) 0 := fun b hb =>
    (contDiffThreeAt_plainAlignmentDefect _ _ _ (plainContourAverage_ne_zero c hη₀ hb) k cc Xs).of_le
      (by exact_mod_cast hk)
  change iteratedFDeriv ℝ k (fun σ => R.params.coupling • ∑ b ∈ s.nearBonds,
    plainAlignmentDefect R.params.side b.1 b.2 (s.coarse b.1 b.2) (perturb cc Xs σ (s.chartedFieldAt η₀))) 0 _ = _
  rw [iteratedFDeriv_const_smul_apply' (ContDiffAt.sum hs), iteratedFDeriv_fun_sum_apply hs]; simp
private theorem site_near_of_mixedDeriv_ne_zero (c : s.ChainContext δ lam σA cg N) {k : ℕ} {d : TorusBond n}
    {W : TorusField (n * R.params.side)} {cc : Fin k → TorusBond (n * R.params.side)} {Xs : Fin k →
    imaginaryQuaternions} (h : mixedDeriv (plainAlignmentDefect R.params.side d.1 d.2 (s.coarse d.1 d.2)) W cc Xs ≠ 0)
    (l : Fin k) : TorusFields.supDist (blockCentreSite R.params.side d.1) (cc l).1 ≤ 5 * R.params.side := by
  by_contra hn
  refine h (mixedDeriv_plainAlignmentDefect_eq_zero _ _ _ _ _ l fun e he x hx hxe => hn ?_)
  rw [hxe]; exact NearFits.supDist_le_of_mem_contourWord c he hx
def alignmentExpansionBound (L : ℕ) (a Kf : ℝ) {m : ℕ} (b b' : TorusBond m) : ℝ :=
  if _root_.YangMills.Construction.TorusFields.supDist b.1 b'.1 ≤ 10 * L then a * (4 * 13 ^ 4 * Kf) else 0
/-- The same count controls both derivatives. A nonzero summand places both
chosen bonds within five block widths of its centre. -/
theorem abs_mixedDeriv_nearFitSum_le (c : s.ChainContext δ lam σA cg N) {Kf : ℝ}
    (hK : AlignmentDerivativeBounds R.params.side Kf) (hKf : 0 ≤ Kf) {η₀ : FreeCoords s.free}
    (hη₀ : s.InBalls η₀) {k : ℕ} (hk : k ≤ 2) (cc : Fin k → TorusBond (n * R.params.side))
    {Xs : Fin k → imaginaryQuaternions} (hX : AreUnitVectors Xs) (i j : Fin k) :
    |mixedDeriv s.nearFitSum (s.chartedFieldAt η₀) cc Xs| ≤
      alignmentExpansionBound R.params.side R.params.coupling Kf (cc i) (cc j) := by
  let f (d : TorusBond n) := mixedDeriv (plainAlignmentDefect R.params.side d.1 d.2 (s.coarse d.1 d.2))
    (s.chartedFieldAt η₀) cc Xs
  have ha : 0 ≤ R.params.coupling := by linarith [c.params_admissible.a_ge]
  rw [mixedDeriv_nearFitSum c hη₀ (by omega), abs_mul, abs_of_nonneg ha]
  change R.params.coupling * |∑ d ∈ s.nearBonds, f d| ≤ _
  unfold alignmentExpansionBound; split_ifs with hd
  · refine mul_le_mul_of_nonneg_left ?_ ha
    let y := parentBlock R.params.side (cc i).1
    let B := (Finset.univ.filter fun z => TorusFields.supDist z y ≤ 6) ×ˢ (Finset.univ : Finset (Fin 4))
    have e : ∑ d ∈ s.nearBonds ∩ B, f d = ∑ d ∈ s.nearBonds, f d := by
      refine Finset.sum_subset Finset.inter_subset_left fun d h₁ h₂ => Classical.byContradiction fun hn => h₂ ?_
      have h := NearFits.supDist_parentBlock_le_of_near c (site_near_of_mixedDeriv_ne_zero c (d := d) hn i)
      rw [TorusFields.supDist_comm] at h
      exact Finset.mem_inter.mpr ⟨h₁, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Finset.mem_univ _⟩⟩
    rw [← e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul (s.nearBonds ∩ B) (fun d => |f d|) Kf fun d hd =>
      hK n d.1 d.2 (s.coarse d.1 d.2) (s.chartedFieldAt η₀)
        (half_le_norm_plainContourAverage c hη₀ (e := d) (Finset.mem_inter.mp hd).1) hk cc Xs hX).trans ?_)
    rw [nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right ?_ hKf
    have hb : (s.nearBonds ∩ B).card ≤ (2 * 6 + 1) ^ 4 * 4 := by
      refine (Finset.card_le_card Finset.inter_subset_right).trans ?_
      unfold B; rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (TorusFields.card_supDist_ball_le y 6)
    exact (Nat.cast_le.mpr hb).trans (by norm_num)
  · suffices ∑ d ∈ s.nearBonds, f d = 0 by rw [this, abs_zero, mul_zero]
    refine Finset.sum_eq_zero fun d _ => Classical.byContradiction fun hn => hd ?_
    have H := site_near_of_mixedDeriv_ne_zero c (d := d) hn
    refine (TorusFields.supDist_triangle (cc i).1 (blockCentreSite R.params.side d.1) (cc j).1).trans ?_
    rw [TorusFields.supDist_comm (cc i).1]; exact (Nat.add_le_add (H i) (H j)).trans (by omega)
end CostDerivatives
end Derivatives
namespace ClusterExpansionOfAStep
section Comparison
open BlockAverages TorusFields StepSettings StepSettings.ChartSetting CostDerivatives FreeBondMoves FreeBonds WideCharts
  WideChartFloor LevelAction QuaternionLogarithm ColdStepAtMirrorFrames
theorem areUnitVectors_single {p : imaginaryQuaternions} (hp : ‖p‖ = 1) : AreUnitVectors ![p] :=
  fun l => by fin_cases l; exact hp
theorem areUnitVectors_pair {p q : imaginaryQuaternions} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    AreUnitVectors ![p, q] := fun l => by
  fin_cases l
  · exact hp
  · exact hq
theorem actionError_le {δ C ε A x : ℝ} {r k : ℕ} (hC : 0 ≤ C)
    (hε : 2 * C * ((r : ℝ) + 1) ^ 4 * Real.exp (-δ * r / 16) ≤ ε) (hA : A ≤ 2 * C * ((r : ℝ) + 1) ^ 4)
    (hx : x ≤ -δ * r / 16 + -(δ / 4) * k) : A * Real.exp x ≤ ε * Real.exp (-(δ / 4) * k) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hε (Real.exp_pos _).le)
  rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
  exact mul_le_mul hA (Real.exp_le_exp.mpr hx) (Real.exp_pos _).le (by positivity)
theorem mul_exp_le_of_near {δ C ε : ℝ} {r k : ℕ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hε : 2 * C * ((r : ℝ) + 1) ^ 4 * Real.exp (-δ * r / 16) ≤ ε) (hk : 4 * k + 4 ≤ r) :
    C * ((r : ℝ) + 1) ^ 4 * Real.exp (-δ * r / 8) ≤ ε * Real.exp (-(δ / 4) * k) := by
  have hk' : (4 : ℝ) * k ≤ r := by exact_mod_cast (show 4 * k ≤ r by omega)
  exact actionError_le hC hε (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (by linarith only [mul_le_mul_of_nonneg_left hk' hδ.le])
theorem isNearFree_of_supDist_le {b₀ : TorusBond (n * R.params.side)} (hb : b₀ ∈ s.free)
    {y : TorusSite (n * R.params.side)} {i : Fin 4} (hy : _root_.YangMills.Construction.TorusFields.supDist y b₀.1 ≤ 2 * R.range) : s.IsNearFree (y, i) :=
  ⟨b₀, hb, by
    show _root_.YangMills.Construction.TorusFields.supDist b₀.1 y ≤ 2 * R.range + 2
    rw [_root_.YangMills.Construction.TorusFields.supDist_comm]
    omega⟩
theorem abs_mixedDeriv_sub_of_agree (c : s.ChainContext δ lam σA cg N)
    {C : ℝ} (hF : ActionDerivativeBounds R.params.coupling δ σA C R.params.side) (hC : 0 ≤ C)
    {η : FreeCoords s.free} (hη : s.InBalls η) {W : TorusField (n * R.params.side)}
    (hreg : IsRegularRegion s.sitesUnderRegion 1024) (hcold : IsColdOn σA s.sitesUnderRegion W)
    (b : s.free) {m : ℕ} (hm4 : 4 ≤ m) (hmr : m ≤ R.range)
    (hbox : ∀ y i, TorusFields.supDist y b.1.1 ≤ 2 * m → s.chartedFieldAt η y i = W y i)
    (k : ℕ) (B : Fin k → TorusBond (n * R.params.side)) (X : Fin k → imaginaryQuaternions)
    (hk : 1 ≤ k) (hk' : k ≤ 2) (hX : AreUnitVectors X) (hB : ∀ l, 4 * TorusFields.supDist (B l).1 b.1.1 + 4 ≤ m) :
    |mixedDeriv (actionAtLevel R.params.coupling R.params.side R.depth s.coolRegion) (s.chartedFieldAt η) B X -
      mixedDeriv (actionAtLevel R.params.coupling R.params.side R.depth s.sitesUnderRegion) W B X| ≤
      C * ((m : ℝ) + 1) ^ 4 * Real.exp (-δ * m / 8) := by
  have hagree (y) (hy : TorusFields.supDist y b.1.1 ≤ 2 * m) : y ∈ s.coolRegion ↔ y ∈ s.sitesUnderRegion := by
    rw [_root_.YangMills.Construction.TorusFields.supDist_comm] at hy
    have h : TorusFields.supDist b.1.1 y ≤ 3 * R.range := by omega
    exact iff_of_true (mem_coolRegion_of_near_free c.admissible c.large_range b.2 h)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, parentBlock_mem_region_of_near_free c.admissible c.large_range b.2 h⟩)
  by_cases hsm : 2 * m + 2 < n * R.params.side
  · exact (hF R.depth (n * R.params.side) c.sixtyFour_le_mul_side s.coolRegion _
      (isRegularRegion_coolRegion c.complement_regular c.params_admissible s)
      (isColdOn_chartedFieldAt c hη)).2.2 s.sitesUnderRegion W b.1.1 m hreg hcold hsm
      hagree (fun y i hy _ => hbox y i hy) k B X hk hk' hX hB
  have hall (y) : TorusFields.supDist y b.1.1 ≤ 2 * m := by
    have := ClusterExpansionOfAStep.supDist_le_half_card y b.1.1; omega
  have e : s.coolRegion = s.sitesUnderRegion := Finset.ext fun y => hagree y (hall y)
  have f : s.chartedFieldAt η = W := funext fun y => funext fun i => hbox y i (hall y)
  rw [e, f, sub_self, abs_zero]; positivity
variable {C : ℝ} {σ' : ℝ} {w : WideCharts.FrameCoords R n}
theorem abs_second_mixed_action_le (c : s.ChainContext δ lam σA cg N)
    (hF : ActionDerivativeBounds R.params.coupling δ σA C R.params.side) (hC : 0 ≤ C)
    (b b' : s.free) (u u' : imaginaryQuaternions) (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    {Y : Finset (TorusSite (n * R.params.side))} {W : TorusField (n * R.params.side)}
    (hy : IsRegularRegion Y 1024) (hw : IsColdOn σA Y W) :
    |mixedDeriv (actionAtLevel R.params.coupling R.params.side R.depth Y) W
      ![(b : TorusBond (n * R.params.side)), (b' : TorusBond (n * R.params.side))]
      ![u, u']| ≤ C * Real.exp (-δ * TorusFields.supDist b.1.1 b'.1.1) := by
  have hδ : 0 < δ := c.chain.1
  have h := (hF R.depth (n * R.params.side) c.sixtyFour_le_mul_side Y W hy hw).2.1 2
    ![(b : TorusBond (n * R.params.side)), (b' : TorusBond (n * R.params.side))]
    ![u, u'] (by norm_num) (by norm_num) (areUnitVectors_pair hu hu')
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hδ.le)
  exact_mod_cast (supDist_le_bondListSpread ![(b : TorusBond (n * R.params.side)), b'] 0 1 :
    TorusFields.supDist b.1.1 b'.1.1 ≤ _)
variable (c : s.ChainContext δ lam σA cg N)
    (hF : ActionDerivativeBounds R.params.coupling δ σA C R.params.side) (hC : 0 ≤ C)
    (hm : s.MinimizerData lam σA (N 0) σ' w) {η₀ : FreeCoords s.free} (hη₀ : s.InBalls η₀) {ε : ℝ}
    (hε : 2 * C * ((R.range : ℝ) + 1) ^ 4 * Real.exp (-δ * R.range / 16) ≤ ε)
include c hF hC hm η₀ hη₀ ε hε
theorem abs_fderiv_sub_le (b : s.free) (u : imaginaryQuaternions) (hu : ‖u‖ = 1) :
    |fderiv ℝ (s.regionActionMoves η₀) 0 (Pi.single b u) - fderiv ℝ (s.coreActionMoves w η₀) 0 (Pi.single b u)| ≤
      ε := by
  have hδ : 0 < δ := c.chain.1
  have hbig := c.large_range.range_large
  rw [fderiv_alongMoves (contDiffThreeAt_action_coolRegion c hF hη₀),
    fderiv_alongMoves (contDiffThreeAt_action_sitesUnderRegion c hF hm hη₀)]
  have hcmp := abs_mixedDeriv_sub_of_agree c hF hC hη₀
    (isRegularRegion_sitesUnderRegion c.params_admissible s (topFrame_extent R n) hm.regular)
    (isColdOn_wideChartAt c hm hη₀) b (m := R.range) (by omega) le_rfl
    (fun y i hy => (torusChart_wideCoords c w η₀ (isNearFree_of_supDist_le b.2 hy)).symm)
    1 ![(b : TorusBond (n * R.params.side))] ![u] le_rfl (by norm_num) (areUnitVectors_single hu)
    (fun l => by
      fin_cases l
      simp only [Fin.zero_eta, Matrix.cons_val_zero, TorusFields.supDist_self]
      omega)
  refine hcmp.trans ?_; simpa using (mul_exp_le_of_near (k := 0) hδ hC hε (by omega) :)
theorem abs_second_fderiv_sub_le (b b' : s.free) (u u' : imaginaryQuaternions) (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) :
    |fderiv ℝ (fderiv ℝ (s.regionActionMoves η₀)) 0 (Pi.single b u) (Pi.single b' u') -
      fderiv ℝ (fderiv ℝ (s.coreActionMoves w η₀)) 0 (Pi.single b u) (Pi.single b' u')| ≤
      ε * Real.exp (-(δ / 4) * _root_.YangMills.Construction.TorusFields.supDist b.1.1 b'.1.1) := by
  have hδ : 0 < δ := c.chain.1
  have hbig := c.large_range.range_large
  have hreg := isRegularRegion_sitesUnderRegion c.params_admissible s (topFrame_extent R n) hm.regular
  have hcold := isColdOn_wideChartAt c hm hη₀
  rw [second_fderiv_alongMoves (contDiffThreeAt_action_coolRegion c hF hη₀),
    second_fderiv_alongMoves (contDiffThreeAt_action_sitesUnderRegion c hF hm hη₀)]
  by_cases hcl : 4 * TorusFields.supDist b.1.1 b'.1.1 + 4 ≤ R.range
  · have hcmp := abs_mixedDeriv_sub_of_agree c hF hC hη₀ hreg hcold b (m := R.range) (by omega) le_rfl
      (fun y i hy => (torusChart_wideCoords c w η₀ (isNearFree_of_supDist_le b.2 hy)).symm)
      2 ![(b : TorusBond (n * R.params.side)), (b' : TorusBond (n * R.params.side))]
      ![u, u'] (by norm_num) le_rfl
      (areUnitVectors_pair hu hu') (fun l => by
        fin_cases l
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, _root_.YangMills.Construction.TorusFields.supDist_self]
          omega
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [_root_.YangMills.Construction.TorusFields.supDist_comm]
          exact hcl)
    exact hcmp.trans (mul_exp_le_of_near hδ hC hε hcl)
  · have hc := abs_second_mixed_action_le c hF hC b b' u u' hu hu'
      (isRegularRegion_coolRegion c.complement_regular c.params_admissible s) (isColdOn_chartedFieldAt c hη₀)
    have hw := abs_second_mixed_action_le c hF hC b b' u u' hu hu' hreg hcold
    refine (abs_sub _ _).trans ((add_le_add hc hw).trans ?_); rw [← two_mul, ← mul_assoc]
    have hr : (R.range : ℝ) ≤ 12 * TorusFields.supDist b.1.1 b'.1.1 := by
      exact_mod_cast (show R.range ≤ 12 * TorusFields.supDist b.1.1 b'.1.1 by omega)
    exact actionError_le hC hε (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
      (by linarith only [mul_le_mul_of_nonneg_left hr hδ.le])
end Comparison
open scoped Classical
open BlockAverages FiniteDifferences LumpContours HoleSavings StepSettings RenormalizationStepParameters StepCosts QuaternionLogarithm
  FreeBondCharts FreeBondMoves CostDerivatives WideCharts WideChartFloor TorusFields TorusLumps LineCalculus
def ChartTranslateBounds (Cm : ℝ) : Prop :=
  ∀ w : imaginaryQuaternions, ‖(w : ℍ[ℝ])‖ ≤ 1 → (∀ v, ‖fderiv ℝ (BondCoordinates.bondLogMove w 1) 0 v‖ ≤ Cm * ‖v‖) ∧
    ∀ v v', ‖fderiv ℝ (fderiv ℝ (BondCoordinates.bondLogMove w 1)) 0 v v'‖ ≤ Cm * ‖v‖ * ‖v'‖
theorem abs_add_le_add {A B a b : ℝ} (ha : |A| ≤ a) (hb : |B| ≤ b) : |A + B| ≤ a + b :=
  (abs_add_le _ _).trans (add_le_add ha hb)
theorem add_add_sub_add_add_eq (a1 a2 a3 b1 b2 b3 : ℝ) : a1 + a3 + (b1 + b3) - (a2 + a3 + (b2 + b3)) = (a1 - a2) + (b1 - b2) := by ring
theorem half_mul_le_of_abs_sub_le {X Y l t : ℝ} (h : |X - Y| ≤ l / 2 * t) (h2 : l * t ≤ Y) : l / 2 * t ≤ X := by
  linarith [(abs_le.mp h).1]
variable {CA Cm Kf σ' : ℝ} {w : WideCharts.FrameCoords R n}
theorem norm_coordinates_le_one (c : s.ChainContext δ lam σA cg N) (d : s.MinimizerData lam σA (N 0) σ' w)
    {η₀ : FreeCoords s.free} (hη₀ : s.InBalls η₀) (b : s.free) :
    ‖((s.coordinates η₀ b.1 : imaginaryQuaternions) : ℍ[ℝ])‖ ≤ 1 := by
  have hc := (mem_chordBonds_of_isNearFree c (isNearFree_of_mem_free b.2) (not_isBlockTreeBond_of_mem_free c _ b.2)).2
  have h := norm_wideCoords_le_anchor c d hη₀ b.1 hc
  rw [wideCoords_eq_coordinates_of_mem_free c w η₀ b.2] at h; exact h.trans c.chain.2.2.2.2.1
theorem contDiffAt_regionActionMoves (c : s.ChainContext δ lam σA cg N)
    (hF : ActionDerivativeBounds R.params.coupling δ σA CA R.params.side) {η₀ : FreeCoords s.free}
    (hη₀ : s.InBalls η₀) : ContDiffAt ℝ 3 (s.regionActionMoves η₀) 0 :=
  contDiffAt_alongMoves _ (contDiffThreeAt_action_coolRegion c hF hη₀)
theorem contDiffAt_nearFitMoves (c : s.ChainContext δ lam σA cg N) {η₀ : FreeCoords s.free} (hη₀ : s.InBalls η₀) :
    ContDiffAt ℝ 3 (s.nearFitMoves η₀) 0 := contDiffAt_alongMoves _ (contDiffThreeAt_nearFitSum c hη₀)
omit [NeZero n] in
theorem contDiffAt_of_eventuallyEq_moves {u : FreeCoords s.free → ℝ} {f g : (s.free → imaginaryQuaternions) → ℝ} {K : ℝ}
    {η₀ : FreeCoords s.free}
    (hu : u =ᶠ[𝓝 η₀] (fun a => K + (f a + g a)) ∘ leftMoveCoords s.free (fun b => s.coordinates η₀ b.1) (fun _ => 1) η₀) (hf : ContDiffAt ℝ 3 f 0)
    (hg : ContDiffAt ℝ 3 g 0) : ContDiffAt ℝ 3 u η₀ := by
  have hs : ContDiffAt ℝ 3 (fun a => K + (f a + g a)) (leftMoveCoords s.free (fun b => s.coordinates η₀ b.1) (fun _ => 1) η₀ η₀) := by
    rw [leftMoveCoords_self]; exact contDiffAt_const.add (hf.add hg)
  exact (hs.comp η₀ (contDiffAt_leftMoveCoords _ _ _ η₀)).congr_of_eventuallyEq hu
theorem contDiffAt_costSum (hS : SharesSumToAction) (c : s.ChainContext δ lam σA cg N)
    (hF : ActionDerivativeBounds R.params.coupling δ σA CA R.params.side) {η₀ : FreeCoords s.free} (hη₀ : s.InBalls η₀) :
    ContDiffAt ℝ 3 s.costSum η₀ := by
  obtain ⟨K, hK⟩ := costSum_eventuallyEq_moves hS c hη₀
  exact contDiffAt_of_eventuallyEq_moves hK (contDiffAt_regionActionMoves c hF hη₀) (contDiffAt_nearFitMoves c hη₀)
noncomputable def costEntryBound (s : ChartSetting R n) (δ CA Cm Kf : ℝ) (b b' : s.free) : ℝ :=
  open Classical in
  Cm ^ 2 * (CA * Real.exp (-δ * _root_.YangMills.Construction.TorusFields.supDist b.1.1 b'.1.1) +
      alignmentExpansionBound R.params.side R.params.coupling Kf (b : TorusBond (n * R.params.side)) b') +
    if b = b' then Cm * (CA + R.params.coupling * (4 * 13 ^ 4 * Kf)) else 0
noncomputable def costDecayConstant (a δ CA Cm Kf : ℝ) (L : ℕ) : ℝ :=
  Cm ^ 2 * (CA + a * (4 * 13 ^ 4 * Kf) * Real.exp (δ * (10 * L))) + Cm * (CA + a * (4 * 13 ^ 4 * Kf))
theorem costEntryBound_le (s : ChartSetting R n) {δ CA Cm Kf : ℝ}
    (hδ : 0 < δ) (ha : 0 ≤ R.params.coupling) (hCA : 0 ≤ CA) (hKf : 0 ≤ Kf) (hCm : 0 ≤ Cm) (b b' : s.free) :
    costEntryBound s δ CA Cm Kf b b' ≤ costDecayConstant R.params.coupling δ CA Cm Kf R.params.side *
      Real.exp (-δ * TorusFields.supDist b.1.1 b'.1.1) := by
  unfold costEntryBound costDecayConstant; rw [add_mul, mul_assoc (Cm ^ 2), add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (sq_nonneg _)) ?_
  · unfold alignmentExpansionBound; split_ifs with h
    · have h' : (TorusFields.supDist b.1.1 b'.1.1 : ℝ) ≤ 10 * R.params.side := by exact_mod_cast h
      rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by nlinarith))
    · positivity
  · split_ifs with h
    · subst b'; simp [TorusFields.supDist_self]
    · positivity
variable (hS : SharesSumToAction) (hC : WholeCellCostEqualsMinimalAction)
variable (hA : ActionAtLevelIsCutAction) (c : s.ChainContext δ lam σA cg N)
variable (hF : ActionDerivativeBounds R.params.coupling δ σA CA R.params.side) (hCA : 0 ≤ CA)
variable (hK : AlignmentDerivativeBounds R.params.side Kf) (hKf : 0 ≤ Kf)
variable (d : s.MinimizerData lam σA (N 0) σ' w) (hM : ChartTranslateBounds Cm) (hCm : 0 ≤ Cm)
variable {η₀ : FreeCoords s.free} (hη₀ : s.InBalls η₀)
include c hF hK hKf η₀ hη₀ in
theorem abs_fderiv_moves_sum_le (b : s.free) (x : imaginaryQuaternions) (hx : ‖x‖ = 1) :
    |fderiv ℝ (s.regionActionMoves η₀) 0 (Pi.single b x) + fderiv ℝ (s.nearFitMoves η₀) 0 (Pi.single b x)| ≤
      CA + R.params.coupling * (4 * 13 ^ 4 * Kf) := by
  rw [fderiv_alongMoves (contDiffThreeAt_action_coolRegion c hF hη₀),
    fderiv_alongMoves (contDiffThreeAt_nearFitSum c hη₀)]
  refine abs_add_le_add ?_ ?_
  · simpa [LevelAction.bondListSpread_of_fin_one] using
      (hF R.depth (n * R.params.side) c.sixtyFour_le_mul_side s.coolRegion _
        (FreeBonds.isRegularRegion_coolRegion c.complement_regular c.params_admissible s)
        (isColdOn_chartedFieldAt c hη₀)).2.1 1 ![(b : TorusBond (n * R.params.side))] ![x] le_rfl
          (by norm_num) (areUnitVectors_single hx)
  · simpa [alignmentExpansionBound, TorusFields.supDist_self] using
      abs_mixedDeriv_nearFitSum_le c hK hKf hη₀ (by norm_num)
        ![(b : TorusBond (n * R.params.side))] (areUnitVectors_single hx) 0 0
include hS c hF hCA hK hKf d hM η₀ hη₀ in
theorem abs_second_fderiv_costSum_single_le (b b' : s.free) (X X' : ImaginaryCoord) (hX : ‖X‖ = 1) (hX' : ‖X'‖ = 1) :
    |fderiv ℝ (fderiv ℝ s.costSum) η₀ (Pi.single b X) (Pi.single b' X')| ≤ costEntryBound s δ CA Cm Kf b b' := by
  obtain ⟨K, hu⟩ := costSum_eventuallyEq_moves hS c hη₀
  have h1 := (contDiffAt_regionActionMoves c hF hη₀).of_le (m := 2) (by norm_num)
  have h3 := (contDiffAt_nearFitMoves c hη₀).of_le (m := 2) (by norm_num)
  have hl : ContDiffAt ℝ 2 (leftMoveCoords s.free (fun b => s.coordinates η₀ b.1) (fun _ => 1) η₀) η₀ :=
    (contDiffAt_leftMoveCoords _ _ _ η₀).of_le (by norm_num)
  rw [second_fderiv_apply_of_eventuallyEq_sum hu (leftMoveCoords_self _ _ _ η₀) h1 h3 hl]; unfold costEntryBound
  refine abs_second_leftMoveCoords_le s.free (fun i => s.coordinates η₀ i.1) (fun _ => 1) η₀
    (fun i => hM _ (norm_coordinates_le_one c d hη₀ i)) (fderiv ℝ (s.regionActionMoves η₀) 0 +
    fderiv ℝ (s.nearFitMoves η₀) 0) (fderiv ℝ (fderiv ℝ (s.regionActionMoves η₀)) 0 +
    fderiv ℝ (fderiv ℝ (s.nearFitMoves η₀)) 0) b b' X X' hX hX' (abs_fderiv_moves_sum_le c hF hK hKf hη₀ b) ?_
  intro u u' hu hu'; simp only [IsAddApply.add_apply]
  rw [second_fderiv_alongMoves (contDiffThreeAt_action_coolRegion c hF hη₀),
    second_fderiv_alongMoves (contDiffThreeAt_nearFitSum c hη₀)]
  exact abs_add_le_add (abs_second_mixed_action_le c hF hCA b b' u u' hu hu'
    (FreeBonds.isRegularRegion_coolRegion c.complement_regular c.params_admissible s) (isColdOn_chartedFieldAt c hη₀))
    (abs_mixedDeriv_nearFitSum_le c hK hKf hη₀ le_rfl
      ![(b : TorusBond (n * R.params.side)), (b' : TorusBond (n * R.params.side))] (areUnitVectors_pair hu hu') 0 1)
include hS c hF d hM η₀ hη₀ in
theorem exists_fderiv_costSum_single (b : s.free) (X : ImaginaryCoord) (hX : ‖X‖ = 1) :
    ∃ x : imaginaryQuaternions, ‖x‖ ≤ Cm ∧ fderiv ℝ s.costSum η₀ (Pi.single b X) =
      fderiv ℝ (s.regionActionMoves η₀) 0 (Pi.single b x) + fderiv ℝ (s.nearFitMoves η₀) 0 (Pi.single b x) := by
  obtain ⟨K, hu⟩ := costSum_eventuallyEq_moves hS c hη₀
  have h1 := (contDiffAt_regionActionMoves c hF hη₀).differentiableAt (by norm_num)
  have h3 := (contDiffAt_nearFitMoves c hη₀).differentiableAt (by norm_num)
  have hl := (contDiffAt_leftMoveCoords s.free (fun b => s.coordinates η₀ b.1) (fun _ => 1) η₀).differentiableAt (by norm_num)
  rw [LineCalculus.fderiv_of_eventuallyEq_comp hu (by
    rw [leftMoveCoords_self]; exact (differentiableAt_const K).add (h1.add h3)) hl,
    leftMoveCoords_self, fderiv_const_add_add_eq K h1 h3, ContinuousLinearMap.comp_apply, fderiv_leftMoveCoords_single]
  refine ⟨_, ?_, rfl⟩; simpa only [hX, mul_one] using (hM _ (norm_coordinates_le_one c d hη₀ b)).1 X
include hS c hF hCA hK hKf d hM η₀ hη₀ in
theorem abs_fderiv_costSum_single_le (b : s.free) (X : ImaginaryCoord) (hX : ‖X‖ = 1) :
    |fderiv ℝ s.costSum η₀ (Pi.single b X)| ≤ Cm * (CA + R.params.coupling * (4 * 13 ^ 4 * Kf)) := by
  obtain ⟨x, hx, he⟩ := exists_fderiv_costSum_single hS c hF d hM hη₀ b X hX; rw [he, mul_comm Cm]
  refine (UnitSphereBounds.abs_linear_single_le (fderiv ℝ (s.regionActionMoves η₀) 0 + fderiv ℝ (s.nearFitMoves η₀) 0) b
    (abs_fderiv_moves_sum_le c hF hK hKf hη₀ b) x).trans (mul_le_mul_of_nonneg_left hx ?_)
  have ha : 0 ≤ R.params.coupling := by linarith [c.params_admissible.a_ge]
  positivity
theorem sum_exp_neg_mul_supDist_subtype_le {m : ℕ} [NeZero m] {β : ℝ} (hβ : 0 < β) (z : TorusSite m)
    (I : Finset (TorusBond m)) :
    ∑ b : I, Real.exp (-β * _root_.YangMills.Construction.TorusFields.supDist z b.1.1) ≤ 4 * (2 / (1 - Real.exp (-β / 4))) ^ 4 := by
  let f := fun y : TorusSite m => Real.exp (-β * TorusFields.supDist y z)
  have h : ∑ b : I, Real.exp (-β * TorusFields.supDist z b.1.1) = ∑ b ∈ I, f b.1 := by
    simpa only [f, TorusFields.supDist_comm z] using (Finset.sum_coe_sort I fun b => f b.1)
  rw [h]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)).trans ?_
  rw [TorusFields.sum_bonds_fst_eq_four_mul f]
  exact mul_le_mul_of_nonneg_left (sum_exp_neg_mul_supDist_le hβ z) (by norm_num)
include hS hC hA c hF hCA d hM hCm η₀ hη₀ in
theorem hessian_costSum_ge {ε : ℝ} (hε : 2 * CA * ((R.range : ℝ) + 1) ^ 4 * Real.exp (-δ * R.range / 16) ≤ ε)
    (hfl : ε * (4 * (2 / (1 - Real.exp (-(δ / 4) / 4))) ^ 4 * Cm ^ 2 + Cm) ≤ lam / 2) (v : FreeCoords s.free) :
    lam / 2 * ∑ b, ‖v b‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ s.costSum) η₀ v v := by
  have hδ : 0 < δ := c.chain.1
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  obtain ⟨K₁, hu₁⟩ := costSum_eventuallyEq_moves hS c hη₀
  obtain ⟨K₂, hu₂⟩ := wideChartEnergy_eventuallyEq_moves hC hA c w η₀
  have s1 := contDiffAt_regionActionMoves c hF hη₀
  have s2 : ContDiffAt ℝ 3 (s.coreActionMoves w η₀) 0 :=
    contDiffAt_alongMoves _ (contDiffThreeAt_action_sitesUnderRegion c hF d hη₀)
  have s3 := contDiffAt_nearFitMoves c hη₀
  have c2 : ContDiffAt ℝ 2 (s.wideChartEnergy w η₀) η₀ := (contDiffAt_of_eventuallyEq_moves hu₂ s2 s3).of_le (by norm_num)
  have hl : ContDiffAt ℝ 2 (leftMoveCoords s.free (fun b => s.coordinates η₀ b.1) (fun _ => 1) η₀) η₀ :=
    (contDiffAt_leftMoveCoords _ _ _ η₀).of_le (by norm_num)
  have d2 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hlow := hessian_wideChartEnergy_ge c d hη₀ v; rw [second_deriv_along_line c2] at hlow
  refine half_mul_le_of_abs_sub_le ?_ hlow
  -- Bound the change of Hessian in the original coordinates, one entry at a time.
  let B := fderiv ℝ (fderiv ℝ s.costSum) η₀ - fderiv ℝ (fderiv ℝ (s.wideChartEnergy w η₀)) η₀
  let M (b b' : s.free) := Cm ^ 2 * (ε * Real.exp (-(δ / 4) * TorusFields.supDist b.1.1 b'.1.1)) +
    if b = b' then Cm * ε else 0
  change |B v v| ≤ _; rw [UnitSphereBounds.bilinear_eq_sum_single]
  refine FinitePowerEstimates.abs_sum_sum_le_of_row_bound (K := M) (g := fun b => ‖v b‖) ?_ ?_ ?_ ?_
  · intro b b'; unfold M
    split_ifs <;> positivity
  · intro b b'; simp only [M, TorusFields.supDist_comm, eq_comm]
  · intro b; simp only [M, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hr := sum_exp_neg_mul_supDist_subtype_le (β := δ / 4) (by positivity) b.1.1 s.free
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hε0) (sq_nonneg Cm)) le_rfl) ?_
    linarith only [hfl]
  · refine @fun b b' => UnitSphereBounds.abs_bilinear_single_le B b b' ?_ _ _
    intro X X' hX hX'; simp only [B, _root_.sub_apply]
    rw [second_fderiv_apply_of_eventuallyEq_sum hu₁ (leftMoveCoords_self _ _ _ η₀) (s1.of_le d2) (s3.of_le d2) hl,
      second_fderiv_apply_of_eventuallyEq_sum hu₂ (leftMoveCoords_self _ _ _ η₀) (s2.of_le d2) (s3.of_le d2) hl,
      add_add_sub_add_add_eq]
    letI : NormedAddCommGroup (s.free → imaginaryQuaternions) := inferInstance
    exact abs_second_leftMoveCoords_le s.free (fun i => s.coordinates η₀ i.1) (fun _ => 1) η₀ (fun i => hM _
      (norm_coordinates_le_one c d hη₀ i)) (fderiv ℝ (s.regionActionMoves η₀) 0 - fderiv ℝ (s.coreActionMoves w η₀) 0)
      (fderiv ℝ (fderiv ℝ (s.regionActionMoves η₀)) 0 - fderiv ℝ (fderiv ℝ (s.coreActionMoves w η₀)) 0)

      b b' X X' hX hX' (abs_fderiv_sub_le c hF hCA d hη₀ hε b)
      (abs_second_fderiv_sub_le c hF hCA d hη₀ hε b b')
end ClusterExpansionOfAStep
end YangMills.Construction
end
