import Solution.PolymerEstimates.Bulk  import Solution.Geometry.Minimizers.TorusMinimum
/-! A minimizer on any set of cells can be chosen in axial gauge at each lower layer. Choosing both minimizers this way lets us compare the links themselves, and splicing preserves this common gauge. -/  noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.RG  open Construction TorusFields FrameTorusAction Blocking ColourTowerOfAFrame  section  open BlockAverages (BlockFrame innerBonds refineSite)  open scoped Classical  variable {S : SimpleModel} {n : ℕ} [NeZero n] {F : BlockFrame} {k : ℕ}
def trialCost (S : SimpleModel) (a : ℝ) (A : Finset F.Cell) (R : ∀ j, gaugeFieldOn S F j) (t : ℕ) := minimalAction S a A 0 (R 0) + a * ∑ i ∈ Finset.range t, chainRow S A R i
theorem trialCost_next (S : SimpleModel) (a : ℝ) (A : Finset F.Cell) (R : ∀ j, gaugeFieldOn S F j) (t : ℕ) : trialCost S a A R (t+1) = trialCost S a A R t + a * chainRow S A R t := by rw [trialCost,trialCost,Finset.sum_range_succ,mul_add,add_assoc]
theorem trialCost_congr (S : SimpleModel) (a : ℝ) (A : Finset F.Cell) {R T : ∀ j, gaugeFieldOn S F j} (he : ∀ i ≤ k, R i = T i) : trialCost S a A R k = trialCost S a A T k := by rw [trialCost,trialCost,he 0 (Nat.zero_le _)]; refine congrArg (fun x => _ + a*x) (Finset.sum_congr rfl fun i hi => ?_); have hi' := Finset.mem_range.mp hi; rw [chainRow,chainRow,he i hi'.le,he (i+1) hi']
private theorem slice_at {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {g : X × Y → ℝ} (hg : Continuous g) (x : X) : Continuous fun y => g (x,y) := hg.comp (continuous_const.prodMk continuous_id)
theorem attained_row (S : SimpleModel) (a : ℝ) (A : Finset F.Cell) (V : gaugeFieldOn S F (k+1)) : ∃ W : gaugeFieldOn S F k, minimalAction S a A k W + a * ∑ c ∈ innerBonds A (k+1), blockFit S W V c = minimalAction S a A (k+1) V := by let f := fun W : gaugeFieldOn S F k => minimalAction S a A k W + a * ∑ c ∈ innerBonds A (k+1), blockFit S W V c; have hc (c : F.Site (k+1) × Fin 4) : Continuous fun W : gaugeFieldOn S F k => blockFit S W V c := slice_at (fit_continuous S (j:=k) (F:=F) c) V; have h : Continuous f := (minimalAction_continuous S a A k).add (continuous_const.mul (continuous_finsetSum _ fun c _ => hc c)); obtain ⟨W,_,hw⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty h.continuousOn; refine ⟨W,?_⟩; rw [minimalAction]; symm; apply IsLeast.csInf_eq; exact ⟨⟨W,rfl⟩,by rintro _ ⟨Y,rfl⟩; exact hw (Set.mem_univ Y)⟩
variable [NeZero F.blockSide]
omit [NeZero n] [NeZero F.blockSide] in
theorem period_previous (hk : k < F.top) (ht : ∀ i, F.period (k+1) i = n) : ∀ i, F.period k i = n * F.blockSide := by intro i; rw [← ht i]; unfold BlockFrame.period; rw [show F.top - k = F.top - (k+1) + 1 by omega, pow_succ, mul_assoc]
theorem tree_row (ho : Odd F.blockSide) (hn : 2 ≤ n) (hk : k < F.top) (ht : ∀ i, F.period (k+1) i = n) (S : SimpleModel) (a : ℝ) (A : Finset F.Cell) (V : gaugeFieldOn S F (k+1)) : ∃ W : gaugeFieldOn S F k, (∀ b : TorusBond (n*F.blockSide), b ∉ StepCosts.chartBonds F.blockSide n → W (siteOfTorusSite k b.1) b.2 = 1) ∧ minimalAction S a A k W + a * ∑ c ∈ innerBonds A (k+1), blockFit S W V c = minimalAction S a A (k+1) V := by
  obtain ⟨⟨W,hW⟩, hl⟩ := attained_row S a A V, period_previous hk ht; let U : S.Links (n*F.blockSide) := fun z => W (siteOfTorusSite k z); let g : F.Site k → S.D.G := fun x => treeGauge S F.blockSide U (TorusLumps.toTorusSite (n*F.blockSide) x); have hg (y) : g (refineSite y) = 1 := (by unfold g; rw [refine_to_torus hl ht,treeGauge_centre]); refine ⟨turn g W,(by rintro ⟨x,i⟩ hc; change g (siteOfTorusSite k x) * U x i * (g (siteOfTorusSite k x + BlockAverages.unitStep k i))⁻¹ = 1; unfold g; rw [toTorusSite_add hl,toTorusSite_siteOfTorusSite hl,toTorusSite_unitStep hl, treeGauge_step ho hn U x i hc,mul_inv_cancel]),?_⟩
  rw [minimal_turn S ho a _ hk.le]; have hu : turn (1 : F.Site (k+1) → S.D.G) V = V := by funext z i; simp [turn]
  simp only [(fun c => show blockFit S (turn g W) V c = blockFit S W V c by
    have h := block_turn S hk g 1 hg W V c
    rwa [hu] at h)]; exact hW
def AxialBelow (S : SimpleModel) (R : ∀ j, gaugeFieldOn S F j) (t : ℕ) := ∀ j < t, ∀ m [NeZero m], (∀ i, F.period (j+1) i = m) → ∀ b : TorusBond (m*F.blockSide), b ∉ StepCosts.chartBonds F.blockSide m → R j (siteOfTorusSite j b.1) b.2 = 1
/-- Attainment and simultaneous tree normalization for a restricted minimum. -/ theorem attained_cut (ho : Odd F.blockSide) (hn : 2 ≤ n) (hk : k ≤ F.top) (ht : ∀ i, F.period k i = n) (S : SimpleModel) (a : ℝ) (A : Finset F.Cell) (V : gaugeFieldOn S F k) : ∃ R : ∀ j, gaugeFieldOn S F j, R k = V ∧ AxialBelow S R k ∧ trialCost S a A R k = minimalAction S a A k V := by
  induction k generalizing n with
  | zero => let R : ∀ j, gaugeFieldOn S F j := Function.update (fun _ => 1) 0 V; have hR : R 0 = V := Function.update_self ..; exact ⟨R,hR,fun _ hj => False.elim (Nat.not_lt_zero _ hj),by simp [trialCost,hR]⟩
  | succ k ih =>
    obtain ⟨⟨W,hW,hmin⟩, hl⟩ := tree_row ho hn hk ht S a A V, period_previous hk ht; obtain ⟨Q,hQ,hax,hcost⟩ := ih (hn.trans (Nat.le_mul_of_pos_right n ho.pos)) (Nat.le_of_succ_le hk) hl W; let R : ∀ j, gaugeFieldOn S F j := Function.update Q (k+1) V; have hR : R (k+1) = V := Function.update_self ..; have he (i) (hi : i ≤ k) : R i = Q i := Function.update_of_ne (by omega) _ _; refine ⟨R,hR,?_,?_⟩
    · intro j hj m _ hm b hb; rw [he j (by omega)]; refine if heq : j = k then ?_ else hax j (by omega) m hm b hb
      · subst j; have e := (hm 0).symm.trans (ht 0); subst m; rw [hQ]; exact hW b hb
    rw [trialCost_next,trialCost_congr S a A he,hcost,chainRow,he k le_rfl,hQ,hR]; exact hmin
end  /-! Shares of the minimizing action with holes. Assign one quarter of a plaquette to each corner and half of a fit to each endpoint, then group these terms according to the enclosing cell in the top torus. -/  open TorusLumps (StepParameters thickening toTorusSite)  open BlockAverages (BlockFrame innerBonds innerPlaquettes plaquetteCorners plaquetteHolonomy enclosingCell)  open scoped Classical  variable (S : SimpleModel) {F : BlockFrame} {n : ℕ} [NeZero n]
def trialShare (a : ℝ) (A : Finset F.Cell) (R : ∀ j, gaugeFieldOn S F j) (y : TorusSite n) := (∑ p ∈ innerPlaquettes A 0, (∑ x ∈ plaquetteCorners p, if toTorusSite n (enclosingCell x) = y then (1/4 : ℝ) else 0) * (1 - S.model.normalizedRealTrace (plaquetteHolonomy (R 0) p))) +
    a * ∑ j ∈ Finset.range F.top, ∑ c ∈ innerBonds A (j+1), ((if toTorusSite n (enclosingCell c.1) = y then (1/2 : ℝ) else 0) +
       (if toTorusSite n (enclosingCell (c.1 + BlockAverages.unitStep (j+1) c.2)) = y
        then (1/2 : ℝ) else 0)) * blockFit S (R j) (R (j+1)) c
theorem sum_trialShare (a : ℝ) (A : Finset F.Cell) (R : ∀ j, gaugeFieldOn S F j) (hp : ∀ i, F.period 0 i ≠ 1) : ∑ y : TorusSite n, trialShare S a A R y = trialCost S a A R F.top := by
  unfold trialShare trialCost chainRow; rw [minimalAction,Finset.sum_add_distrib,← Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ (congrArg (a * ·) ?_)
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p h => ?_; rw [← Finset.sum_mul,Finset.sum_comm]; have hc := BlockAverages.MinimalCellShareSum.card_plaquetteCorners hp p.1 (ne_of_lt (Finset.mem_filter.mp h).2.1); norm_num [hc]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => by rw [← Finset.sum_mul,Finset.sum_add_distrib]; norm_num
/-- Parametrize the compact target by the Cantor set. The least parameter in any nonempty fibre is measurable since its sublevel sets are closed. -/ theorem measurable_closed_choice {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y] (P : X → Y → Prop) (hc : IsClosed {w : X × Y | P w.1 w.2}) (he : ∀ x, ∃ y, P x y) : ∃ f : X → Y, Measurable f ∧ ∀ x, P x (f x) := by
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y; obtain ⟨q,hq,honto⟩ := exists_nat_bool_continuous_surjective_of_compact Y; let g := q ∘ cantorSetHomeomorphNatToBool; have hg : Continuous g := hq.comp cantorSetHomeomorphNatToBool.continuous; have hs : Function.Surjective g := honto.comp cantorSetHomeomorphNatToBool.surjective; let : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet; have graph : IsClosed {w : X × cantorSet | P w.1 (g w.2)} := hc.preimage (continuous_fst.prodMk (hg.comp continuous_snd))
  choose f hf hm using (fun (x : X) => show ∃ c : cantorSet, P x (g c) ∧ ∀ d : cantorSet, P x (g d) → (c:ℝ) ≤ (d:ℝ) by
    obtain ⟨hd, ⟨y,h⟩⟩ := (graph.preimage (continuous_const.prodMk continuous_id) : IsClosed {d : cantorSet | P x (g d)}), he x; obtain ⟨d,rfl⟩ := hs y; obtain ⟨u,hu,hmin⟩ := hd.isCompact.exists_isMinOn ⟨d,h⟩ continuous_subtypeVal.continuousOn
    exact ⟨u,hu,fun _ hv => hmin hv⟩)
  suffices hb : Measurable (fun x => (f x:ℝ)) from ⟨g ∘ f,hg.measurable.comp (show Measurable f from hb.subtype_mk),hf⟩
  refine measurable_of_Iic fun t => ?_; let H : Set (X × cantorSet) := {w | P w.1 (g w.2)} ∩ {w | (w.2 : ℝ) ≤ t}; have hH : IsClosed H := graph.inter (isClosed_le (continuous_subtypeVal.comp continuous_snd) continuous_const)
  suffices heq : (fun x => (f x:ℝ)) ⁻¹' Set.Iic t = Prod.fst '' H by rw [heq]; exact (isClosedMap_fst_of_compactSpace H hH).measurableSet
  ext x; exact ⟨(by intro h; exact ⟨(x,f x),⟨hf x,h⟩,rfl⟩), (by rintro ⟨⟨x',z⟩,⟨h,h'⟩,rfl⟩; exact (hm x' z h).trans h')⟩
local instance frameSite_countable (B : BlockFrame) (j : ℕ) : Countable (B.Site j) := by
  let : ∀ i, Countable (ZMod (B.period j i)) := fun i => by
    cases B.period j i with
    | zero => exact inferInstanceAs (Countable ℤ)
    | succ k => exact inferInstanceAs (Countable (Fin (k+1)))
  unfold BlockFrame.Site
  infer_instance
private theorem fit_term (j : ℕ) (c : F.Site (j+1) × Fin 4) : Continuous (fun R : ∀ i, gaugeFieldOn S F i => blockFit S (R j) (R (j+1)) c) := by have h := (fit_continuous (F:=F) (j:=j) S c).comp (show Continuous (fun R : ∀ i, gaugeFieldOn S F i => (R (j+1), R j)) from (continuous_apply (j+1)).prodMk (continuous_apply j)); dsimp only [Function.comp_def] at h; exact h
private def selects (a : ℝ) (A : Finset F.Cell) (R : S.Links n → ∀ j, gaugeFieldOn S F j) : Prop := Measurable R ∧ ∀ W, R W F.top = readAtLevel S F F.top W ∧ (∀ [NeZero F.blockSide], AxialBelow S (R W) F.top) ∧ trialCost S a A (R W) F.top = minimalAction S a A F.top (readAtLevel S F F.top W)
private theorem trialCost_continuous (a : ℝ) (A : Finset F.Cell) : Continuous fun R : ∀ j, gaugeFieldOn S F j => trialCost S a A R F.top := by unfold trialCost chainRow; refine Continuous.add ((minimalAction_continuous S a A 0).comp (continuous_apply 0)) ?_; exact Continuous.const_mul (continuous_finsetSum (Finset.range F.top) fun j _ => (continuous_finsetSum (innerBonds A (j+1)) fun c _ => fit_term S j c)) a
private theorem selector (a : ℝ) (A : Finset F.Cell) (ho : Odd F.blockSide) (hn : 2 ≤ n) (hp : ∀ i, F.period F.top i = n) : ∃ R, selects (n := n) S a A R := by
  let : SecondCountableTopology S.D.G := S.secondCountable; let : NeZero F.blockSide := ⟨ho.pos.ne'⟩; let Y := ∀ j, gaugeFieldOn S F j; have hV : Continuous (fun W : S.Links n => readAtLevel S F F.top W) := continuous_pi fun _ => continuous_pi fun _ => continuous_apply_apply _ _; refine measurable_closed_choice (fun (W : S.Links n) (R : Y) => R F.top = readAtLevel S F F.top W ∧ (∀ [NeZero F.blockSide], AxialBelow S R F.top) ∧ trialCost S a A R F.top = minimalAction S a A F.top (readAtLevel S F F.top W)) ?_ ?_
  · have hax : IsClosed {w : S.Links n × Y | ∀ [NeZero F.blockSide], AxialBelow S w.2 F.top} := by
      simp only [AxialBelow,Set.ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_eq ((continuous_apply_apply _ _).comp ((continuous_apply j).comp continuous_snd)) continuous_const
    exact (isClosed_eq ((continuous_apply F.top).comp continuous_snd) (hV.comp continuous_fst)).inter (hax.inter (isClosed_eq ((trialCost_continuous S a A).comp continuous_snd) (((minimalAction_continuous S a A F.top).comp hV).comp continuous_fst)))
  · intro W; obtain ⟨R,hR,hax,he⟩ := attained_cut ho hn le_rfl hp S a A (readAtLevel S F F.top W); exact ⟨R,hR,fun {_} => hax,he⟩
omit [NeZero n] in
private theorem trialShare_continuous (a : ℝ) (A : Finset F.Cell) (y : TorusSite n) : Continuous fun R => trialShare S a A R y := by unfold trialShare; exact Continuous.add (continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_const.sub (by refine S.trace_continuous.comp (BlockAverages.pathHolonomy_continuous_of_links (fun R : ∀ j, gaugeFieldOn S F j => R 0) (fun z i => (continuous_apply_apply z i).comp (continuous_apply 0)) [(p.2.1,true),(p.2.2,true),(p.2.1,false),(p.2.2,false)] p.1)))) (Continuous.const_mul (continuous_finsetSum (Finset.range F.top) fun j _ => (continuous_finsetSum (innerBonds A (j+1)) fun c _ => continuous_const.mul (fit_term S j c))) a)
def actionShare (a : ℝ) (L : ℕ) : ℕ → Finset (TorusSite n) → S.Links n → TorusSite n → ℝ
  | 0, D, W, y => ∑ p ∈ plaquettesIn D,
      (((plaquetteVertices p.1 p.2.1 p.2.2).count y : ℕ) : ℝ) / 4 * plaquetteEnergy S W p.1 p.2.1 p.2.2
  | k+1, D, W, y =>
    let F := torusFrame L k n; let A := cellsOfSites F D
    if h : ∃ R, selects (n := n) S a A R then trialShare S a A (h.choose W) y else 0
/-- The measurable choice used in the site shares also gives a trial in the tree gauge. Its cost can be compared to restrictions of this same trial. -/
theorem actionShare_succ (a : ℝ) {L : ℕ} [NeZero L] (ho : Odd L) (k : ℕ) (hn : 2 ≤ n) (D : Finset (TorusSite n)) (W : S.Links n) : let F := torusFrame L k n; let A := cellsOfSites F D
    let _ : NeZero F.blockSide := inferInstanceAs (NeZero L); ∃ X : ∀ j, gaugeFieldOn S F j, X F.top = readAtLevel S F F.top W ∧ AxialBelow S X F.top ∧ trialCost S a A X F.top = actionAtLevel S a L (k+1) D W ∧ ∀ y, actionShare S a L (k+1) D W y = trialShare S a A X y := by
  intro F A inst; have h := selector S a A ho hn (TopLevelSites.period_top_of_extent (fun _ => rfl)); obtain ⟨hW,hax,hmin⟩ := h.choose_spec.2 W; exact ⟨h.choose W,hW,hax,hmin,fun y => by rw [actionShare]; exact dite_eq_left h⟩
theorem sum_actionShare (a : ℝ) {L : ℕ} (ho : Odd L) (t : ℕ) (hn : 2 ≤ n) (D : Finset (TorusSite n)) (W : S.Links n) : ∑ y, actionShare S a L t D W y = actionAtLevel S a L t D W := by
  cases t with
  | zero => simp only [actionShare,actionAtLevel,wilsonAction]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_mul,← Finset.sum_div,← Nat.cast_sum,StepCosts.sum_list_counts]; simp [plaquetteVertices]
  | succ k =>
    let F := torusFrame L k n; have hL : Odd F.blockSide := ho; have : NeZero F.blockSide := ⟨hL.pos.ne'⟩; have hp : ∀ i, F.period 0 i ≠ 1 := fun i => by exact (show 1 < F.extent i * F.blockSide^(F.top-0) from (show 2 ≤ F.extent i from hn).trans (Nat.le_mul_of_pos_right _ (pow_pos hL.pos _))).ne'
    let _ : NeZero L := ⟨ho.pos.ne'⟩; obtain ⟨X,_,_,hx,hy⟩ := actionShare_succ S a ho k hn D W; simp only [hy]; exact (sum_trialShare S a _ X hp).trans hx
def cutShare (p : StepParameters) (t : ℕ) (W : S.Links n) (y : TorusSite n) := actionShare S p.coupling p.side t (Finset.univ \ thickening LumpContours.lumpRange (torusHotSites S p W)) W y
theorem sum_cutShare {p : StepParameters} (hp : p.Admissible) (t : ℕ) (hn : 2 ≤ n) (W : S.Links n) : ∑ y, cutShare S p t W y = cutAction S p t W := sum_actionShare S p.coupling hp.L_odd t hn _ W
theorem measurable_actionShare (a : ℝ) (L t : ℕ) (D : Finset (TorusSite n)) (y : TorusSite n) : Measurable (fun W => actionShare S a L t D W y) := by
  let : SecondCountableTopology S.D.G := S.secondCountable
  cases t with
  | zero => simp only [actionShare]; exact (continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_plaquetteEnergy p.1 p.2.1 p.2.2)).measurable
  | succ k =>
    let A := cellsOfSites (torusFrame L k n) D; by_cases h : ∃ R, selects (n := n) S a A R
    · { have hu (W : S.Links n) : actionShare S a L (k+1) D W y = trialShare S a A (h.choose W) y := (by rw [actionShare]; exact dite_eq_left h); simp only [hu]; exact (trialShare_continuous S a A y).measurable.comp h.choose_spec.1 }; · { simp only [(fun (W : S.Links n) => show actionShare S a L (k+1) D W y = 0 by rw [actionShare]; exact dite_eq_right h)]; exact measurable_const }
theorem measurable_cutShare (p : StepParameters) (t : ℕ) (y : TorusSite n) : Measurable (fun W : S.Links n => cutShare S p t W y) := by refine MeasurableFibres.measurable_of_eqOn_fibres (torusHotSites (m:=n) S p) (fun d => measurableSet_torusHotLumps S p fun H => H.biUnion id = d) ?_; intro W₀; let A := Finset.univ \ thickening LumpContours.lumpRange (torusHotSites S p W₀); refine ⟨fun W => actionShare S p.coupling p.side t A W y, measurable_actionShare S p.coupling p.side t A y,?_⟩; intro W h; unfold cutShare; rw [h]
