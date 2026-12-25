import Solution.PolymerEstimates.FitExchange  import Solution.GaugeFixing.CutShare
/-! The logarithmic weight in the open coordinates of a record. The fine action is distributed using its actual holes. Each free bond pays its own Haar normalization and no such term is paid on a stored bond. -/  noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.RG.LocalRecords  section  open Construction TorusFields Blocking MeasureTheory  open TorusLumps (IsBlockTorusSide parentBlock sitesInBlocks)  open StepSetup (mirrorFrames)  open ColdStepAtMirrorFrames GaugeDatum.ExponentialLocalCharts  open scoped Classical ENNReal RealInnerProductSpace
variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n]
def openCentre (hp : R.params.Admissible) (V : S.Links n) (q : CoarseState R n) : openBonds V q → S.D.traceLieAlgebra := fun c => mirrorFrames hp n V c.val
def openField (hp : R.params.Admissible) (V : S.Links n) (q : CoarseState R n) (η : openBonds V q → S.D.traceLieAlgebra) : S.Links (n*R.params.side) := fieldOfFree V q.storedField (openBonds V q) (fun c => expToGroup ((η + openCentre hp V q) c))
def openRadial (V : S.Links n) (q : CoarseState R n) (η : openBonds V q → S.D.traceLieAlgebra) := ∏ c, cutoffFactor R.ballRadius R.barrierFn ‖η c‖
def baseLog (V : S.Links n) (q : CoarseState R n) (W : S.Links (n*R.params.side)) (c : TorusBond n) : ℝ := Real.log (S.D.linkDensity (R.params.coupling*R.coupling) (mean S R.params (hot S R.params W) (recordBase q) c W) (V c.1 c.2))
def openPhase (hp : R.params.Admissible) (vol : ℝ) (V : S.Links n) (q : CoarseState R n) (y : TorusSite n) (η : openBonds V q → S.D.traceLieAlgebra) := let W := openField hp V q η
  (∑ z ∈ sitesInBlocks R.params.side {y}, (-R.coupling * cutShare S R.params R.depth W z + R.siteDensity _ z W q.labelSet q.labeling)) + (∑ c : TorusBond n with c.1 = y, baseLog V q W c) +
    ∑ c : openBonds V q with parentBlock R.params.side c.val.1 = y,
      (S.D.logJacobian ((η + openCentre hp V q) c) - Real.log vol)
variable {hp : R.params.Admissible} {hc : IsCutoff R.ballRadius R.barrierFn} {V : S.Links n} {q : CoarseState R n}
local notation "Z" => openBonds V q
local notation "X" => openCentre hp V q
local notation "L" => R.params.side
theorem sum_openPhase (hn : 2 ≤ n) (vol : ℝ) (η : Z → S.D.traceLieAlgebra) : let W := openField hp V q η
    (∑ y, openPhase hp vol V q y η) = -R.coupling * cutAction S R.params R.depth W + (∑ z, R.siteDensity _ z W q.labelSet q.labeling) + (∑ c, baseLog V q W c) + ∑ c : Z, (S.D.logJacobian ((η + X) c) - Real.log vol) := by
  intro W
  unfold openPhase; simp only [Finset.sum_add_distrib,(show ∀ f : TorusSite (n*L) → ℝ, (∑ y : TorusSite n, ∑ z ∈ sitesInBlocks L {y}, f z) = ∑ z, f z by
    intro f; simp only [sitesInBlocks,Finset.mem_singleton]
    exact Finset.sum_fiberwise _ _ _),← Finset.mul_sum,sum_cutShare S hp R.depth (hn.trans (Nat.le_mul_of_pos_right n (NeZero.pos L)))]
  rw [Finset.sum_fiberwise Finset.univ (fun c : TorusBond n => c.1), Finset.sum_fiberwise Finset.univ (fun c : Z => parentBlock L c.val.1)]
private theorem unmarked_exp (V : S.Links n) (q : CoarseState R n) (W : S.Links (n*L)) : unmarkedWeight V q W = ENNReal.ofReal (R.functional (n*L) 1 * Real.exp (-R.coupling * cutAction S R.params R.depth W + (∑ z, R.siteDensity _ z W q.labelSet q.labeling) + ∑ c, baseLog V q W c)) := by
  unfold unmarkedWeight
  conv_rhs => rw [Real.exp_add,Real.exp_sum,← mul_assoc]
  exact congrArg ENNReal.ofReal (congrArg (_ * ·) (Finset.prod_congr rfl fun c _ => ((Real.exp_log (LinkLaw.density_pos_log S.D.haar _ _ (continuous_const.inner (GaugeDatum.ExponentialNeighbourhood.continuous_toSpace S.D)) 0 _).1).symm)))
private theorem open_weight (hn : 2 ≤ n) (hc : IsCutoff R.ballRadius R.barrierFn) (h₁ : 0 < R.functional (n*L) 1) (vol : ℝ) (η : Z → S.D.traceLieAlgebra) : ENNReal.ofReal (Real.exp (∑ c : Z, (S.D.logJacobian ((η + X) c) - Real.log vol))) * (unmarkedWeight V q (openField hp V q η) * ∏ c, ENNReal.ofReal (cutoffFactor R.ballRadius R.barrierFn ‖η c‖)) = ENNReal.ofReal (R.functional (n*L) 1) * ENNReal.ofReal (openRadial V q η * Real.exp (∑ y, openPhase hp vol V q y η)) := by
  rw [(show (∏ c, ENNReal.ofReal (cutoffFactor R.ballRadius R.barrierFn ‖η c‖)) = ENNReal.ofReal (openRadial V q η) from (ENNReal.ofReal_prod_of_nonneg fun _ _ => (hc.cutoffFactor_nonneg_le_one (norm_nonneg _)).1).symm),unmarked_exp,ENNReal.ofReal_mul h₁.le,sum_openPhase hn]
  conv_rhs => rw [ENNReal.ofReal_mul' (Real.exp_pos _).le,Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ac_rfl
variable [MeasurableSpace S.D.traceLieAlgebra] [BorelSpace S.D.traceLieAlgebra]
def openMass (hp : R.params.Admissible) (vol : ℝ) (V : S.Links n) (q : CoarseState R n) := (∫⁻ η, ENNReal.ofReal (openRadial V q η * Real.exp (∑ y, openPhase hp vol V q y η))).toReal
theorem ground_phase (hR : Fits R) (hn : IsBlockTorusSide R.params n) (hV : IsHullState S R.params R.nextRange V q.1) (hq : 0 < heldMass hp hc V Finset.univ q) (hL : L ≤ R.range) (hfloor : 4 * R.params.n₀ + 2^16 ≤ R.range) (hcentre : ∀ k [NeZero k], R.params.n₀ ≤ k → ∀ U : S.Links k, IsCold S R.params.threshold U → R.validCentre (mirrorFrames hp) U) {vol : ℝ} (hv : 0 < vol) (hvol : (S.D.chartMeasure vol).map expToGroup = S.D.haar.restrict (Set.range S.D.ballExp)) : (∫⁻ W, groundWeight hp hc V (q.fieldWithStoredLinks W) q.labelSet q.labeling q.storedBadBonds (recordBase q) ∂linkHaar S (n*L)).toReal = R.functional (n*L) 1 * openMass hp vol V q := by
  have h₂ := (by decide : 2 ≤ 4096).trans (hp.n₀_ge.trans hn.coarse_floor); have h₁ := hR.hasExpansions.1.positive _ (hn.coarse_floor.trans (Nat.le_mul_of_pos_right n (NeZero.pos L))) 1 (cold_one hp.σ_pos); rw [fixed_ground_chart hR hn hV hL hfloor hcentre hq hvol]; let f (w : Z → S.D.traceLieAlgebra) := unmarkedWeight V q (fieldOfFree V q.storedField Z (fun c => expToGroup (w c)))
  refine (congrArg ENNReal.toReal (S.D.chart_displace hv hvol R.barrierFn X (show ∀ c : Z, R.ballRadius + ‖X c‖ ≤ S.D.logRadius by
    rintro ⟨⟨x,i⟩,h⟩; obtain ⟨hi,hx⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1
    exact (mirror_outside_core hp hR hfloor hn hcentre (V:=V) (x:=x) hx).2 i hi) f)).trans ?_
  refine (congrArg ENNReal.toReal (lintegral_congr (μ:=volume) (open_weight (hp:=hp) (V:=V) (q:=q) h₂ hc h₁ vol))).trans ?_; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.toReal_mul]
  exact congrArg (· * openMass hp vol V q) (ENNReal.toReal_ofReal h₁.le)
end  /-! Even on the boundary of the cutoff each free coordinate lies where the incoming off-hull derivative bounds hold. -/  open Construction TorusFields Blocking  section  section  open TorusLumps (IsBlockTorusSide chainComponents)  open StepSetup (mirrorFrames coarseFactor)  open StepCosts (chartBonds)  open ClusterExpansionOfAStep (parentBlock_mem_storedBlocks_of_near clusterSites)  open ColdStepAtMirrorFrames GaugeDatum.ExponentialLocalCharts Classical
variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {hp : R.params.Admissible} {hc : IsCutoff R.ballRadius R.barrierFn} {V : S.Links n} {q : CoarseState R n} (hR : Fits R) (hn : IsBlockTorusSide R.params n) (hV : IsHullState S R.params R.nextRange V q.1) (hl : ∀ K ∈ chainComponents R.nextRange q.1, coarseFactor hp hc n V q.1 q.2 K ≠ 0) (hfloor : 4 * R.params.n₀ + 2^16 ≤ R.range) (hcentre : ∀ k [NeZero k], R.params.n₀ ≤ k → ∀ U : S.Links k, IsCold S R.params.threshold U → R.validCentre (mirrorFrames hp) U)
local notation "C" => hotCoreSites R V
local notation "Z" => openBonds V q
local notation "L" => R.params.side
local notation "Y" => q.labelSet
local notation "B" => q.storedBadBonds
local notation "X₀" => openCentre hp V q
include hR hn hV hl in
theorem open_far (c : Z) (z : TorusSite (n*L)) (hz : z ∈ Y) : R.range ≤ supDist c.val.1 z := by have he : z ∈ clusterSites B Y C := Finset.mem_union_left _ (Finset.mem_union_right _ hz); rw [← live_attached hR hn.1 hV hl] at he; by_contra! h; have ht := supDist_triangle (c.val.1 + unitStep _ c.val.2) c.val.1 z; rw [supDist_comm _ c.val.1] at ht; obtain ⟨hs, ⟨hm,ho⟩⟩ := supDist_add_unitStep_le c.val.1 c.val.2, Finset.mem_sdiff.mp c.property; exact ho (Finset.mem_inter.mpr ⟨hm,Finset.mem_filter.mpr ⟨Finset.mem_univ _, parentBlock_mem_storedBlocks_of_near _ _ _ _ he (h.le.trans (by omega)), parentBlock_mem_storedBlocks_of_near _ _ _ _ he (ht.trans (by omega))⟩⟩)
variable (η : openBonds V q → S.D.traceLieAlgebra) (hη : ‖η‖ ≤ R.ballRadius)
local notation "W" => openField hp V q η
include hn hη in
theorem open_near (c : Z) : S.linkDistance (axialLink S L V W c.val) (axialLink S L V (axialField V (StepSetup.frameLogs (mirrorFrames hp) V)) c.val) ≤ R.ballRadius := by have h₂ := (by decide : 2 ≤ 4096).trans (hp.n₀_ge.trans hn.coarse_floor); have hz : Z ⊆ chartBonds L n := fun _ h => (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1; have ha : axialLink S L V (axialField V (StepSetup.frameLogs (mirrorFrames hp) V)) c.val = expToGroup (X₀ c) := (axialLink_filled hp.L_odd h₂ V 1 (fun d => expToGroup (StepSetup.frameLogs (mirrorFrames hp) V d)) c.val).trans (dite_eq_left (hz c.2)); unfold openField; rw [axialLink_of_free hp.L_odd h₂ V _ hz,ha]; exact (exp_distance_pair (S:=S) ((η+X₀) c) (X₀ c)).trans (by rw [Pi.add_apply,add_sub_cancel_right]; exact (norm_le_pi_norm η c).trans hη)
include hR hn hV hl hfloor hcentre hη
theorem open_live : IsHullState S R.params R.range W Y ∧ 0 < R.labelWeight (n*L) W Y q.labeling := by have hf : q.fieldWithStoredLinks W = W := filled_fixed q (free_disjoint hR hn hV hl : Disjoint Z q.storedFieldBonds) V 1 (fun c => expToGroup ((η+X₀) c)); have hw := replay_near hR hn hV hl hfloor hcentre W; rw [hf] at hw; have hu := hw (fun c h => open_near (hp:=hp) hn η hη ⟨c,h⟩); refine ⟨hu,?_⟩; have ht := replay_clusters hR hn hV hl W; rw [hf] at ht; have hN := hn.coarse_floor.trans (Nat.le_mul_of_pos_right n (NeZero.pos L)); have hb : IsBlockTorusSide R.params (n*L) := IsBlockTorusSide.of_coarse_floor hn.coarse_floor; have ha := hR.hasExpansions.2.form _ hb W Y q.labeling hu; unfold HullExpansion.FactorizationAt at ha; rw [ha]; refine mul_pos (mul_pos (hR.hasExpansions.1.positive _ hN 1 (cold_one hp.σ_pos)) (Real.exp_pos _)) ?_; exact Finset.prod_pos fun K hK => lt_of_le_of_ne (hR.hasExpansions.2.factor_nonneg _ hb W Y q.labeling K) (ht K hK).symm
theorem open_derivatives {k : ℕ} (c : Fin k → Z) (X : Fin k → S.D.traceLieAlgebra) : ContDiffAt ℝ 3 (fun s : Fin k → ℝ => R.labelWeight (n*L) (perturb S (fun i => (c i).val) X s W) Y q.labeling) 0 ∧ (1 ≤ k → k ≤ 3 → AreUnitVectors S X → |mixedDeriv S (fun U => Real.log (R.labelWeight (n*L) U Y q.labeling))
        W (fun i => (c i).val) X| ≤ (R.params.derivBound * R.coupling)^k) := by
  obtain ⟨hw,ht⟩ := open_live hR hn hV hl hfloor hcentre η hη; exact hR.hasExpansions.2.smooth _ (IsBlockTorusSide.of_coarse_floor hn.coarse_floor) W Y q.labeling hw ht k _ X (fun i => open_far hR hn hV hl (c i))
/- The cluster product is fixed throughout the open chart. Consequently
the field dependence of the fine action and the incoming interaction
is exactly that of the logarithmic weight bounded above. -/
theorem open_log_weight : Real.log (R.labelWeight (n*L) W Y q.labeling) = Real.log (R.functional (n*L) 1) + (-R.coupling * cutAction S R.params R.depth W + ∑ z, R.siteDensity _ z W Y q.labeling) + Real.log (∏ K ∈ chainComponents R.range Y, R.clusterFactor _ q.storedField Y q.labeling K) := by
  have hd : Disjoint Z q.storedFieldBonds := free_disjoint hR hn hV hl; have hf : q.fieldWithStoredLinks W = W := filled_fixed q hd V 1 (fun c => expToGroup ((η+X₀) c)); have hb : IsBlockTorusSide R.params (n*L) := IsBlockTorusSide.of_coarse_floor hn.coarse_floor; have hfixed (K) (hK : K ∈ chainComponents R.range Y) : R.clusterFactor _ W Y q.labeling K = R.clusterFactor _ q.storedField Y q.labeling K := by
    have hs := TorusLumps.subset_of_mem_chainComponents hK; refine hR.hasExpansions.2.reads_class _ hb W q.storedField Y Y q.labeling q.labeling K hs hs ?_ (fun _ _ _ _ => rfl); intro b h₁ h₂
    have he := completion_stored W 1 (show b ∈ q.storedFieldBonds by
      rw [live_field hl (by have := hp.L_ge; omega) (by have := hR.nextRange_ge; omega)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,parentBlock_mem_markedZone_of_label (hs h₁), parentBlock_mem_markedZone_of_label (hs h₂)⟩)
    rw [hf] at he; exact he
  have ht := replay_clusters hR hn hV hl W; rw [hf] at ht; have h₀ := hR.hasExpansions.1.positive _ (hn.coarse_floor.trans (Nat.le_mul_of_pos_right n (NeZero.pos L))) 1 (cold_one hp.σ_pos); have ha := hR.hasExpansions.2.form _ hb W Y q.labeling ((open_live hR hn hV hl hfloor hcentre η hη).1); unfold HullExpansion.FactorizationAt at ha; erw [ha,Real.log_mul (mul_pos h₀ (Real.exp_pos _)).ne' (Finset.prod_ne_zero_iff.mpr ht), Real.log_mul h₀.ne' (Real.exp_pos _).ne',Real.log_exp,Finset.prod_congr rfl hfixed]; rfl
end  /-! The selected blocks retain complete fine components. The zero of the free chart realizes the recorded state and its fine component weights without adding any new labels. -/  open TorusLumps (parentBlock attachedInBlocks chainComponents sitesInBlocks subset_of_mem_chainComponents IsBlockTorusSide mem_of_mem_chainComponents_of_supDist_le glueLabel)  open ClusterExpansionOfAStep (mem_sitesInBlocks)  open StepSetup (coarseFactor)  open ColdStepAtMirrorFrames GaugeDatum.ExponentialLocalCharts Classical
variable {S : SimpleModel} {R : StepSetup S} {n : ℕ} [NeZero n] {hp : R.params.Admissible} {hc : IsCutoff R.ballRadius R.barrierFn} {V : S.Links n} {q : CoarseState R n} {P : Finset (Finset (TorusSite n))}
def selected (R : StepSetup S) (Y : Finset (TorusSite (n*R.params.side))) (U : Finset (TorusSite n)) := (chainComponents R.range Y).filter (· ⊆ sitesInBlocks R.params.side U)
theorem selected_subset (R : StepSetup S) (Y : Finset (TorusSite (n*R.params.side))) (U : Finset (TorusSite n)) : selected R Y U ⊆ chainComponents R.range Y := Finset.filter_subset _ _
theorem active_glue (hP : P ⊆ chainComponents R.nextRange q.1) (hother : ∀ X ∈ chainComponents R.nextRange q.1 \ P, coarseFactor hp hc n V q.1 q.2 X ≠ 0) (ν : ↥(P.biUnion id) → CoarseLabel S R.labels.Ω R.params.side) (hne : ¬∃ X ∈ P, coarseFactor hp hc n V q.1 (glueLabel q.1 (P.biUnion id) q.2 ν) X = 0) : ∀ X ∈ chainComponents R.nextRange q.1, coarseFactor hp hc n V q.1 (glueLabel q.1 (P.biUnion id) q.2 ν) X ≠ 0 := fun X hX => by
  refine if h : X ∈ P then (fun he => hne ⟨X,h,he⟩) else ?_; have hsub := subset_of_mem_chainComponents hX
  have he : (fun z : X => glueLabel q.1 (P.biUnion id) q.2 ν ⟨z,hsub z.2⟩) = fun z : X => q.2 ⟨z,hsub z.2⟩ := funext fun z => dite_eq_right fun hz => h (by
    obtain ⟨Y,hY,hy⟩ := Finset.mem_biUnion.mp hz
    rwa [ClusterExpansionOfAStep.CoarseFactors.eq_of_mem_chainComponents_of_mem hX (hP hY) z.2 hy])
  have hf := hother X (Finset.mem_sdiff.mpr ⟨hX,h⟩); simp only [coarseFactor,dite_eq_left (And.intro (NeZero.ne n) hsub),he] at hf ⊢; exact hf
variable (hR : Fits R) (hn : IsBlockTorusSide R.params n) (hV : IsHullState S R.params R.nextRange V q.1) (hl : ∀ K ∈ chainComponents R.nextRange q.1, coarseFactor hp hc n V q.1 q.2 K ≠ 0)
local notation "C" => hotCoreSites R V
local notation "L" => R.params.side
local notation "Y" => q.labelSet
local notation "B" => q.storedBadBonds
local notation "W" => openField hp V q 0
include hR hn hV hl
theorem selected_sites (hP : P ⊆ chainComponents R.nextRange q.1) : (selected R Y (P.biUnion id)).biUnion id = Y ∩ sitesInBlocks L (P.biUnion id) := by
  have hparent {z} (hz : z ∈ Y) : parentBlock L z ∈ q.1 := (by have h := (Finset.mem_filter.mp (show z ∈ savedSites (R:=R) C Y B from (replay_kept hR hn hV hl).symm ▸ hz)).2; rw [← live_hull hR hn.1 hV hl]; exact storedBlocks_subset_coarseHull C Y B h); ext u; constructor
  · intro hu; obtain ⟨K,hK,hu⟩ := Finset.mem_biUnion.mp hu; obtain ⟨hK,h⟩ := Finset.mem_filter.mp hK; exact Finset.mem_inter.mpr ⟨subset_of_mem_chainComponents hK hu,h hu⟩
  intro hu; obtain ⟨hy,hs⟩ := Finset.mem_inter.mp hu; refine KeptRegion.mem_componentsWithin_of_closed hy hs ?_; intro z hz w hw hzw; obtain ⟨X,hX,hz⟩ := Finset.mem_biUnion.mp (mem_sitesInBlocks.mp hz); exact mem_sitesInBlocks.mpr (Finset.mem_biUnion.mpr ⟨X,hX, mem_of_mem_chainComponents_of_supDist_le (hP hX) hz (hparent hw) (supDist_parentBlock_le_nextRange hR (u:=z) (v:=w) (by omega))⟩)
theorem open_replay : coarseStateOf R C W Y q.labeling B (recordBase q) = q ∧ ∀ K ∈ chainComponents R.range Y, R.clusterFactor _ W Y q.labeling K ≠ 0 := by obtain ⟨hs, ht⟩ := replay hR hn hV hl W, replay_clusters hR hn hV hl W; rw [(show q.fieldWithStoredLinks W = W from filled_fixed q (free_disjoint hR hn hV hl) V 1 (fun c => expToGroup ((0 + openCentre hp V q) c)))] at hs ht; exact ⟨hs,ht⟩
theorem open_factors (hP : P ⊆ chainComponents R.nextRange q.1) : ∏ X ∈ P, coarseFactor hp hc n V q.1 q.2 X ≤ ∏ K ∈ selected R Y (P.biUnion id), R.clusterFactor _ W Y q.labeling K := by
  have ha := live_attached hR hn.1 hV hl
  have ht : (chainComponents R.range Y).filter (· ⊆ attachedInBlocks L R.range B Y C (P.biUnion id)) = selected R Y (P.biUnion id) := by refine Finset.filter_congr fun K hK => ⟨fun h _ hu => (Finset.mem_inter.mp (h hu)).2,fun h u hu => Finset.mem_inter.mpr ⟨?_,h hu⟩⟩; rw [ha]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (subset_of_mem_chainComponents hK hu))
  rw [← ht]; exact attached_factors hR hn V W Y q.labeling B (recordBase q) P q (open_replay hR hn hV hl).1 ha hP
end  /-! Each separated parent outside the hot core either contains a rejected bond or forces two different balls in a cover of the selected fine labels. Only the description of a hot lump uses the gauge group. -/  open TorusLumps (StepParameters attachedInBlocks chainComponents IsBlockTorusSide mem_of_chainConnected_of_mem_chainComponents thickening subset_thickening_self lumpCenter exists_centre_of_torusLumpOf chainConnected_symm badBlocksInAttached)  open StepSetup (coarseFactor)  open scoped Classical  variable {S : SimpleModel} {n : ℕ} [NeZero n]
theorem exists_cover_of_lumps (ℓ : StepParameters) (r : ℕ) (X : Finset (TorusSite n)) (W : S.Links n) : ∃ C : Finset (TorusSite n), C.card ≤ ((torusHotLumps S ℓ W).filter (· ⊆ X)).card + excessLength S ℓ r X W ∧ X ⊆ thickening (4 * r) C := by
  obtain ⟨C, hC, hcov⟩ := ClusterExpansionOfAStep.exists_cover_card_eq_ballCoverNumber (4 * r)
    (X \ thickening (4 * r) (((torusHotLumps S ℓ W).filter (· ⊆ X)).image lumpCenter))
  refine ⟨((torusHotLumps S ℓ W).filter (· ⊆ X)).image lumpCenter ∪ C, ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le (hC.symm ▸ le_of_eq rfl))), fun z hz => ?_⟩
  · by_cases hw : z ∈ thickening (4 * r) (((torusHotLumps S ℓ W).filter (· ⊆ X)).image lumpCenter)
    · { obtain ⟨u, hu, hzu⟩ := (mem_thickening _ _ _).mp hw; exact (mem_thickening _ _ _).mpr ⟨u, Finset.mem_union_left _ hu, hzu⟩ }; · { obtain ⟨u, hu, hzu⟩ := (mem_thickening _ _ _).mp (hcov (Finset.mem_sdiff.mpr ⟨hz, hw⟩)); exact (mem_thickening _ _ _).mpr ⟨u, Finset.mem_union_right _ hu, hzu⟩ }
theorem nearSites_le (ℓ : StepParameters) (r : ℕ) (X : Finset (TorusSite n)) (W : S.Links n) (hr : 1 ≤ r) : (near r X).card ≤ (10 * r) ^ 4 * (((torusHotLumps S ℓ W).filter (· ⊆ X)).card + excessLength S ℓ r X W) := by
  obtain ⟨C, hC, hcov⟩ := exists_cover_of_lumps ℓ r X W; have hsub : near r X ⊆ thickening (4 * r + r / 4) C := fun {y} hy => by obtain ⟨z, hz, hyz⟩ := (Finset.mem_filter.mp hy).2; have h4 : supDist y z * 4 < r := (by exact_mod_cast (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hyz); exact ClusterExpansionOfAStep.ClassNeighbourhood.mem_thickening_add (hcov hz) (by omega)
  rw [Nat.mul_comm ((10 * r) ^ 4)]; exact (Finset.card_le_card hsub).trans ((TorusBalls.card_thickening_finset_le _ _).trans (Nat.mul_le_mul hC (Nat.pow_le_pow_left (by omega) 4)))
theorem supDist_lumpCenter_le {ℓ : StepParameters} (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) {V : S.Links n} {l : Finset (TorusSite n)} (hl : l ∈ torusHotLumps S ℓ V) {y : TorusSite n} (hy : y ∈ l) : supDist y (lumpCenter l) ≤ 2 ^ 14 := by obtain ⟨_, _, _, _, _, u, _, hlu⟩ := (mem_torusHotLumps_iff ℓ hfit hLn V l).mp hl; have hm : ∃ m : TorusSite n, ∀ y ∈ l, supDist y m ≤ 2 ^ 14 := hlu.symm ▸ exists_centre_of_torusLumpOf hfit hLn u; unfold lumpCenter; simpa only [dif_pos hm] using hm.choose_spec y hy
variable {R : StepSetup S} {hp : R.params.Admissible} {hc : ColdStepAtMirrorFrames.IsCutoff R.ballRadius R.barrierFn} {V : S.Links n} {q : CoarseState R n} {P : Finset (Finset (TorusSite n))}
theorem image_length (hR : Fits R) (hn : IsBlockTorusSide R.params n) (hV : IsHullState S R.params R.nextRange V q.1) (hl : ∀ K ∈ chainComponents R.nextRange q.1, coarseFactor hp hc n V q.1 q.2 K ≠ 0) (hP : P ⊆ chainComponents R.nextRange q.1) (W : S.Links (n*R.params.side)) : let X := P.biUnion id; let U := (selected R q.labelSet X).biUnion id
    (excessLength S R.params R.nextRange X V : ℝ) ≤ (badBlocksInAttached R.params R.range q.storedBadBonds q.labelSet (hotCoreSites R V) X : ℝ) + 1/2 * ((((torusHotLumps S R.params W).filter (· ⊆ U)).card : ℝ) + (excessLength S R.params R.range U W : ℝ)) := by
  intro X U; let C := hotCoreSites R V; let K := attachedInBlocks R.params.side R.range q.storedBadBonds q.labelSet C X; obtain ⟨M,hM,hcov⟩ := exists_cover_of_lumps R.params R.range U W
  have hM' : (M.card : ℝ) ≤ (((torusHotLumps S R.params W).filter (· ⊆ U)).card : ℝ) + (excessLength S R.params R.range U W : ℝ) := by exact_mod_cast hM
  refine le_trans (TorusLumps.length_of_cover R.params hp (by have := hR.range_ge; omega) hR.range_le hR.nextRange_ge
    C q.storedBadBonds q.labelSet P (by rw [live_hull hR hn.1 hV hl]; exact hP)
    (torusHotLumps S R.params V) ?_ M ?_) (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM' (by norm_num : (0:ℝ) ≤ 1/2)))
  · { intro c hcC hcX; obtain ⟨z,hz,hcz⟩ := (mem_thickening _ _ _).mp hcC; obtain ⟨⟨l,hl,hzl⟩, ⟨Xc,hXc,hc⟩, hj⟩ := mem_torusHotSites_iff.mp hz, Finset.mem_biUnion.mp hcX, chainConnected_of_supDist_le_two_mul hV.1 hz hcz; have hzX := mem_of_chainConnected_of_mem_chainComponents (hP hXc) hc (hV.1 (subset_thickening_self _ _ hz)) (chainConnected_symm hj); exact ⟨l,hl,fun w hw => Finset.mem_biUnion.mpr ⟨Xc,hXc,(subset_of_mem_torusHotLumps_of_mem hp hn.1 hR.nextRange_ge hV.1 (hP hXc) hl hzl hzX) hw⟩, (supDist_triangle c z (lumpCenter l)).trans (Nat.add_le_add hcz (supDist_lumpCenter_le hp hn.1 hl hzl))⟩ }; · { intro z hz; obtain ⟨D,hD,hzD⟩ := Finset.mem_biUnion.mp hz; obtain ⟨hD,hs⟩ := Finset.mem_filter.mp hD; exact hcov (Finset.mem_biUnion.mpr ⟨D, Finset.mem_filter.mpr ⟨hD,fun _ h => (Finset.mem_inter.mp (hs h)).2⟩,hzD⟩) }
