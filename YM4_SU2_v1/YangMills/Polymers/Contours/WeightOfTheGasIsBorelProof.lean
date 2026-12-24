import YangMills.Polymers.Contours.ImageStateIsAGasProof
import YangMills.Polymers.Contours.FieldOfASettingIsBorel
import YangMills.Polymers.Contours.LabelsByShapesProof
import YangMills.Polymers.Contours.ZonesOfAGround
import YangMills.Polymers.Contours.ImageStateIsBorelProof
noncomputable section
namespace YangMills.Construction.KernelMeasurability
open MeasureTheory BlockAverages LumpContours TorusFields TorusLumps TorusContours
attribute [local instance] quaternionBorel quaternionBorelSpace
section Step
variable {ℓ : StepParameters} {n : ℕ} [NeZero n]
theorem measurableSet_fineHotLumps_eq (H : Finset (Finset ((stepBlockFrame ℓ.side n).Site 0))) :
    MeasurableSet {W : TorusField (n * ℓ.side) | fineHotLumps ℓ (fineLevelField ℓ n W) = H} := by
  classical
  have hread : Measurable (fineLevelField ℓ n) :=
    Measurable.of_eval fun x => Measurable.of_eval fun i => (measurable_pi_apply i).comp (measurable_pi_apply _)
  exact hread (measurableSet_lumpPredicate ℓ.grid ℓ.threshold (levelSites (stepBlockFrame ℓ.side n) 0) (fun X => X = H))
theorem measurableSet_baseChoices_eq (A : Finset ((stepBlockFrame ℓ.side n).Cell → (stepBlockFrame ℓ.side n).Site 0)) :
    MeasurableSet {W : TorusField (n * ℓ.side) | baseChoices ℓ (fineLevelField ℓ n W) = A} :=
  MeasurableFibres.measurableSet_predicate
    (fun W : TorusField (n * ℓ.side) => fineHotLumps ℓ (fineLevelField ℓ n W))
    measurableSet_fineHotLumps_eq (fun H => baseChoicesOf ℓ n H = A)
theorem measurableContourMean : MeasurableContourMeanStatement := by
  intro p m _ b c; let X := fineLevelField p m
  have hX (x i) : Continuous fun W => X W x i := (continuous_apply i).comp (continuous_apply _)
  refine MeasurableFibres.measurable_of_countable_fibres (fun W => fineHotLumps p (X W)) measurableSet_fineHotLumps_eq
    (fun H W => contourMean p.baseDepth H b (X W) c) fun H => ?_
  exact ((continuous_finsetSum _ fun e _ =>
    continuous_subtype_val.comp (pathHolonomy_continuous_of_links X hX _ _)).const_smul
      (1 / ((usedContours p.baseDepth H b c).card : ℝ))).measurable
theorem measurable_bondKernel (x : ℝ) (b : (stepBlockFrame ℓ.side n).Cell → (stepBlockFrame ℓ.side n).Site 0)
    (c : (stepBlockFrame ℓ.side n).Cell × Fin 4) : Measurable fun p : TorusField
    (n * ℓ.side) × TorusField n => bondKernel ℓ x (fineLevelField ℓ n p.1) (coarseLevelField ℓ n p.2) b c := by
  have hV : Measurable fun V : TorusField n => coarseLevelField ℓ n V c.1 c.2 :=
    (measurable_pi_apply c.2).comp (measurable_pi_apply _)
  have h := (ClusterExpansionOfAStep.continuous_meanKernel (ℓ.coupling * x)).measurable.comp
    ((measurableContourMean ℓ n b c).prodMap hV)
  simpa only [Function.comp_def, Prod.map, bondKernel, fineHotLumps, meanKernel] using! h
theorem measurable_averagedKernel (x : ℝ) :
    Measurable fun p : TorusField (n * ℓ.side) × TorusField n =>
      averagedKernel ℓ x (fineLevelField ℓ n p.1) (coarseLevelField ℓ n p.2) :=
  MeasurableFibres.measurable_of_countable_fibres
    (fun p : TorusField (n * ℓ.side) × TorusField n => baseChoices ℓ (fineLevelField ℓ n p.1))
    (fun A => measurable_fst (measurableSet_baseChoices_eq A))
    (fun A p => (1 / (A.card : ℝ)) * ∑ b ∈ A, ∏ c : (stepBlockFrame ℓ.side n).Cell × Fin 4,
      bondKernel ℓ x (fineLevelField ℓ n p.1) (coarseLevelField ℓ n p.2) b c)
    (fun A => (Finset.measurable_sum _ fun b _ =>
      Finset.measurable_prod _ fun c _ => measurable_bondKernel x b c).const_mul _)
end Step
theorem bondKernelBorel_holds : BondKernelBorel where
  lumps := @measurableSet_fineHotLumps_eq
  bases := @measurableSet_baseChoices_eq
  mean := measurableContourMean
  bond := by exact @fun ℓ x n _ => measurable_bondKernel x
  average := by exact @fun ℓ x n _ => measurable_averagedKernel x
end YangMills.Construction.KernelMeasurability
open scoped Classical
set_option linter.unusedSectionVars false
namespace YangMills.Construction.ClusterExpansionOfAStep
open scoped Quaternion
open MeasureTheory Set
open BlockAverages LumpContours TorusFields TorusLumps StepSettings StepGas StepCosts StateMeasurability RenormalizationStepParameters
  StepFrames ColdChain CostDerivatives LevelAction ShareMeasurability HoledShares BlockTrees
namespace BlockActivityMeasurability
variable {β : Type} [MeasurableSpace β] {m : ℕ} {free : Finset (TorusBond m)} in
theorem measurable_intervalIntegral_unit {f : β × ℝ → ℝ} (hf : Measurable f) :
    Measurable fun b => ∫ v in (0 : ℝ)..1, f (b, v) := by
  simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
section Family
variable {R : StepSetup} {n : ℕ} [NeZero n] {free : Finset (TorusBond (n * R.params.side))} {α : Type} [MeasurableSpace α]
theorem smul_mem_openBallsIn (hρ : 0 < R.ballRadius) {η : FreeCoords free} (h : η ∈ openBallsIn R free) {v : ℝ}
    (hv : v ∈ Ioc (0 : ℝ) 1) : v • η ∈ openBallsIn R free := fun b => by
  have h1 := h b; rw [coordNorm_eq_norm] at h1 ⊢
  show ‖v • η b‖ < R.ballRadius
  rw [norm_smul, Real.norm_of_nonneg hv.1.le]; exact (mul_le_of_le_one_left (norm_nonneg _) hv.2).trans_lt h1
private theorem measurable_cutoff_mean {β : Type} [MeasurableSpace β] (d G : β → FreeCoords free → ℝ)
    (hoff : ∀ a η, η ∉ openBallsIn R free → d a η = 0) (hd : Measurable fun q : β × FreeCoords free =>
    d q.1 (inside R q.2)) (hG : Measurable fun q : β × FreeCoords free => G q.1 (inside R q.2)) :
    Measurable fun a => weightedMean (d a) (G a) := by
  have extend (f : β → FreeCoords free → ℝ) (hf : ∀ a η, η ∉ openBallsIn R free → f a η = 0)
      (hm : Measurable fun q : β × FreeCoords free => f q.1 (inside R q.2)) :
      Measurable fun q : β × FreeCoords free => f q.1 q.2 := by
    have hs : MeasurableSet {q : β × FreeCoords free | q.2 ∈ openBallsIn R free} :=
      measurable_snd measurableSet_openBallsIn
    convert hm.indicator hs using 2 with q
    by_cases h : q.2 ∈ openBallsIn R free
    · simp [inside, h]
    · simp [hf q.1 q.2 h, h]
  have hn := extend (fun a η => G a η * d a η) (fun a η h => by rw [hoff _ _ h, mul_zero]) (hG.mul hd)
  exact hn.stronglyMeasurable.integral_prod_right'.measurable.div
    (extend d hoff hd).stronglyMeasurable.integral_prod_right'.measurable

-- The limsup gives a measurable extension of the directional derivative.
-- On each segment it equals the derivative by differentiability of the cost.
private theorem measurable_segment (D : α → BlockDensitySplit R n free) (hρ : 0 < R.ballRadius)
    (hc : Measurable fun q : α × FreeCoords free => (D q.1).totalCost q.2) (hd : ∀ a, ∀ ζ ∈ openBallsIn R free,
    DifferentiableAt ℝ (D a).totalCost ζ) (b : free) : Measurable fun q : α × FreeCoords free => ∫ v in
    (0 : ℝ)..1, deriv (fun τ : ℝ => (D q.1).totalCost (v • inside R q.2 + τ • singleBond b (inside R q.2))) 0 := by
  let η (p : (α × FreeCoords free) × ℝ) := inside R p.1.2
  obtain ⟨t, ht⟩ := Filter.exists_seq_tendsto (nhdsWithin 0 {(0 : ℝ)}ᶜ)
  let f (p : (α × FreeCoords free) × ℝ) (x : ℝ) := (D p.1.1).totalCost (p.2 • η p + x • singleBond b (η p))
  have hm (x : ℝ) : Measurable fun p => f p x := by
    have he : Measurable η := (measurable_inside (R := R) (free := free)).comp (measurable_snd.comp measurable_fst)
    have hs : Continuous fun z : ℝ × FreeCoords free => z.1 • z.2 + x • singleBond b z.2 :=
      (continuous_fst.smul continuous_snd).add (((continuous_singleBond b).comp continuous_snd).const_smul x)
    exact hc.comp ((measurable_fst.comp measurable_fst).prodMk (hs.measurable.comp (measurable_snd.prodMk he)))
  have hl := Measurable.limsup (fun k : ℕ => ((hm (t k)).sub (hm 0)).const_smul (t k)⁻¹)
  convert measurable_intervalIntegral_unit hl using 2 with q
  simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
  have hdiff : DifferentiableAt ℝ (f (q,v)) 0 := by
    refine DifferentiableAt.comp (f := fun x : ℝ => v • η (q,v) + x • singleBond b (η (q,v)))
      (g := (D q.1).totalCost) 0 ?_ (by fun_prop)
    simpa only [zero_smul, add_zero] using hd q.1 _ (smul_mem_openBallsIn hρ (inside_mem hρ q.2) hv)
  simpa only [Function.comp_def, zero_add] using! (hdiff.hasDerivAt.tendsto_slope_zero.comp ht).limsup_eq.symm
theorem measurable_activity (D : α → BlockDensitySplit R n free) (lam : ℝ) (Y : TorusSite n) (hρ : 0 < R.ballRadius)
    (hp : ColdStepAtMirrorFrames.IsCutoff R.ballRadius R.barrierFn)
    (hc : ∀ Y, Measurable fun q : α × FreeCoords free => (D q.1).cost Y q.2)
    (hj : ∀ Y, Measurable fun q : α × FreeCoords free => (D q.1).logJacobian Y q.2)
    (hphi : ∀ Y, Measurable fun q : α × FreeCoords free => (D q.1).density Y (inside R q.2))
    (hd : ∀ a, ∀ ζ ∈ openBallsIn R free, DifferentiableAt ℝ (D a).totalCost ζ) :
    Measurable fun a => (D a).activity lam Y := by
  have hcs : Measurable fun q : α × FreeCoords free => (D q.1).totalCost q.2 :=
    Finset.measurable_fun_sum Finset.univ fun Y _ => hc Y
  have h0 : Measurable fun a : α => (a, (0 : FreeCoords free)) := measurable_id.prodMk measurable_const
  have hψ (Y) : Measurable fun q : α × FreeCoords free => (D q.1).interaction Y (inside R q.2) := by
    have h1 := Finset.measurable_fun_sum (freeBondsAt (R := R) free Y) fun b _ => measurable_segment D hρ hcs hd b
    exact ((h1.const_mul R.coupling).sub ((hj Y).comp
      (measurable_fst.prodMk (measurable_inside.comp measurable_snd)))).add (((hj Y).comp h0).comp measurable_fst)
  have hq : Measurable fun q : (α × ℝ) × FreeCoords free => (q.1.1, q.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hη : Measurable fun q : (α × ℝ) × FreeCoords free => inside R q.2 := measurable_inside.comp measurable_snd
  have hτ : Measurable fun q : (α × ℝ) × FreeCoords free => q.1.2 := measurable_snd.comp measurable_fst
  have hcut := (measurable_cutoffProd (free := free) hp).comp hη
  have ha := (Finset.measurable_fun_sum Finset.univ fun Y _ => hψ Y).comp hq
  have hb := (Finset.measurable_fun_sum Finset.univ fun Y _ => hphi Y).comp hq
  have hg (Z : TorusSite n) := (continuous_gaussianPart (R := R) (free := free) lam Z).measurable.comp hη
  have hgs := Finset.measurable_fun_sum Finset.univ fun Z _ => hg Z
  have hI1 := measurable_intervalIntegral_unit (measurable_cutoff_mean (R := R)
    (fun b : α × ℝ => (D b.1).interpolatedDensity lam b.2)
    (fun b η => (D b.1).interaction Y η - gaussianPart (R := R) lam Y η)
    (fun b η h => by simp [BlockDensitySplit.interpolatedDensity, cutoffProd_eq_zero h])
    (hcut.mul (((hτ.mul ha).neg.sub ((measurable_const.sub hτ).mul hgs)).exp))
    (((hψ Y).comp hq).sub (hg Y)))
  have hI2 := measurable_intervalIntegral_unit (measurable_cutoff_mean (R := R)
    (fun b : α × ℝ => (D b.1).perturbedDensity b.2) (fun b => (D b.1).density Y)
    (fun b η h => by simp [BlockDensitySplit.perturbedDensity, cutoffProd_eq_zero h])
    (hcut.mul ((ha.neg.add (hτ.mul hb)).exp)) ((hphi Y).comp hq))
  exact ((((((hc Y).comp h0).const_mul R.coupling).neg.add ((hj Y).comp h0)).add measurable_const).sub hI1).add hI2
end Family
variable {F : BlockFrame} {j : ℕ} in
theorem measurable_readAtLevel {m : ℕ} (j : ℕ) : Measurable (readAtLevel (n := m) F j) := by
  refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun i => ?_
  exact (measurable_pi_apply i).comp (measurable_pi_apply (fun k => ((siteCoords x k : ℤ) : ZMod m)))
-- Quaternions
attribute [local instance] quaternionBorel quaternionBorelSpace
theorem measurable_toCoords {Ξ : Type} [MeasurableSpace Ξ] {f : Ξ → imaginaryQuaternions}
    (hf : MeasurableQuaternion fun ξ => ((f ξ : imaginaryQuaternions) : ℍ[ℝ])) :
    Measurable fun ξ => toCoords (f ξ) := by
  have h : Measurable fun q : ℍ[ℝ] => (![q.imI, q.imJ, q.imK] : Fin 3 → ℝ) := by
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact Quaternion.continuous_imI.measurable
    · exact Quaternion.continuous_imJ.measurable
    · exact Quaternion.continuous_imK.measurable
  exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp (h.comp hf)
theorem measurable_haarLogDensity : Measurable ColdStepAtMirrorFrames.haarLogDensity := by
  refine Measurable.ite (measurableSet_lt measurable_norm measurable_const) ?_ measurable_const
  exact (show Continuous fun v : EuclideanSpace ℝ (Fin 3) => (Real.sinc ‖v‖) ^ 2 / (2 * Real.pi ^ 2) from
    ((Real.continuous_sinc.comp continuous_norm).pow 2).div_const _).measurable
-- Costs
variable {n : ℕ} [NeZero n]
theorem measurable_bondFit (hm : MeasurableContourMeanStatement) (ℓ : StepParameters) (b : BaseChoice ℓ.side n)
    (c : TorusBond n) : Measurable fun p : TorusField (n * ℓ.side) × TorusField n => bondFit ℓ p.1 p.2 b c := by
  let x := torusSiteInFrame (stepBlockFrame ℓ.side n) 1 c.1
  have hg : Measurable fun V : TorusField n => readAtLevel (stepBlockFrame ℓ.side n) 1 V x c.2 :=
    (measurable_pi_apply c.2).comp ((measurable_pi_apply x).comp (measurable_readAtLevel 1))
  have fit : Continuous fun p : ℍ[ℝ] × UnitQuaternion => ‖p.1‖ - (p.1 * ((p.2⁻¹ : UnitQuaternion) : ℍ[ℝ])).re :=
    continuous_fst.norm.sub (Quaternion.continuous_re.comp
      (continuous_fst.mul (continuous_subtype_val.comp continuous_snd.inv)))
  have h := fit.measurable.comp ((hm ℓ n b (x, c.2)).prodMap hg)
  simpa only [Function.comp_def, Prod.map, bondFit, contourFit, fineLevelField, fineHotLumps, stepHotLumps, x] using! h
theorem measurable_blockCost (hS : LevelShareOffHotMeasurable) (hm : MeasurableContourMeanStatement)
    {ℓ : StepParameters} {δ lam ρA σA cg : ℝ} {N : ℕ → ℝ}
    (hfit : ℓ.Admissible) (hch : ColdChainConstants ℓ.coupling δ ℓ.side lam ρA σA cg N) (hσ : ℓ.threshold ≤ σA) (t : ℕ)
    (hB : IsBlockTorusSide ℓ (n * ℓ.side)) (b : BaseChoice ℓ.side n) (Y : TorusSite n) :
    Measurable fun p : TorusField (n * ℓ.side) × TorusField n => blockCost ℓ t p.1 p.2 b Y := by
  refine Measurable.add (Finset.measurable_fun_sum _ fun y _ => ?_) (Measurable.const_mul ?_ _)
  · have h : Measurable fun W : TorusField (n * ℓ.side) => levelShare ℓ.coupling ℓ.side t (coldRegion ℓ W) y W := by
      cases t with
      | zero =>
        refine MeasurableFibres.measurable_of_eqOn_fibres (torusHotLumps ℓ)
          (measurableSet_torusHotLumps_eq hfit hB.1) fun W₀ =>
          ⟨fun W => levelShare ℓ.coupling ℓ.side 0 (coldRegion ℓ W₀) y W, ?_, ?_⟩
        · simp only [levelShare]; refine Finset.measurable_fun_sum _ fun p _ => ?_
          exact (continuous_plaquetteEnergy p.1 p.2.1 p.2.2).measurable.const_mul _
        · intro W h
          suffices coldRegion ℓ W = coldRegion ℓ W₀ by rw [this]
          · unfold coldRegion torusHotSites; rw [h]
      | succ t => exact hS ℓ δ lam ρA σA cg N hfit hch hσ t (n * ℓ.side) hB y
    exact h.comp measurable_fst
  · exact Finset.measurable_fun_sum (Finset.univ : Finset (Fin 4)) fun i _ =>
      (measurable_bondFit hm ℓ b (Y, i)).fun_add (measurable_bondFit hm ℓ b (Y - TorusFields.unitStep n i, i))
end BlockActivityMeasurability
namespace GasWeight
open ColdStepAtMirrorFrames
variable {n : ℕ}
theorem measurable_pathHolonomy {F : BlockFrame} {j : ℕ} {Z : Type*} [MeasurableSpace Z] (f : Z → F.GaugeField j)
    (hf : ∀ x i, Measurable fun z => f z x i) (l : List PathStep) : ∀ x : F.Site j, Measurable fun z =>
    pathHolonomy (f z) x l := fun x => (BlockTrees.measurable_pathHolonomy (F := F) (j := j) l x).comp
    (measurable_pi_iff.mpr fun y => measurable_pi_iff.mpr (hf y))
variable {R : StepSetup}
abbrev settingOfParts (V : TorusField n) (top : Finset (TorusSite n)) (Yt : Finset (TorusSite (n * R.params.side)))
    (free bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n) (base : TorusField
    (n * R.params.side)) (ω : Yt → R.labels.Ω) : ChartSetting R n := ⟨V, top, base, Yt, ω, b, free, bad⟩
theorem eq_settingOfParts (s : ChartSetting R n) {Y : Finset (TorusSite (n * R.params.side))}
    {F Bd : Finset (TorusBond (n * R.params.side))} {b : BaseChoice R.params.side n} (hY : s.support = Y)
    (hF : s.free = F) (hBd : s.bad = Bd) (hb : s.bases = b) :
    s = settingOfParts s.coarse s.region Y F Bd b s.fine (fun z => s.labelling ⟨z.1, hY ▸ z.2⟩) := by
  subst hY hF hBd hb; rfl
-- Chart Coordinates
theorem measurable_field_coordinates {X : Type*} [MeasurableSpace X] (V : X → TorusField n) (top : X → Finset (TorusSite n))
    (Yt : Finset (TorusSite (n * R.params.side))) (free bad : Finset (TorusBond (n * R.params.side)))
    (b : BaseChoice R.params.side n)
    (base : X → TorusField (n * R.params.side)) (ω : X → Yt → R.labels.Ω) (hV : Measurable V) (hb : Measurable base)
    (hfr : ∀ e ∈ free, Measurable fun x => toCoords (frameCoord R.params R.anchorRadius R.depth R.frameReach (V x) e)) :
    Measurable fun p : X × FreeCoords free =>
      (settingOfParts (V p.1) (top p.1) Yt free bad b (base p.1) (ω p.1)).field p.2 := by
  refine measurable_pi_iff.mpr fun y => measurable_pi_iff.mpr fun i => ?_
  by_cases h : (y, i) ∈ free
  · simp only [ChartSetting.field, dif_pos h, chartLink]
    have hg (u) : Measurable fun p : X × FreeCoords free => gaugeAt (R := R) (base p.1) u :=
      (BlockTrees.measurable_blockGauge (L := R.params.side) (n := n) u).comp (hb.comp measurable_fst)
    have hv : Measurable fun p : X × FreeCoords free =>
        toCoords (frameCoord R.params R.anchorRadius R.depth R.frameReach (V p.1) (y, i)) + p.2 ⟨(y, i), h⟩ :=
      ((hfr _ h).comp measurable_fst).add ((measurable_pi_apply _).comp measurable_snd)
    have he := (continuous_expUnit.comp StepCostLocality.continuous_toImaginary).measurable.comp hv
    simp only [Function.comp_def, FreeBondMoves.toImaginary_add, BlockTrees.toImaginary_toCoords] at he
    refine ((hg y).inv.mul ?_).mul (hg _); split_ifs
    · exact he.mul ((measurable_pi_apply i).comp ((measurable_pi_apply _).comp (hV.comp measurable_fst)))
    · exact he
  · simp only [ChartSetting.field, dif_neg h]
    exact (measurable_pi_apply i).comp ((measurable_pi_apply y).comp (hb.comp measurable_fst))
end GasWeight
namespace BlockActivityMeasurability
variable {R : StepSetup} {n : ℕ} [NeZero n]
section Settings
variable {α : Type} [MeasurableSpace α]
abbrev withData (s : ChartSetting R n) (F : Finset (TorusBond (n * R.params.side)))
    (Yt : Finset (TorusSite (n * R.params.side))) (lab : Yt → R.labels.Ω) (b : BaseChoice R.params.side n) :
    ChartSetting R n := { s with free := F, support := Yt, labelling := lab, bases := b }
variable {s : α → ChartSetting R n} {F : Finset (TorusBond (n * R.params.side))}
  {Yt : Finset (TorusSite (n * R.params.side))} {lab : α → Yt → R.labels.Ω} {b : BaseChoice R.params.side n}
theorem measurable_withData_field (hV : Measurable fun a => (s a).coarse)
    (hbase : Measurable fun a => (s a).fine) (hfr : ∀ c ∈ F, Measurable fun a => toCoords
    (frameCoord R.params R.anchorRadius R.depth R.frameReach (s a).coarse c)) : Measurable fun q : α × FreeCoords F =>
    (withData (s q.1) F Yt (lab q.1) b).field q.2 := GasWeight.measurable_field_coordinates
    (R := R) (fun a => (s a).coarse) (fun a => (s a).region) Yt F ∅ b (fun a => (s a).fine) lab hV hbase hfr
theorem measurable_parts_withData (hS : LevelShareOffHotMeasurable) (hm : MeasurableContourMeanStatement)
    {δ lam ρA σA cg : ℝ} {N : ℕ → ℝ} (hfit : R.params.Admissible)
    (hch : ColdChainConstants R.params.coupling δ R.params.side lam ρA σA cg N)
    (hσ : R.params.threshold ≤ σA) (hB : IsBlockTorusSide R.params (n * R.params.side)) (hrow : R.HasExpansions)
    (hρ : 0 < R.ballRadius) (hV : Measurable fun a => (s a).coarse) (hbase : Measurable fun a => (s a).fine)
    (hfr : ∀ c ∈ F, Measurable fun a =>
      toCoords (frameCoord R.params R.anchorRadius R.depth R.frameReach (s a).coarse c))
    (hlab : Measurable lab) (hset : ∀ a, (withData (s a) F Yt (lab a) b).IsAdmissible)
    : (∀ Y, Measurable fun q : α × FreeCoords F => (withData (s q.1) F Yt (lab q.1) b).densitySplit.cost Y q.2) ∧
      (∀ Y, Measurable fun q : α × FreeCoords F => (withData (s q.1) F Yt (lab q.1) b).densitySplit.logJacobian Y q.2) ∧
      (∀ Y, Measurable fun q : α × FreeCoords F =>
        (withData (s q.1) F Yt (lab q.1) b).densitySplit.density Y (inside R q.2)) := by
  have hW := measurable_withData_field (Yt := Yt) (lab := lab) (b := b) hV hbase hfr
  have hV' : Measurable fun q : α × FreeCoords F => (s q.1).coarse := hV.comp measurable_fst
  refine ⟨fun Y => ?_, fun Y => ?_, fun Y => ?_⟩
  · simpa only [Function.comp_def, withData, ChartSetting.densitySplit, ChartSetting.blockCostAt] using!
      (measurable_blockCost hS hm hfit hch hσ R.depth hB b Y).comp (hW.prodMk hV')
  · simp only [withData, ChartSetting.densitySplit, ChartSetting.logJacobianAt, ChartSetting.logJacobian]
    refine Measurable.fun_add (Finset.measurable_fun_sum (Finset.univ : Finset (Fin 4)) fun i _ => ?_)
      (Finset.measurable_fun_sum (Finset.univ : Finset F) fun c _ => ?_)
    · have h2 := hm R.params n b (torusSiteInFrame (stepBlockFrame R.params.side n) 1 Y, i)
      letI := quaternionBorel; letI := quaternionBorelSpace
      have h3 : Measurable fun W : TorusField (n * R.params.side) => meanNorm R.params W b (Y, i) := h2.norm
      exact measurable_logPartitionGap.comp ((h3.comp hW).const_mul _)
    · split_ifs
      · exact Real.measurable_log.comp (measurable_haarLogDensity.comp
          (((hfr c.1 c.2).comp measurable_fst).add ((measurable_pi_apply c).comp measurable_snd)))
      · exact measurable_const
  · have hi : Measurable fun q : α × FreeCoords F => (q.1, inside R q.2) :=
      measurable_fst.prodMk (measurable_inside.comp measurable_snd)
    have hinput := (hW.prodMk (hlab.comp measurable_fst)).comp hi
    have hsum := Finset.measurable_fun_sum (sitesInBlocks R.params.side {Y}) fun y _ =>
      ((hrow.2.borel (n * R.params.side) hB Yt).2.2 y).comp hinput
    convert hsum using 2 with q
    have hb : (withData (s q.1) F Yt (lab q.1) b).InBalls (inside R q.2) := fun c => (inside_mem hρ q.2 c).le
    show ∑ y ∈ sitesInBlocks R.params.side {Y}, R.siteDensity (n * R.params.side) y _ Yt (lab q.1) = _
    refine Finset.sum_congr rfl fun y _ => ?_; symm
    apply if_pos; exact ⟨(hset q.1).isHull _ hb, (hset q.1).factor_ne_zero _ hb⟩
end Settings
-- Numbers
theorem le_clusterRange {q : ℕ} {x : ℝ} (hx : (q : ℝ) ^ 100 ≤ x) : q ≤ clusterRange x := TorusLumps.le_clusterRange_of_nat_pow_le hx
theorem exists_exp_tail_le {δ A τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → A * Real.exp (-(δ * (q : ℝ))) ≤ τ := by
  obtain ⟨N, hN⟩ := ExponentialPowerBounds.eventually_shifted_pow_mul_exp_neg_lt 0 A 0 hδ hτ
  exact ⟨N, fun q hq => by simpa only [pow_zero, mul_one] using (hN q hq).le⟩
section Empty
variable (G : GasGround R n)
theorem groundSetting_free : G.groundSetting.free = G.freeBonds := by
  show (G.freeBonds.filter fun b => (GasFamily.empty : GasFamily R n).fieldAt b = Sum.inl ()) = _
  exact Finset.filter_true_of_mem fun b _ => fieldAt_empty b
theorem groundSetting_bases : G.groundSetting.bases = G.groundBases := by
  simp only [GasGround.groundSetting, GasGround.settingOf, GasGround.settingWithFamily, baseAt_empty]
theorem settingWithFamily_empty_fine : (G.settingWithFamily GasFamily.empty).fine = G.state.storedField := by
  simp only [GasGround.settingWithFamily, fieldAt_empty, CoarseState.storedField]
end Empty
section TwoGrounds
variable {G G' : GasGround R n}
theorem recordedSites_eq (h : ShapeEquivalent G.state G'.state) : G.recordedSites = G'.recordedSites := by
  rw [← BlockZones.labelSet_state_eq, ← BlockZones.labelSet_state_eq, labelSet_eq h]
theorem freeBonds_eq (hC : G.cut = G'.cut) (h : ShapeEquivalent G.state G'.state) : G.freeBonds = G'.freeBonds := by
  unfold GasGround.freeBonds; refine hC.symm ▸ Finset.filter_congr fun b _ => ?_
  rw [BlockZones.isRecorded_iff_storedFieldBonds, BlockZones.isRecorded_iff_storedFieldBonds, storedFieldBonds_eq h]
theorem groundBases_eq (h : ShapeEquivalent G.state G'.state) : G.groundBases = G'.groundBases := funext fun c => by
  unfold GasGround.groundBases
  rcases markAt_shape h (toTorusSite (F := stepBlockFrame R.params.side n) (j := 1) n c) with
    ⟨h1, h2⟩ | ⟨s, s', h1, h2, _, _, _, h3, _⟩
  · rw [h1, h2]
  · simp only [h1, h2, h3]
theorem shapeEquivalent_of {Z : Finset (TorusSite n)} {ω ω' : Z → CoarseLabel R.labels.Ω R.params.side}
    (e : ∀ y, labelShape (ω y) = labelShape (ω' y)) : ShapeEquivalent (⟨Z, ω⟩ : CoarseState R n) ⟨Z, ω'⟩ := by
  refine ⟨rfl, fun y => ?_⟩; by_cases hy : y ∈ Z
  · simpa only [coarseLabelAt, dif_pos hy] using e ⟨y, hy⟩
  · simp only [coarseLabelAt, dif_neg hy]
end TwoGrounds
section Piece
theorem measurable_activity_on_piece (hS : LevelShareOffHotMeasurable) (hm : MeasurableContourMeanStatement)
    {δ lam ρA σA cg : ℝ} {N : ℕ → ℝ} (hfit : R.params.Admissible)
    (hch : ColdChainConstants R.params.coupling δ R.params.side lam ρA σA cg N)
    (hσ : R.params.threshold ≤ σA) (hB : IsBlockTorusSide R.params (n * R.params.side)) (hrow : R.HasExpansions)
    (hρ : 0 < R.ballRadius) (hp : ColdStepAtMirrorFrames.IsCutoff R.ballRadius R.barrierFn)
    (Y : Finset (TorusSite n)) (Pc : Set (TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side)))
    (a₀ : Pc) (C : Finset (TorusSite n)) (hC : ∀ p ∈ Pc, hotCoreSites R p.1 = C)
    (hsh : ∀ p ∈ Pc, ∀ y, labelShape (p.2 y) = labelShape (a₀.1.2 y))
    (hcont : ∀ c ∈ markedBonds R C, ContinuousOn
      (fun V : TorusField n =>
        ((frameCoord R.params R.anchorRadius R.depth R.frameReach V c : imaginaryQuaternions) : ℍ[ℝ]))
      {V | hotCoreSites R V = C})
    (hset : ∀ a : Pc, (hotCaseGround R a.1.1 ⟨Y, a.1.2⟩).groundSetting.IsAdmissible)
    (hreg : ∀ s : ChartSetting R n, s.IsAdmissible → s.densitySplit.IsRegular) (l : ℝ) (y' : TorusSite n) :
    Measurable fun a : Pc => (hotCaseGround R a.1.1 ⟨Y, a.1.2⟩).groundSetting.blockActivity l y' := by
  let G : Pc → GasGround R n := fun a => hotCaseGround R a.1.1 ⟨Y, a.1.2⟩
  have hsame (a) : ShapeEquivalent (G a).state (G a₀).state := shapeEquivalent_of (hsh _ a.2)
  have hCe (a) : (G a).cut = (G a₀).cut := (hC _ a.2).trans (hC _ a₀.2).symm
  let F := (G a₀).freeBonds; let Yt := (G a₀).recordedSites
  let b := (G a₀).groundBases
  have hFe (a) : (G a).groundSetting.free = F := (groundSetting_free _).trans (freeBonds_eq (hCe a) (hsame a))
  have hYe (a) : (G a).groundSetting.support = Yt := (groundSetting_support _).trans (recordedSites_eq (hsame a))
  have hbe (a) : (G a).groundSetting.bases = b := (groundSetting_bases _).trans (groundBases_eq (hsame a))
  let lab : Pc → Yt → R.labels.Ω := fun a z => (G a).groundSetting.labelling ⟨z.1, by rw [hYe a]; exact z.2⟩
  have hfix (a) : withData (G a).groundSetting F Yt (lab a) b = (G a).groundSetting :=
    (GasWeight.eq_settingOfParts (G a).groundSetting (hYe a) (hFe a) rfl (hbe a)).symm
  let o : Pc → ChartSetting R n := fun a => (G a).settingWithFamily GasFamily.empty
  have hfixo (a) : withData (o a) F Yt (lab a) b = o a :=
    (GasWeight.eq_settingOfParts (o a) (hYe a) (hFe a) rfl (hbe a)).symm
  have hV : Measurable fun a : Pc => a.1.1 := measurable_fst.comp measurable_subtype_coe
  have hω : Measurable fun a : Pc => a.1.2 := measurable_snd.comp measurable_subtype_coe
  have hFm (c) (hc : c ∈ F) : c ∈ markedBonds R C := by
    have h1 : c ∈ markedBonds R (G a₀).cut := (Finset.mem_filter.mp hc).1
    rwa [show (G a₀).cut = C from hC _ a₀.2] at h1
  have hfr (c) (hc : c ∈ F) : Measurable fun a : Pc =>
      toCoords (frameCoord R.params R.anchorRadius R.depth R.frameReach a.1.1 c) :=
    measurable_toCoords (CoarseMeasurability.measurableQuaternion_of_continuousOn (hcont c (hFm c hc)) hV fun a => hC _ a.2)
  have hbo' : Measurable fun a : Pc => (o a).fine := by
    convert (measurable_storedField (R := R) Y).comp hω using 2 with a
    exact settingWithFamily_empty_fine (G a)
  have hbase : Measurable fun a : Pc => (G a).groundSetting.fine := by
    have h := measurable_withData_field (s := o) (F := F) (Yt := Yt) (lab := lab) (b := b) hV hbo' hfr
    convert h.comp (measurable_id.prodMk (measurable_const (a := (0 : FreeCoords F)))) using 2 with a
    exact congrArg (fun t : ChartSetting R n => t.field 0) (hfixo a).symm
  have hlab : Measurable lab := measurable_pi_iff.mpr fun z => by
    refine (inrEmbedding (β := Unit)).measurable_comp_iff.mp ?_
    convert (measurable_labelAt (R := R) Y z.1).comp hω using 1
    exact funext fun a => (labelAt_of_mem_groundSetting_support (G a) _ _).symm
  have hset' (a) : (withData (G a).groundSetting F Yt (lab a) b).IsAdmissible := by rw [hfix a]; exact hset a
  have hd (a) : ∀ ζ ∈ openBallsIn R F, DifferentiableAt ℝ (withData (G a).groundSetting F Yt (lab a) b).totalCost ζ :=
    fun ζ hζ => by
      obtain ⟨U, hU, hclosed, hc⟩ := (hreg _ (hset' a)).cost_smooth
      exact (hc.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hclosed ζ fun b => (hζ b).le))
  obtain ⟨hc, hj, hphi⟩ := measurable_parts_withData (s := fun a => (G a).groundSetting) (F := F) (Yt := Yt) (lab := lab) (b := b)
    hS hm hfit hch hσ hB hrow hρ hV hbase hfr hlab hset'
  have hz := measurable_activity (fun a => (withData (G a).groundSetting F Yt (lab a) b).densitySplit)
    l y' hρ hp hc hj hphi hd
  convert hz using 2 with a
  exact (congrArg (fun t : ChartSetting R n => t.blockActivity l y') (hfix a)).symm
end Piece
-- Ground Strata
variable (R) (Y : Finset (TorusSite n))
abbrev ActiveGround : Set (TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side)) :=
  {p | IsHullState R.params R.nextRange p.1 Y ∧
    ∀ X ∈ chainComponents R.nextRange Y, coarseFactorExpansion R n p.1 Y p.2 X ≠ 0}
theorem measurable_ground_by_shape
    (hF : ∀ X, Measurable fun p : TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side) =>
      coarseFactorExpansion R n p.1 Y p.2 X)
    (f : TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side) → ℝ)
    (hf : ∀ (P : Set (TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side))) (p₀ : P), P ⊆ ActiveGround R Y →
      (∀ p ∈ P, torusHotLumps R.params p.1 = torusHotLumps R.params p₀.1.1) →
      (∀ p ∈ P, ∀ z, labelShape (p.2 z) = labelShape (p₀.1.2 z)) → Measurable fun x : P => f x.1) :
    Measurable fun p => if p ∈ ActiveGround R Y then f p else 0 := by
  let A := ActiveGround R Y
  have hA : MeasurableSet A := by
    simp only [A, Set.ofPred_and, Set.ofPred_forall]
    exact (measurable_fst (measurableSet_setOf_isHullState R.params _ Y)).inter
      (Finset.measurableSet_biInter _ fun X _ => ((hF X) (measurableSet_singleton 0)).compl)
  let S : Finset (Finset (TorusSite n)) × (Y → Option (BlockShape R.params.side)) →
      Set (TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side)) := fun i =>
    A ∩ ({p | torusHotLumps R.params p.1 = i.1} ∩ {p | ∀ z, labelShape (p.2 z) = i.2 z})
  have hS (i) : MeasurableSet (S i) := by
    refine hA.inter ((measurable_fst (TorusLumps.measurableSet_hotLumpPredicate R.params n (· = i.1))).inter ?_)
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun z => ?_
    have hm : Measurable (fun p : TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side) => p.2 z) :=
      (measurable_pi_apply z).comp measurable_snd
    exact hm (measurableSet_configShape (i.2 z))
  refine measurable_active_cover (p := fun p => p ∈ ActiveGround R Y) hA S hS
    (fun p hp => ⟨(torusHotLumps R.params p.1, fun z => labelShape (p.2 z)), hp, rfl, fun _ => rfl⟩) f fun i => ?_
  rcases isEmpty_or_nonempty (↥(S i)) with he | hp₀
  · exact @measurable_of_empty _ _ _ _ he _
  obtain ⟨p₀⟩ := hp₀
  exact hf (S i) p₀ (fun _ hp => hp.1) (fun _ hp => hp.2.1.trans p₀.2.2.1.symm)
    (fun _ hp z => (hp.2.2 z).trans (p₀.2.2.2 z).symm)
end BlockActivityMeasurability
open ColdStepAtMirrorFrames
theorem densitySplitRegular_holds (hshare : ShareMeasurability.LevelShareOffHotMeasurable)
    (hcost : CostHessianFloor) (hsize : LogJacobianBound)
    (hmean : MeasurableContourMeanStatement) (hosc : BlockDensityOscillationBound) : DensitySplitRegular := by
  obtain ⟨rt₀, hrt₀, hfloor⟩ := hcost; refine ⟨rt₀, hrt₀, fun T hT hrt => ?_⟩
  obtain ⟨C₁, y₁, _, hfloor'⟩ := hfloor T hT hrt; obtain ⟨C₂, y₂, _, hbound⟩ := hsize T hT
  set N : ℕ := 4 * T.n₀ + 2 ^ 16 + T.side + 2 with hN
  refine ⟨max (max (max T.floorMin y₁) (max y₂ ((N : ℝ) ^ 100))) 1, fun y hy R hR n _ hn s hs => ?_⟩
  obtain ⟨⟨⟨hy1, hy2⟩, ⟨hy3, hy4⟩⟩, hy5⟩ :=
    (max_le_iff.mp hy).imp (fun h => (max_le_iff.mp h).imp max_le_iff.mp max_le_iff.mp) id
  have hxy := hR.le_coupling; have hadm : R.params.Admissible := hR.params_admissible hT hy1
  have hx : 0 < R.coupling := by linarith
  have hr : N ≤ R.range := TorusLumps.le_clusterRange_of_nat_pow_le (hy4.trans hxy)
  have hρ := R.ballRadius_pos_of_threshold hadm.σ_pos
  have hosc' := hosc R n s hadm hadm.E_ge hx (by rw [hR.n₀_eq]; omega) (by rw [hR.side_eq]; omega)
    hR.isStep.1 (by rw [hR.n₀_eq]; exact hn) hs
  obtain ⟨hch, hσ⟩ := stepColdBounds hT hR
  obtain ⟨-, hj, hφ⟩ := BlockActivityMeasurability.measurable_parts_withData
    (s := fun _ : Unit => s) (F := s.free) (Yt := s.support) (lab := fun _ => s.labelling) (b := s.bases)
    hshare hmean hadm hch hσ (IsBlockTorusSide.of_coarse_floor (hR.n₀_eq.symm ▸ hn))
    hR.isStep.1 (R.ballRadius_pos_of_threshold hadm.σ_pos)
    measurable_const measurable_const (fun _ _ => measurable_const) measurable_const (fun _ => hs)
  obtain ⟨U, hUo, hUb, hUc⟩ := (hfloor' y hy2 R hR n hn s hs).toDecayBounds.contDiffOn_nhds
  have hballs : ∀ η ∈ openBallsIn R s.free, s.InBalls η := fun η h b => (h b).le
  refine ⟨⟨U, hUo, hUb, hUc.of_le (by norm_num)⟩, fun Y => ?_, fun Y => ?_, ?_⟩
  · have hm := (hj Y).comp (measurable_const.prodMk measurable_id : Measurable fun η : FreeCoords s.free => ((), η))
    simp only [Function.comp_def] at hm; exact hm.indicator (measurableSet_openBallsIn (R := R))
  · have hm := (hφ Y).comp (measurable_const.prodMk measurable_id : Measurable fun η : FreeCoords s.free => ((), η))
    simp only [Function.comp_def] at hm
    convert hm.indicator (measurableSet_openBallsIn (R := R)) using 1
    exact Set.indicator_congr fun η h => (congrArg (s.blockDensityAt Y) (Set.indicator_of_mem h id)).symm
  · let M := (R.params.side : ℝ) ^ 4 * (4 * R.params.E + 2) + ∑ Y, |s.blockDensityAt Y 0|
    refine ⟨max M (C₂ * Real.log R.coupling), fun η h Y => ⟨?_, ?_⟩⟩
    · exact (hbound y R hR.params_eq hR.anchorRadius_eq (hy3.trans hxy) n s Y η (hballs η h)).trans (le_max_right _ _)
    · have hb := hosc' Y η 0 (hballs η h) (s.inBalls_zero hρ.le)
      refine le_trans ?_ (le_max_left M _)
      exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hb)).trans
        (add_le_add le_rfl (Finset.single_le_sum (f := fun Y => |s.blockDensityAt Y 0|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ Y)))
open Dobrushin
namespace GasWeight
theorem measurable_sum_getRight {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : α → Unit ⊕ β}
    (hf : Measurable f) (h : ∀ a, (f a).isRight = true) : Measurable fun a => (f a).getRight (h a) := by
  refine (inrEmbedding (β := Unit)).measurable_comp_iff.mp ?_
  simpa only [Function.comp_def, Sum.inr_getRight] using hf
variable {n : ℕ} {R : StepSetup}
section Family
variable {X : Type*} [MeasurableSpace X] (V : TorusField n) (top : Finset (TorusSite n))
  (Yt : Finset (TorusSite (n * R.params.side))) (free bad : Finset (TorusBond (n * R.params.side)))
  (b : BaseChoice R.params.side n)
theorem measurable_field_prod (base : X → TorusField (n * R.params.side)) (ω : X → Yt → R.labels.Ω)
    (hb : Measurable base) :
    Measurable fun p : X × FreeCoords free => (settingOfParts V top Yt free bad b (base p.1) (ω p.1)).field p.2 :=
  measurable_field_coordinates (fun _ => V) (fun _ => top) Yt free bad b base ω measurable_const hb (fun _ _ => measurable_const)
end Family
open BlockActivityMeasurability
section Mass
variable [NeZero n] {X : Type} [MeasurableSpace X] {T : ParameterAssignment} {y : ℝ}
  (G : GasGround R n) (hT : T.Admissible) (hR : R.OnParameters T y) (hG : G.IsCanonicalGround)
  (hfit : R.params.Admissible) (hS : ShareMeasurability.LevelShareOffHotMeasurable) (hM : MeasurableContourMeanStatement)
  (Yt : Finset (TorusSite (n * R.params.side))) (free bad : Finset (TorusBond (n * R.params.side)))
  (b : BaseChoice R.params.side n) (base : X → TorusField (n * R.params.side))
  (ω : X → Yt → R.labels.Ω) (hb : Measurable base) (hω : Measurable ω)
  (hs : ∀ x, (settingOfParts G.coarse G.region Yt free bad b (base x) (ω x)).IsAdmissible)
include hT hR hG hfit hS hM hb hω hs
theorem measurable_chartDensity_family :
    Measurable fun p : X × FreeCoords free =>
      let s := settingOfParts G.coarse G.region Yt free bad b (base p.1) (ω p.1)
      s.cutoffProduct p.2 * Real.exp (-s.potential p.2) := by
  have hside := IsBlockTorusSide.of_coarse_floor (GasGround.canonical_side_le hG)
  let s := fun x => settingOfParts G.coarse G.region Yt free bad b (base x) (ω x)
  obtain ⟨hch, hσ⟩ := stepColdBounds hT hR
  obtain ⟨hc, hj, hφ⟩ := measurable_parts_withData (s := s) (F := free) (Yt := Yt) (lab := ω) (b := b)
    hS hM hfit hch hσ hside hR.isStep.1 (R.ballRadius_pos_of_threshold hfit.σ_pos) measurable_const hb (fun c _ =>
      measurable_const (a := toCoords (frameCoord R.params R.anchorRadius R.depth R.frameReach G.coarse c))) hω hs
  have hcut : Measurable fun p : X × FreeCoords free => cutoffProd (R := R) p.2 :=
    (measurable_cutoffProd (hR.cutoff_at_ball hT)).comp measurable_snd
  have hpot : Measurable fun p : X × FreeCoords free => ∑ Y : TorusSite n, (R.coupling *
    (s p.1).blockCostAt Y p.2 - (s p.1).blockDensityAt Y (inside R p.2) - (s p.1).logJacobianAt Y p.2) :=
    Finset.measurable_fun_sum _ fun Y _ => (((hc Y).const_mul R.coupling).sub (hφ Y)).sub (hj Y)
  convert hcut.mul hpot.neg.exp using 2 with p
  by_cases hη : p.2 ∈ openBallsIn R free
  · simp only [s, settingOfParts, Pi.mul_apply, Pi.neg_apply, inside, Set.indicator_of_mem hη, id_eq] <;> rfl
  · change cutoffProd (R := R) p.2 * _ = cutoffProd (R := R) p.2 * _
    rw [cutoffProd_eq_zero hη, zero_mul, zero_mul]
theorem measurable_weightedMean_family (F : X × FreeCoords free → ℝ) (hF : Measurable F) :
    Measurable fun x =>
      let s := settingOfParts G.coarse G.region Yt free bad b (base x) (ω x)
      weightedMean (fun η => s.cutoffProduct η * Real.exp (-s.potential η)) fun η => F (x, η) := by
  have hD := measurable_chartDensity_family G hT hR hG hfit hS hM Yt free bad b base ω hb hω hs
  have h1 := (hF.mul hD).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (FreeCoords free)))
  have h2 := hD.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (FreeCoords free)))
  exact h1.measurable.div h2.measurable
end Mass
section Gas
variable [NeZero n] {X : Type*} [MeasurableSpace X]
def supportSites (H : Set (GasSupport R n)) : Finset (TorusSite (n * R.params.side)) :=
  (Finset.univ.filter fun θ => θ ∈ H).biUnion Prod.snd
def freeBondsUnder (G : GasGround R n) (H : Set (GasSupport R n)) : Finset (TorusBond (n * R.params.side)) :=
  G.freeBonds.filter fun e => ¬ ∃ θ : GasSupport R n, θ ∈ H ∧ e ∈ θ.coreBonds
def badBondsUnder (G : GasGround R n) (H : Set (GasSupport R n)) : Finset (TorusBond (n * R.params.side)) :=
  G.recordedBad ∪ (Finset.univ.filter fun θ => θ ∈ H).biUnion Prod.fst ∪
    (chartBonds R.params.side n).filter fun c => parentBlock R.params.side c.1 ∈ G.cut
variable (G : GasGround R n) (γ : X → GasFamily R n) (H : Set (GasSupport R n))
  (hγ : ∀ θ, Measurable fun x => γ x θ) (hH : ∀ x θ, (γ x).Occupies θ ↔ θ ∈ H)
include hγ hH
theorem measurable_of_pick {β : Type*} [MeasurableSpace β] (Q : GasSupport R n → Prop)
    (v : ∀ θ : GasSupport R n, SupportState θ → Q θ → β) (hv : ∀ θ (h : Q θ), Measurable fun s => v θ s h)
    (h0 : ∃ θ, θ ∈ H ∧ Q θ) (f : X → β) (hf : ∀ x (h : ∃ θ, (γ x).Occupies θ ∧ Q θ),
      f x = v h.choose ((γ x).state h.choose_spec.1) h.choose_spec.2) : Measurable f := by
  have hc := h0.choose_spec
  have e : f = fun x => v h0.choose ((γ x).state ((hH x _).2 hc.1)) hc.2 := funext fun x => by
    have hx : ∃ θ, (γ x).Occupies θ ∧ Q θ := ⟨h0.choose, (hH x _).2 hc.1, hc.2⟩; rw [hf x hx]
    have key : ∀ (θ₁ : GasSupport R n) (h₁ : (γ x).Occupies θ₁ ∧ Q θ₁), θ₁ = h0.choose →
        v θ₁ ((γ x).state h₁.1) h₁.2 = v h0.choose ((γ x).state ((hH x _).2 hc.1)) hc.2 := by
      rintro _ _ rfl; rfl
    exact key _ hx.choose_spec (InBoxTransfer.exists_choose_congr (funext fun θ => propext (and_congr_left' (hH x θ))) hx h0)
  exact e.symm ▸ (hv _ hc.2).comp (measurable_sum_getRight (hγ h0.choose) _)
private theorem measurable_readState {α : Type} [MeasurableSpace α] (P : GasSupport R n → Prop)
    (v : ∀ θ, SupportState θ → P θ → α) (hv : ∀ θ (h : P θ), Measurable fun s => v θ s h) :
    Measurable fun x => (γ x).readState P v := by
  by_cases h : ∃ θ, θ ∈ H ∧ P θ
  · exact measurable_of_pick γ H hγ hH P (fun θ s m => Sum.inr (v θ s m))
      (fun θ m => measurable_inr.comp (hv θ m)) h _ (fun x hx => dif_pos hx)
  · have he (x : X) : (γ x).readState P v = Sum.inl () := dif_neg fun ⟨θ, hθ, m⟩ => h ⟨θ, (hH x θ).mp hθ, m⟩
    simp only [he]; exact measurable_const
theorem measurable_fieldAt (e : TorusBond (n * R.params.side)) : Measurable fun x => (γ x).fieldAt e := by
  exact measurable_readState γ H hγ hH (fun θ => e ∈ θ.coreBonds) (fun _ s m => s.1 ⟨e, m⟩)
    (fun _ _ => (measurable_pi_apply _).comp measurable_fst)
theorem measurable_baseAt (y : TorusSite n) : Measurable fun x => (γ x).baseAt y := by
  exact measurable_readState γ H hγ hH (fun θ => y ∈ θ.core) (fun _ s m => s.2.2 ⟨y, m⟩)
    (fun _ _ => (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))
omit hγ [MeasurableSpace X] in
theorem sites_eq_supportSites (x : X) : (γ x).sites = supportSites H := by
  ext z; simp [GasFamily.sites, supportSites, hH]
theorem measurable_settingWithFamily_fine : Measurable fun x => (G.settingWithFamily (γ x)).fine := by
  refine measurable_pi_iff.mpr fun y => measurable_pi_iff.mpr fun i => ?_
  have hm := (StateMeasurability.measurable_getOrDefault (α := UnitQuaternion)).comp
    ((measurable_fieldAt γ H hγ hH (y, i)).prodMk
      (measurable_const (a := G.state.fieldWithStoredLinks (trivialField _) y i)))
  convert hm using 1; funext x
  show (match (γ x).fieldAt (y, i) with
      | Sum.inr g => g
      | Sum.inl _ => G.state.fieldWithStoredLinks (trivialField _) y i) = _
  cases h : (γ x).fieldAt (y, i) <;> simp [Function.comp_apply, h] <;> rfl
omit hγ [MeasurableSpace X] in
theorem support_settingOf (x : X) : (G.settingOf (γ x)).support = G.recordedSites ∪ supportSites H := by
  show G.recordedSites ∪ (γ x).sites = _; rw [sites_eq_supportSites γ H hH x]
omit hγ [MeasurableSpace X] in
theorem free_settingOf (x : X) : (G.settingOf (γ x)).free = freeBondsUnder G H := by
  show G.freeBonds.filter (fun c => (γ x).fieldAt c = Sum.inl ()) = _
  ext e; simp only [freeBondsUnder, Finset.mem_filter]
  simp only [BoxAgreement.fieldAt_eq_inl_iff, hH x]
omit hγ [MeasurableSpace X] in
theorem bad_settingOf (x : X) : (G.settingOf (γ x)).bad = badBondsUnder G H := by
  show G.recordedBad ∪ (Finset.univ.filter fun θ => (γ x).Occupies θ).biUnion Prod.fst ∪
    (chartBonds R.params.side n).filter (fun c => parentBlock R.params.side c.1 ∈ G.cut) = _
  ext e; simp [badBondsUnder, hH]
theorem measurable_labelling :
    Measurable fun (x : X) (z : (G.recordedSites ∪ supportSites H : Finset (TorusSite (n * R.params.side)))) =>
      (G.settingOf (γ x)).labelling ⟨z.1, (support_settingOf G γ H hH x).symm ▸ z.2⟩ := by
  refine measurable_pi_iff.mpr fun z => ?_; by_cases hz : z.1 ∈ supportSites H
  · have hx : ∀ x, z.1 ∈ (γ x).sites := fun x => by rw [sites_eq_supportSites γ H hH x]; exact hz
    have h0 : ∃ θ : GasSupport R n, θ ∈ H ∧ z.1 ∈ θ.2 := by
      obtain ⟨θ, hθ, hzθ⟩ := Finset.mem_biUnion.mp hz; exact ⟨θ, (Finset.mem_filter.mp hθ).2, hzθ⟩
    refine measurable_of_pick γ H hγ hH (fun θ : GasSupport R n => z.1 ∈ θ.2) (fun θ s h => s.2.1 ⟨z.1, h⟩) ?_ h0 _ ?_
    · exact fun θ h => (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    · intro x h
      show (if h' : z.1 ∈ (γ x).sites then (γ x).labelAt h' else _) = _
      rw [dif_pos (hx x)]; rfl
  · have hs : z.1 ∈ G.recordedSites := (Finset.mem_union.mp z.2).resolve_right hz
    convert (measurable_const (a := G.recordedLabel ⟨z.1, hs⟩) (β := X)) using 1; funext x
    show (if h' : z.1 ∈ (γ x).sites then (γ x).labelAt h' else _) = _
    rw [dif_neg (fun h' => hz (by rwa [sites_eq_supportSites γ H hH x] at h'))]
theorem measurable_settingOf_fine : Measurable fun x => (G.settingOf (γ x)).fine := by
  have e (x) : (G.settingOf (γ x)).fine =
      frameField R (freeBondsUnder G H) G.coarse (G.settingWithFamily (γ x)).fine := by
    change (G.settingWithFamily (γ x)).field 0 = _
    rw [ChartSetting.field_zero, ← free_settingOf G γ H hH x]; rfl
  simp only [e]
  exact (continuous_frameField _ _).measurable.comp (measurable_settingWithFamily_fine G γ H hγ hH)
end Gas
section Top
variable [NeZero n] (G : GasGround R n)
theorem measurableSet_vacant (i : G.GasSpin) : MeasurableSet {σ : G.Config | σ i = Sum.inl ()} :=
  (show Measurable fun σ : G.Config => σ i from measurable_pi_apply i)
    (ClusterExpansionOfAStep.measurableSet_vacant (α := G.SpinState i))
theorem measurableSet_admissible : MeasurableSet {σ : G.Config | G.pairConstraint.IsAdmissible σ} := by
  simp only [PairConstraint.IsAdmissible, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (measurableSet_vacant G i).union ((measurableSet_vacant G j).union (MeasurableSet.const _))
end Top
def MeasurableOnSettingFamilies {β : Type*} [MeasurableSpace β] [NeZero n] (G : GasGround R n) (Ψ : ChartSetting R n → β) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (Yt : Finset (TorusSite (n * R.params.side)))
    (free bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n)
    (base : X → TorusField (n * R.params.side)) (ω : X → Yt → R.labels.Ω), Measurable base → Measurable ω →
    (∀ x, (settingOfParts G.coarse G.region Yt free bad b (base x) (ω x)).IsAdmissible) →
    Measurable fun x => Ψ (settingOfParts G.coarse G.region Yt free bad b (base x) (ω x))
section Gas
variable [NeZero n] {X : Type} [MeasurableSpace X]
variable (G : GasGround R n) (γ : X → GasFamily R n) (H : Set (GasSupport R n))
  (hγ : ∀ θ, Measurable fun x => γ x θ) (hH : ∀ x θ, (γ x).Occupies θ ↔ θ ∈ H)
include hγ hH
theorem measurable_family_of_fixed_parts {β : Type*} [MeasurableSpace β] (Ψ : ChartSetting R n → β)
    (hΨ : MeasurableOnSettingFamilies G Ψ) (b : BaseChoice R.params.side n) (hb : ∀ x, (G.settingOf (γ x)).bases = b)
    (hs : ∀ x, (G.settingOf (γ x)).IsAdmissible) : Measurable fun x => Ψ (G.settingOf (γ x)) := by
  have e (x) := eq_settingOfParts (G.settingOf (γ x)) (support_settingOf G γ H hH x)
    (free_settingOf G γ H hH x) (bad_settingOf G γ H hH x) (hb x)
  have hm := hΨ (G.recordedSites ∪ supportSites H) (freeBondsUnder G H) (badBondsUnder G H) b
    (fun x => (G.settingOf (γ x)).fine) (fun x z => (G.settingOf (γ x)).labelling
    ⟨z.1, (support_settingOf G γ H hH x).symm ▸ z.2⟩) (measurable_settingOf_fine G γ H hγ hH)
    (measurable_labelling G γ H hγ hH) (fun x => (congrArg ChartSetting.IsAdmissible (e x)).mp (hs x))
  convert hm using 2 with x; exact congrArg Ψ (e x)

/-- With the occupied supports fixed, the only discrete choices left are the offsets. -/
theorem measurable_family_on_support {β : Type*} [MeasurableSpace β]
    (Ψ : ChartSetting R n → β) (hΨ : MeasurableOnSettingFamilies G Ψ)
    (hs : ∀ x, (G.settingOf (γ x)).IsAdmissible) : Measurable fun x => Ψ (G.settingOf (γ x)) := by
  have : MeasurableSingletonClass (WithNone (BlockOffset R.params.side)) :=
    ⟨fun o => ⟨(Set.to_countable (Sum.inl ⁻¹' {o})).measurableSet, (Set.to_countable (Sum.inr ⁻¹' {o})).measurableSet⟩⟩
  have hm : Measurable fun x => (γ x).baseAt := measurable_pi_iff.mpr (measurable_baseAt γ H hγ hH)
  refine StateMeasurability.measurable_of_countable_cover
    (fun o : Set.range (fun x => (γ x).baseAt) => {x | (γ x).baseAt = o.1})
    (fun o => hm (measurableSet_singleton o.1)) (fun x => ⟨⟨_, x, rfl⟩, rfl⟩) fun o => ?_
  obtain ⟨o, x₀, rfl⟩ := o
  refine measurable_family_of_fixed_parts G (fun x : ↥{x | (γ x).baseAt = (γ x₀).baseAt} => γ x.1) H
    (fun θ => (hγ θ).comp measurable_subtype_coe) (fun x => hH x.1) Ψ hΨ
    (G.settingOf (γ x₀)).bases (fun x => ?_) (fun x => hs x.1)
  have e : (γ x.1).baseAt = (γ x₀).baseAt := x.2
  simp only [GasGround.settingOf, GasGround.settingWithFamily, e]
end Gas
open SpinFamilies
variable [NeZero n] (G : GasGround R n)
variable (hset : ∀ σ : G.Config, G.pairConstraint.IsAdmissible σ → (G.settingOf (G.familyOf σ)).IsAdmissible)
include hset
theorem measurable_on_admissible_configs {β : Type*} [MeasurableSpace β] [Zero β]
    (Ψ : ChartSetting R n → Finset (TorusBond (n * R.params.side)) → β)
    (hΨ : ∀ bd, MeasurableOnSettingFamilies G (fun s => Ψ s bd)) :
    Measurable fun σ : G.Config =>
      if G.pairConstraint.IsAdmissible σ then Ψ (G.settingOf (G.familyOf σ)) (G.badBondsOf σ) else 0 := by
  refine measurable_of_valuesOn fun Γ => ?_; by_cases hΓ : G.IsPairwiseFarApart Γ
  · simp only [isAdmissible_valuesOn, hΓ, if_true, badBondsOf_valuesOn]
    let γ := fun τ : ∀ i : Γ, G.SpinState i => G.familyOf (valuesOn Γ τ)
    refine measurable_family_on_support G γ {θ | ∃ i : Γ, i.1.1 = θ} ?_ ?_
      (fun s => Ψ s (G.familyBadBonds Γ)) (hΨ (G.familyBadBonds Γ))
      (fun τ => hset _ ((isAdmissible_valuesOn (G := G) τ).mpr hΓ))
    · intro θ; simp only [γ, familyOf_valuesOn, GasGround.familyData]; split_ifs with h
      · have hv := WithNoneProduct.measurable_valuesOn (S := fun j : G.GasSpin => SupportState j.1) Γ
        have hm : Measurable fun τ : ∀ i : Γ, G.SpinState i => fun i => (τ i).1 :=
          measurable_pi_iff.mpr fun i => measurable_subtypeVal.comp (measurable_pi_apply i)
        exact ((measurable_pi_iff.mp hv) ⟨θ, h⟩).comp hm
      · exact measurable_const
    · intro τ θ; unfold γ
      rw [familyOf_valuesOn, occupies_familyData_iff]; rfl
  · simp only [isAdmissible_valuesOn, hΓ, if_false]; exact measurable_const
end GasWeight
theorem _root_.YangMills.Construction.WeightedResponses.gasIntegrandMeasurable_proof (hC : GasConfigIsAdmissibleSetting)
    (hM : MeasurableContourMeanStatement) (hS : ShareMeasurability.LevelShareOffHotMeasurable) :
    WeightedResponses.gasIntegrandMeasurableStatement := fun T hT => by
  obtain ⟨y₀, hy⟩ := hC T hT; refine ⟨max y₀ T.floorMin, fun y hy' R hR hx n _ G hG F hF => ?_⟩
  obtain ⟨hy0, hyT⟩ := max_le_iff.mp hy'; have hfit := hR.params_admissible hT hyT
  refine GasWeight.measurable_on_admissible_configs G (hy y hy0 R hR hx n G hG) (fun s bd => s.settingIntegral F bd) ?_
  intro bd X _ Yt free bad b base ω hb hω hs
  have hD := GasWeight.measurable_chartDensity_family G hT hR hG hfit hS hM Yt free bad b base ω hb hω hs
  have hJ := GasWeight.measurable_field_prod G.coarse G.region Yt free bad b base ω hb
  have hFm := (hF.measurable Yt bd b).comp (hJ.prodMk (hω.comp measurable_fst))
  exact (hFm.mul (ENNReal.measurable_ofReal.comp hD)).lintegral_prod_right'
    (ν := (volume : Measure (FreeCoords free)))
end YangMills.Construction.ClusterExpansionOfAStep
end
namespace YangMills.Construction.SliceStates
open BlockAverages LumpContours ColdStepAtMirrorFrames TorusLumps TorusFields StepSettings StepCosts ClusterExpansionOfAStep
variable {R : StepSetup} {n : ℕ} [NeZero n]
variable {Y YP : Finset (TorusSite n)} (ω : Y → CoarseLabel R.labels.Ω R.params.side)
section Glue
variable (ν : YP → CoarseLabel R.labels.Ω R.params.side)
noncomputable def glueState : CoarseState R n := ⟨Y, glueLabel Y YP ω ν⟩
theorem markAt_glueState_of_mem (hsub : YP ⊆ Y) {y : TorusSite n} (hy : y ∈ YP) :
    (glueState ω ν).markAt y = CoarseState.markAt (⟨YP, ν⟩ : CoarseState R n) y := by
  simp only [CoarseState.markAt, glueState, (hsub hy : y ∈ Y), dif_pos, glueLabel, hy]
theorem markAt_glueState_of_not_mem {y : TorusSite n} (hy : y ∉ YP) :
    (glueState ω ν).markAt y = CoarseState.markAt (⟨Y, ω⟩ : CoarseState R n) y := by
  simp only [CoarseState.markAt, glueState, glueLabel, dif_neg hy]
theorem labelAt_glueState_of_mem (hsub : YP ⊆ Y) {z : TorusSite (n * R.params.side)}
    (hy : parentBlock R.params.side z ∈ YP) :
    (glueState ω ν).labelAt z = CoarseState.labelAt (⟨YP, ν⟩ : CoarseState R n) z := by
  unfold CoarseState.labelAt; rw [markAt_glueState_of_mem ω ν hsub hy]
end Glue
section Slice
variable (σ : YP → Option (BlockShape R.params.side)) (g : ShapeLinkData σ)
noncomputable def sliceState (u : ShapeLabelData R.labels.Ω σ) : CoarseState R n := glueState ω (labelsOfShapes σ (u, g))
open StateMeasurability ClusterExpansionOfAStep.BlockActivityMeasurability in
theorem shapeEquivalent_sliceState (u u' : ShapeLabelData R.labels.Ω σ) :
    ShapeEquivalent (sliceState ω σ g u) (sliceState ω σ g u') := by
  unfold sliceState glueState; apply shapeEquivalent_of; intro y
  by_cases hy : y.1 ∈ YP
  · simp only [glueLabel, dif_pos hy, labelsOfShapes]
    rw [labelShape_labelOfShape, labelShape_labelOfShape]
  · simp only [glueLabel, dif_neg hy]
theorem storedField_sliceState (hsub : YP ⊆ Y) (u u' : ShapeLabelData R.labels.Ω σ) :
    (sliceState ω σ g u).storedField = (sliceState ω σ g u').storedField := by
  funext x i; by_cases hy : parentBlock R.params.side x ∈ YP
  · have key (v : ShapeLabelData R.labels.Ω σ) : (sliceState ω σ g v).storedField x i =
        (shapeState (R := R) YP σ (v, g)).fieldWithStoredLinks (trivialField _) x i := by
      unfold sliceState CoarseState.storedField CoarseState.fieldWithStoredLinks
      rw [markAt_glueState_of_mem _ _ hsub hy]
    rw [key, key, fieldWithStoredLinks_shapeState, fieldWithStoredLinks_shapeState]
  · unfold sliceState CoarseState.storedField CoarseState.fieldWithStoredLinks
    rw [markAt_glueState_of_not_mem _ _ hy, markAt_glueState_of_not_mem _ _ hy]
end Slice
end YangMills.Construction.SliceStates
