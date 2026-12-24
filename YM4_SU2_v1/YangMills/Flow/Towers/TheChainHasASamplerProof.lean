import YangMills.Expansion.FreeEnergy.NoisesOfTheChain
import YangMills.Response.Contours.EnergyNearAClassProof
set_option linter.constructorNameAsVariable false
open MeasureTheory ProbabilityTheory
open scoped unitInterval Quaternion
namespace YangMills.Construction.CellWindows
open TorusFields TorusLumps TorusContours StepSettings StepCosts TopLevelSites TorusBalls BlockAverages LumpContours
private theorem readAtLevel_congr {L n : ℕ} [NeZero L] [NeZero n] {Z : Finset (TorusSite n)} {W W' : TorusField
    (n * L)} (h : ChainNoise.AgreeAbove L Z W W') (x : (stepBlockFrame L n).Site 0) (i : Fin 4) (hx : parentBlock L
    (toTorusSite (n * L) x) ∈ Z) (hx' : parentBlock L (toTorusSite (n * L) (x + BlockAverages.unitStep 0 i)) ∈ Z) :
    readAtLevel (stepBlockFrame L n) 0 W x i = readAtLevel (stepBlockFrame L n) 0 W' x i := by
  have e : toTorusSite (n * L) (x + BlockAverages.unitStep 0 i) =
      toTorusSite (n * L) x + TorusFields.unitStep (n * L) i := by
    rw [TopLevelSites.toTorusSite_add (fun k => stepBlockFrame_period_zero k),
      TopLevelSites.toTorusSite_unitStep (fun k => stepBlockFrame_period_zero k)]
  exact h (toTorusSite (n * L) x, i) hx (by rwa [e] at hx')
section
variable {ℓ : StepParameters} {n : ℕ} [NeZero n]
-- Lumps
private theorem mem_fineHotLumps_of_agree (hfit : ℓ.Admissible) {W W' : TorusField (n * ℓ.side)} {y : TorusSite n}
    {Z : Finset (TorusSite n)} (hZ : thickening 3 {y} ⊆ Z) (hag : ChainNoise.AgreeAbove ℓ.side Z W W')
    {l : Finset ((stepBlockFrame ℓ.side n).Site 0)} (hl : l ∈ fineHotLumps ℓ (fineLevelField ℓ n W)) (hsub : l ⊆
    cutBelow 0 (cellBall (F := stepBlockFrame ℓ.side n) (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 y) 2)) :
    l ∈ fineHotLumps ℓ (fineLevelField ℓ n W') := by
  classical
  have hm := ClusterExpansionOfAStep.CoarseFactors.mem_stepHotLumps_iff (n := n)
  obtain ⟨z, -, hd, x, μ, ν, hμ, hs, hz, hlz⟩ :=
    InBoxTransfer.exists_corner_of_hotLump_below hfit ((hm ℓ W l).mp hl) hsub
  erw [TopLevelSites.toTorusSite_torusSiteInFrame (fun i => stepBlockFrame_period_one i)] at hd
  refine (hm ℓ W' l).mpr ((mem_torusHotLumps_iff ℓ hfit (Dvd.intro_left n rfl) W' _).mpr
    ⟨x, μ, ν, hμ, hs.trans_eq ?_, z, hz, hlz⟩)
  refine curvature_eq_on_vertices (P := fun u => parentBlock ℓ.side u ∈ Z)
    (fun u i => hag (u, i)) fun u hu => hZ (HullTrees.mem_box_iff.mpr ?_)
  have hu4 := TorusLumps.supDist_le_four_of_mem_plaquetteVertices (x, μ, ν) hu hz
  have hdiv : TorusFields.supDist u z / ℓ.side = 0 := Nat.div_eq_of_lt (by have := hfit.L_ge; omega)
  refine (TorusFields.supDist_triangle _ (parentBlock ℓ.side z) y).trans (Nat.add_le_add ?_ hd)
  exact (TorusBalls.supDist_parentBlock_le_div_add_one ℓ.side u z).trans_eq (by rw [hdiv])
theorem nearbyLumps_eq_of_agree (hfit : ℓ.Admissible) {W W' : TorusField (n * ℓ.side)} {y : TorusSite n}
    {Z : Finset (TorusSite n)} (hZ : thickening 3 {y} ⊆ Z) (hag : ChainNoise.AgreeAbove ℓ.side Z W W') :
    nearbyLumps (fineHotLumps ℓ (fineLevelField ℓ n W)) (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 y) =
    nearbyLumps (fineHotLumps ℓ (fineLevelField ℓ n W')) (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 y) := by
  refine TorusLumps.nearbyLumps_eq_of_mem_iff fun _ hsub => ⟨fun h => mem_fineHotLumps_of_agree hfit hZ hag h hsub, ?_⟩
  exact fun h => mem_fineHotLumps_of_agree hfit hZ (fun c u v => (hag c u v).symm) h hsub
-- Means
theorem contourMean_eq_of_agree (hfit : ℓ.Admissible) {W W' : TorusField (n * ℓ.side)}
    {b b' : BaseChoice ℓ.side n} {c : TorusBond n} (hag : ChainNoise.AgreeAbove ℓ.side (HullTrees.box c.1 4) W W')
    (u₀ : b (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 c.1) ∈
      sitesBelow 0 (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 c.1))
    (u₁ : b (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 (c.1 + TorusFields.unitStep n c.2)) ∈
      sitesBelow 0 (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 (c.1 + TorusFields.unitStep n c.2)))
    (b₀ : b (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 c.1) = b' (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 c.1))
    (b₁ : b (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 (c.1 + TorusFields.unitStep n c.2)) =
      b' (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 (c.1 + TorusFields.unitStep n c.2))) :
    contourMean ℓ.baseDepth (fineHotLumps ℓ (fineLevelField ℓ n W)) b (fineLevelField ℓ n W)
        (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 c.1, c.2) =
      contourMean ℓ.baseDepth (fineHotLumps ℓ (fineLevelField ℓ n W')) b' (fineLevelField ℓ n W')
        (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 c.1, c.2) := by
  let Z := HullTrees.box c.1 4
  have hEnd : TorusFields.supDist (c.1 + TorusFields.unitStep n c.2) c.1 ≤ 1 := by
    rw [TorusFields.supDist_comm]; exact supDist_add_unitStep_le _ _
  have hStart : TorusFields.supDist c.1 c.1 ≤ 1 := by simp [TorusFields.supDist_self]
  have hZ (y) (hy : TorusFields.supDist y c.1 ≤ 1) : thickening 3 {y} ⊆ Z := by
    exact @fun z hz => HullTrees.mem_box_iff.2 ((TorusFields.supDist_triangle z y c.1).trans
      (Nat.add_le_add (HullTrees.mem_box_iff.1 hz) hy))
  have e₀ := nearbyLumps_eq_of_agree hfit (hZ _ hStart) hag
  have e₁ := nearbyLumps_eq_of_agree hfit (hZ _ hEnd) hag
  have hstep := TopLevelSites.torusSiteInFrame_step (F := stepBlockFrame ℓ.side n) (j := 1)
    TorusContours.stepBlockFrame_period_one c.1 c.2
  rw [hstep] at e₁ b₁ u₁; by_cases hn : 2 ≤ n
  · let y : (stepBlockFrame ℓ.side n).Cell := torusSiteInFrame (stepBlockFrame ℓ.side n) 1 c.1
    have parent (a : TorusSite n) (ha : TorusFields.supDist a c.1 ≤ 1)
        (x : (stepBlockFrame ℓ.side n).Site 0) (hx : x ∈ sitesBelow 0 (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 a)) :
        parentBlock ℓ.side (toTorusSite (n * ℓ.side) x) ∈ Z := by
      obtain ⟨w, hw, rfl⟩ := (TorusContours.mem_sitesBelow_iff (F := stepBlockFrame ℓ.side n) _ x).mp hx
      erw [parentBlock_siteAtOffset (L := ℓ.side) (n := n) _ hw,
        toTorusSite_torusSiteInFrame (fun k => stepBlockFrame_period_one k)]
      exact HullTrees.mem_box_iff.2 (ha.trans (by decide))
    have inside (x : (stepBlockFrame ℓ.side n).Site 0) (hx : x ∈ sitesBelow 0 y ∨
      x ∈ sitesBelow 0 (y + BlockAverages.unitStep 1 c.2)) : parentBlock ℓ.side (toTorusSite (n * ℓ.side) x) ∈ Z := by
      rcases hx with hx | hx
      · exact parent _ hStart x hx
      · apply parent _ hEnd; rwa [hstep]
    exact TorusLumps.contourMeanReadsTwoBlocks_holds ℓ.side n ℓ.baseDepth hfit.L_odd hn _ _ b b'
      (fineLevelField ℓ n W) (fineLevelField ℓ n W') y c.2 e₀ e₁ b₀ u₀ b₁ u₁
      (fun x i hx hx' => readAtLevel_congr hag x i (inside x hx) (inside _ hx'))
  · have all (x : TorusSite n) : x ∈ Z :=
      HullTrees.mem_box_iff.2 ((ClusterExpansionOfAStep.supDist_le_half_card _ _).trans (by omega))
    have : W = W' := funext fun x => funext fun i => hag (x, i) (all _) (all _)
    unfold contourMean
    rw [ContourMean.usedContours_congr (F := stepBlockFrame ℓ.side n) (i := c.2) (b' := b')
      (h' := fineHotLumps ℓ (fineLevelField ℓ n W')) e₀ e₁ b₀ b₁]
    simp only [ContourMean.contourPath_congr (F := stepBlockFrame ℓ.side n) (i := c.2) b₀ b₁, b₀, this]
end
-- Bases
theorem exists_uniformChoice (E : Type) [MeasurableSpace E] [Finite E] [MeasurableSingletonClass E]
    [Nonempty E] (A : Finset E) : ∃ g : I → E, Measurable g ∧ (A.Nonempty →
      (∀ z ∈ A, (volume : Measure I) {u | g u = z} = ENNReal.ofReal (1 / (A.card : ℝ))) ∧
      ∀ z, z ∉ A → (volume : Measure I) {u | g u = z} = 0) := by
  classical
  by_cases hA : A.Nonempty
  · have : IsProbabilityMeasure (Measure.uniformOfFinset A) := ⟨by
      rw [Measure.uniformOfFinset_apply]; simp only [Set.mem_univ, Finset.filter_true]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr hA.card_pos.ne') (ENNReal.natCast_ne_top _)⟩
    obtain ⟨g, hg, he⟩ := Measure.exists_measurable_map_eq (Measure.uniformOfFinset A)
    have law (z : E) : (volume : Measure I) {u | g u = z} = Measure.uniformOfFinset A {z} := by
      change volume (g ⁻¹' {z}) = _; rw [← Measure.map_apply hg (measurableSet_singleton _), he]
    refine ⟨g, hg, fun _ => ⟨fun z hz => ?_, fun z hz => (law z).trans
      (Measure.uniformOfFinset_apply_singleton_of_notMem hz)⟩⟩
    have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    rw [law, Measure.uniformOfFinset_apply_singleton_of_mem hz, one_div,
      ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast]
  · exact ⟨fun _ => Classical.arbitrary E, measurable_const, fun h => absurd h hA⟩
noncomputable abbrev uniformChoice (E : Type) [MeasurableSpace E] [Finite E] [MeasurableSingletonClass E]
    [Nonempty E] (A : Finset E) : I → E := (exists_uniformChoice E A).choose
-- Bonds
attribute [local instance] quaternionBorel quaternionBorelSpace
/-- Rotation invariance normalizes the kernel for every quaternion, including zero. -/
theorem exists_link_sampler (s : ℝ) : ∃ f : ℍ[ℝ] → I → UnitQuaternion, Measurable (Function.uncurry f) ∧
    ∀ p, volume.map (f p) = haarUnit.withDensity (fun g => ENNReal.ofReal (meanKernel s p g)) := by
  let dens : ℍ[ℝ] → UnitQuaternion → ENNReal := fun p g => ENNReal.ofReal (meanKernel s p g)
  have hd : Measurable (Function.uncurry dens) :=
    ENNReal.measurable_ofReal.comp (ClusterExpansionOfAStep.continuous_meanKernel s).measurable
  let κ : Kernel ℍ[ℝ] UnitQuaternion := Kernel.withDensity (Kernel.const _ haarUnit) dens
  have hκ (p) : κ p = haarUnit.withDensity (dens p) := by
    simp only [κ, Kernel.withDensity_apply _ hd, Kernel.const_apply]
  haveI : IsMarkovKernel κ := ⟨fun p => ⟨by
    have hcont := ClusterExpansionOfAStep.continuous_meanKernel_right s p
    have hpos (g) : 0 ≤ meanKernel s p g := (div_pos (Real.exp_pos _) (KernelMass.zero_lt_partitionFn _)).le
    rw [hκ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; unfold dens
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous_unitQuaternion hcont)
      (Filter.Eventually.of_forall hpos)]
    unfold meanKernel
    rw [integral_div, integral_exp_re_mul_inv, div_self (KernelMass.zero_lt_partitionFn _).ne', ENNReal.ofReal_one]⟩⟩
  obtain ⟨f, hf, hmap⟩ := Kernel.exists_measurable_map_eq_unitInterval κ
  exact ⟨f, hf, fun p => (hmap p).trans (hκ p)⟩
-- Sampler
end YangMills.Construction.CellWindows
