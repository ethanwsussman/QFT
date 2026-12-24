import YangMills.Moments.Correlations.GaussianChainOfTheLaw
import YangMills.Response.Frames.FlatResponsesAreScalarProof
import YangMills.Response.Frames.GaugeOfTheLeastChartProof
import YangMills.Expansion.Observables.FieldsOfOneColour
noncomputable section
set_option linter.unusedSectionVars false
open scoped Quaternion Topology
namespace YangMills.Construction
open BlockAverages LumpContours ColdStepAtMirrorFrames TorusFields TorusLumps StepCosts TopLevelSites LevelAction
  RenormalizationStepParameters FrameTransfer SecondOrder WeightedResponses ResponseInTheExpansion.SingleColourFields
namespace ResponseInTheExpansion
namespace MaxwellStepProof
open TorusContours (contourIndex contourWord)
section Pair
variable {L n : ℕ} [NeZero L] [NeZero n]
abbrev AnglePair (L n : ℕ) : Type := (TorusBond (n * L) → ℝ) × (TorusBond n → ℝ)
def pairFit (L : ℕ) (p : AnglePair L n) (c : TorusBond n) : ℝ :=
  Real.sqrt (trigMean L Real.cos p.1 c ^ 2 + trigMean L Real.sin p.1 c ^ 2) -
    (trigMean L Real.cos p.1 c * Real.cos (p.2 c) + trigMean L Real.sin p.1 c * Real.sin (p.2 c))
theorem secondJet_pairFit (hL : Odd L) (W : TorusBond (n * L) → ℝ) (B : TorusBond n → ℝ) (c : TorusBond n) : SecondJet
    (fun τ : ℝ => pairFit L (τ • ((W, B) : AnglePair L n)) c) 0 0 ((MomentLaw.contourAverage L W c - B c) ^ 2) := by
  have h := SecondJet.rotationFit (contourIndex L) (fun _ => TorusContours.contourWeight L)
    (fun k => MomentLaw.sumAlongWord W (contourWord L c.1 c.2 k)) (B c) (sum_contourWeight hL)
  rw [MomentLaw.contourAverage, Finset.mul_sum]
  convert h using 1
  funext τ
  simp only [pairFit, trigMean, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, MomentLaw.sumAlongWord_smul]
private theorem trigMean_zero (hL : Odd L) (g : ℝ → ℝ) (c : TorusBond n) : trigMean L g 0 c = g 0 := by
  have hz (w : TorusPaths.BondWord (n * L)) : MomentLaw.sumAlongWord 0 w = 0 :=
    (MomentLaw.sumAlongWordLinear w).map_zero
  simp only [trigMean, hz, ← Finset.sum_mul, sum_contourWeight hL, one_mul]
theorem contDiffAt_pairFit (hL : Odd L) (c : TorusBond n) :
    ContDiffAt ℝ 2 (fun p : AnglePair L n => pairFit L p c) 0 := by
  unfold pairFit
  have trig {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) : ContDiff ℝ 2 (fun p : AnglePair L n => trigMean L g p.1 c) :=
    ContDiff.sum fun k _ => contDiff_const.mul (hg.comp
      ((MomentLaw.sumAlongWordLinear (contourWord L c.1 c.2 k)).toContinuousLinearMap.contDiff.comp contDiff_fst))
  have hC := trig Real.contDiff_cos; have hS := trig Real.contDiff_sin
  have h2 : ContDiff ℝ 2 (fun p : AnglePair L n => p.2 c) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusBond n => ℝ) c).contDiff.comp contDiff_snd
  refine ContDiffAt.sub (ContDiffAt.sqrt (((hC.pow 2).add (hS.pow 2)).contDiffAt) ?_) ?_
  · simp [trigMean_zero hL]
  · exact ((hC.mul (Real.contDiff_cos.comp h2)).add (hS.mul (Real.contDiff_sin.comp h2))).contDiffAt
theorem pairFit_zero (hL : Odd L) (c : TorusBond n) : pairFit L (0 : AnglePair L n) c = 0 := by
  simp [pairFit, trigMean_zero hL]
private abbrev colourAction (a : ℝ) (L t : ℕ) {m : ℕ} [NeZero m] (θ : TorusBond m → ℝ) : ℝ :=
  actionAtLevel a L t Finset.univ (singleColourField θ)
private def pairEnergy (a : ℝ) (L u : ℕ) [NeZero L] (p : AnglePair L n) : ℝ :=
  colourAction a L u p.1 + a * ∑ c : TorusBond n, pairFit L p c
variable {a : ℝ} {t : ℕ}
private theorem contDiffAt_pairEnergy (hL : Odd L) {u : ℕ} (hA : ContDiffAt ℝ 2 (colourAction a L u (m := n * L)) 0) :
    ContDiffAt ℝ 2 (pairEnergy (n := n) a L u) 0 := by
  unfold pairEnergy
  have h1 : ContDiffAt ℝ 2 (fun p : AnglePair L n => colourAction a L u p.1) 0 :=
    ContDiffAt.comp (0 : AnglePair L n) (g := colourAction a L u (m := n * L)) (f := Prod.fst) hA contDiffAt_fst
  exact h1.add (contDiffAt_const.mul (ContDiffAt.sum fun c _ => contDiffAt_pairFit hL c))
private theorem contDiffAt_colourAction {m : ℕ} [NeZero m] (h : ContDiffThreeAt
    (actionAtLevel a L t Finset.univ) (trivialField m)) : ContDiffAt ℝ 2 (colourAction a L t (m := m)) 0 := by
  exact contDiffAt_singleColourField (actionAtLevel a L t Finset.univ) (fun k c X => (h k c X).of_le (by norm_num))
end Pair
section Frame
variable {L n u : ℕ} [NeZero L] [NeZero n]
private theorem extent_pos (L u n : ℕ) [NeZero n] (i : Fin 4) : 0 < (torusFrame L u n).extent i :=
  Nat.pos_of_ne_zero (NeZero.ne n)
private theorem minimalAction_readAtLevel {a : ℝ} (h2 : ActionAtLevelIsCutAction)
    (ha : 0 ≤ a) (hL : Odd L) (W : TorusField (n * L)) : minimalAction a (finiteCells (torusFrame L u n)) u
    (readAtLevel (torusFrame L u n) u W) = actionAtLevel a L u Finset.univ W := by
  obtain ⟨c1, c2, -⟩ := WholeCellCost.wholeCellCost_eq_minimalAction (torusFrame L u n) a (finiteCells (torusFrame L u n)) hL ha
  have e1 : cutEffectiveAction a u (sitesOfTorus (torusFrame L u n) u Finset.univ)
      (readAtLevel (torusFrame L u n) u W) = actionAtLevel a L u Finset.univ W :=
    (h2 a ha L hL n (torusFrame L u n) rfl (fun _ => rfl)).2 Finset.univ W
  have c3 := c2 u (Nat.le_succ u) (readAtLevel (torusFrame L u n) u W); rw [c1 u (Nat.le_succ u)] at c3
  rw [← c3]
  suffices e2 : sitesOfTorus (torusFrame L u n) u (Finset.univ : Finset (TorusSite (n * L))) =
      sitesOfCells (finiteCells (torusFrame L u n)) u by simpa only [e2] using e1
  exact Finset.ext fun x => iff_of_true (Finset.mem_image.2 ⟨toTorusSite (n * L) x, Finset.mem_univ _,
      torusSiteInFrame_toTorusSite (CongruentAdmission.torusFrame_period_depth L u n) x⟩)
    (mem_sitesOfCells_finiteCells (F := torusFrame L u n) hL (extent_pos L u n) (Nat.le_succ u) x)
private theorem sum_innerBonds_top (hL : Odd L) (f : (torusFrame L u n).Site (u + 1) × Fin 4 → ℝ) :
    ∑ c ∈ innerBonds (finiteCells (torusFrame L u n)) (u + 1), f c =
      ∑ c : TorusBond n, f (torusSiteInFrame (torusFrame L u n) (u + 1) c.1, c.2) := by
  have htop : sitesOfCells (finiteCells (torusFrame L u n)) (u + 1) = finiteCells (torusFrame L u n) :=
    Finset.ext fun _ => BlockAverages.mem_sitesOfCells_top
  erw [sum_innerBonds_finiteCells (F := torusFrame L u n) hL (extent_pos L u n) le_rfl f,
      htop, TorusChain.sum_finiteCells_eq_sum_sites, Fintype.sum_prod_type]
  rfl
private theorem blockEnergy_readAtLevel {a : ℝ} (h2 : ActionAtLevelIsCutAction)
    (ha : 0 ≤ a) (hL : Odd L) (p : AnglePair L n) :
    blockEnergy a (finiteCells (torusFrame L u n)) u (readAtLevel (torusFrame L u n) u (singleColourField p.1))
      (readAtLevel (torusFrame L u n) (u + 1) (singleColourField p.2)) = pairEnergy a L u p := by
  unfold blockEnergy pairEnergy colourAction
  rw [minimalAction_readAtLevel h2 ha hL, sum_innerBonds_top hL]; congr 2
  refine Finset.sum_congr rfl fun c _ => ?_
  exact (ClusterExpansionOfAStep.LevelShare.blockFit_readAtLevel (t := u)
    (singleColourField p.1) (singleColourField p.2) c).trans (blockFitAt_singleColourField p.1 p.2 c)
private theorem colourAction_eq_iInf {a : ℝ} (B : TorusBond n → ℝ) : colourAction a L (u + 1) B =
      ⨅ W : (torusFrame L u n).GaugeField u, blockEnergy a (finiteCells (torusFrame L u n)) u W
        (readAtLevel (torusFrame L u n) (u + 1) (singleColourField B)) := by
  exact congrArg (fun S => minimalAction a S (u + 1) (readAtLevel (torusFrame L u n) (u + 1) (singleColourField B)))
    (cellsOfSites_univ (F := torusFrame L u n) (n := n) (fun _ => rfl))
end Frame
private def halfRotation : UnitQuaternion := colourRotation (Real.pi / 2)
private theorem halfRotation_conj (s : ℝ) : halfRotation * colourRotation s * halfRotation⁻¹ = colourRotation s := by
  rw [halfRotation, ← colourRotation_add, add_comm, colourRotation_add, mul_inv_cancel_right]
theorem eq_smul_unitGenerator_of_fixed (w : imaginaryQuaternions) (h : ColdStepAtMirrorFrames.adjointAction
    (colourRotation (Real.pi / 2)) w = w) : w = (w : ℍ[ℝ]).imI • unitGenerator := by
  have he : (halfRotation : ℍ[ℝ]) = (unitGenerator : ℍ[ℝ]) := by
    rw [halfRotation, coe_colourRotation]; simp [colourPlane]
  rw [← neg_re_mul_unitGenerator]
  refine FlatResponse.eq_smul_of_conj_fixed _ _ ?_ ?_ <;> rw [← he]
  · exact halfRotation.2
  · exact congrArg Subtype.val h
section Curve
variable {L n u : ℕ} [NeZero L] [NeZero n]
private abbrev topField (L u : ℕ) {n : ℕ} (B : TorusBond n → ℝ) : (torusFrame L u n).GaugeField (u + 1) :=
  readAtLevel (torusFrame L u n) (u + 1) (singleColourField B)
theorem gaugeTransform_halfRotation_topField (B : TorusBond n → ℝ) :
    BlockAverages.gaugeTransform (fun _ => halfRotation) (topField L u B) = topField L u B :=
  funext fun y => funext fun i => halfRotation_conj (B (toTorusSite n y, i))
theorem eventually_curvature_lt {σ : ℝ} (hσ : 0 < σ) : ∀ᶠ θ in 𝓝 (0 : TorusBond n → ℝ), ∀ q : TorusPlaquette n,
      curvature (singleColourField θ) q.1 q.2.1 q.2.2 < σ := by
  have hc : Continuous (singleColourField (n := n)) :=
    continuous_pi fun x => continuous_pi fun i =>
      TorusFields.continuous_expUnit.comp
        ((show Continuous (fun θ : TorusBond n → ℝ => θ (x, i)) from continuous_apply _).smul
          (continuous_const (y := unitGenerator)))
  refine Filter.eventually_all.2 fun q => ?_
  have h0 : curvature (singleColourField 0) q.1 q.2.1 q.2.2 < σ := by
    rw [singleColourField_zero]; simpa [curvature, holonomy, trivialField] using hσ
  exact (((continuous_curvature q.1 q.2.1 q.2.2).comp hc).tendsto 0).eventually (gt_mem_nhds h0)
private theorem eventually_isCold_topField {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ B in 𝓝 (0 : TorusBond n → ℝ), IsCold (finiteCells (torusFrame L u n)) (u + 1) σ (topField L u B) := by
  filter_upwards [eventually_curvature_lt hσ] with B hB
  rintro ⟨y, μ, ν⟩ _
  have h1 := plaquetteDefect_readAtLevel_eq (CongruentAdmission.torusFrame_period_succ L u n) (singleColourField B) y μ ν
  exact h1.symm ▸ (hB (toTorusSite n y, μ, ν) :)
structure StepHypotheses (a ρ δ σA N0 : ℝ) (Nn : ℕ → ℝ) (L u n : ℕ) [NeZero L] [NeZero n] : Prop where
  coupling_pos : 0 < a
  side_odd : Odd L
  two_le : 2 ≤ n
  radius_lt_pi : ρ < Real.pi
  threshold_pos : 0 < σA
  unique_minimizer : ∀ V : (torusFrame L u n).GaugeField (u + 1), IsCold (finiteCells (torusFrame L u n)) (u + 1) σA V →
    HasColdMinimizer a ρ N0 σA (finiteCells (torusFrame L u n)) V
  regular_coordinates : HasRegularCoordinates a δ ρ Nn (finiteCells (torusFrame L u n))
    (ColdStepAtMirrorFrames.uniformField (torusFrame L u n) (torusFrame L u n).top)
  cut_action : ActionAtLevelIsCutAction
  chart_equivariance : chartEquivarianceStatement
variable {a ρ δ σA N0 : ℝ} {Nn : ℕ → ℝ}
theorem StepHypotheses.extent_ge (P : StepHypotheses a ρ δ σA N0 Nn L u n) (i : Fin 4) :
    2 ≤ (torusFrame L u n).extent i := P.two_le
private theorem StepHypotheses.fixedCoordinates (P : StepHypotheses a ρ δ σA N0 Nn L u n)
    {V : (torusFrame L u n).GaugeField (u + 1)} (hc : IsCold (finiteCells (torusFrame L u n)) (u + 1) σA V) :
    IsMinimizingChart a (finiteCells (torusFrame L u n)) V ρ (minimizingCoordinates a (finiteCells (torusFrame L u n)) V ρ) ∧
    ∀ γ, BlockAverages.gaugeTransform γ V = V → ∀ x i,
      adjointMap (γ (enclosingCell x)) (minimizingCoordinates a (finiteCells (torusFrame L u n)) V ρ x i) =
        minimizingCoordinates a (finiteCells (torusFrame L u n)) V ρ x i := by
  obtain ⟨hw, hu⟩ := minimizingCoordinates_unique (F := torusFrame L u n) P.side_odd P.extent_ge
    P.radius_lt_pi (P.unique_minimizer V hc)
  refine ⟨hw, fun γ hg x i => ?_⟩
  have ht := (P.chart_equivariance _ a P.side_odd P.extent_ge).gauge_minimizer γ hw
  erw [hg] at ht; exact congrFun (congrFun (hu _ ht) x) i
private theorem minimizingCoordinates_topField_zero (P : StepHypotheses a ρ δ σA N0 Nn L u n) :
    minimizingCoordinates a (finiteCells (torusFrame L u n)) (topField L u (0 : TorusBond n → ℝ)) ρ = fun _ _ => 0 := by
  have hc : IsCold (finiteCells (torusFrame L u n)) (u + 1) σA (topField L u (0 : TorusBond n → ℝ)) :=
    (eventually_isCold_topField (L := L) (u := u) (n := n) P.threshold_pos).self_of_nhds
  funext x i
  obtain ⟨g, hg⟩ := FlatBondVariation.exists_conj_eq_neg
    (minimizingCoordinates a (finiteCells (torusFrame L u n)) (topField L u (0 : TorusBond n → ℝ)) ρ x i)
  have hv : BlockAverages.gaugeTransform (fun _ => g) (topField L u (0 : TorusBond n → ℝ)) =
      topField L u (0 : TorusBond n → ℝ) := by
    have h0 (y i) : topField L u (0 : TorusBond n → ℝ) y i = 1 := by
      change singleColourField (0 : TorusBond n → ℝ) (toTorusSite n y) i = 1
      rw [singleColourField_zero]; rfl
    funext y j; simp [BlockAverages.gaugeTransform, h0]
  have he := (P.fixedCoordinates hc).2 (fun _ => g) hv x i; apply Subtype.ext
  have hn := hg.symm.trans (congrArg (fun v : imaginaryQuaternions => (v : ℍ[ℝ])) he)
  have hz := neg_eq_iff_add_eq_zero.mp hn; rw [← two_smul ℝ] at hz
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
end Curve
section AngleMap
open MomentLaw.RecursionLemmas
open scoped Classical
variable (L u : ℕ) {n : ℕ} [NeZero L] [NeZero n] (W : ((torusFrame L u n).Site (torusFrame L u n).depth × Fin 4) →
    (torusFrame L u n).GaugeField (torusFrame L u n).top → imaginaryQuaternions)

private def crossing (b : TorusBond (n * L)) : (TorusBond n → ℝ) →L[ℝ] ℝ :=
  if IsCrossingBond (F := torusFrame L u n) (frameBond L u b)
  then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusBond n => ℝ) (parentBlock L b.1, b.2) else 0

/- The same chart on one-colour fields is used for the minimizing and the finite-radius coordinates. -/
def chartAngles (θ : TorusBond n → ℝ) (b : TorusBond (n * L)) : ℝ :=
  if b ∈ chartBonds L n then imIComponent (W (frameBond L u b) (topField L u θ)) + crossing L u b θ else 0

theorem readAtLevel_chartAngles (hL : Odd L) (hn : 2 ≤ n) (θ : TorusBond n → ℝ) (hone : ∀ b ∈ chartBonds L n,
    W (frameBond L u b) (topField L u θ) = imIComponent (W (frameBond L u b) (topField L u θ)) • unitGenerator) :
    readAtLevel (torusFrame L u n) u (singleColourField (chartAngles L u W θ)) =
    chartedField (fun y i => W (y, i) (topField L u θ)) (topField L u θ) := by
  have : NeZero (n * (torusFrame L u n).blockSide) := inferInstanceAs (NeZero (n * L))
  funext y i; let b : TorusBond (n * L) := (toTorusSite (n * L) y, i)
  have hy : torusSiteInFrame (torusFrame L u n) u b.1 = y := torusSiteInFrame_toTorusSite (CongruentAdmission.torusFrame_period_depth L u n) y
  have hx : frameBond L u b = (y, i) := Prod.ext hy rfl
  have hm : b ∈ chartBonds L n ↔ ¬ IsAxialTreeBond (F := torusFrame L u n) (y, i) := by
    rw [mem_chartBonds_iff (u := u) hL hn, hx]; rfl
  have hl : readAtLevel (torusFrame L u n) u (singleColourField (chartAngles L u W θ)) y i =
      colourRotation (chartAngles L u W θ b) := rfl
  rw [hl]; unfold chartedField chartAngles
  by_cases ht : IsAxialTreeBond (F := torusFrame L u n) (y, i)
  · rw [if_neg (fun h => hm.mp h ht), if_neg ht.1, if_pos ht, colourRotation_zero]
  have h := hx ▸ hone b (hm.mpr ht)
  have hexp : colourRotation (imIComponent (W (y, i) (topField L u θ))) =
      expUnit (W (y, i) (topField L u θ)) := congrArg expUnit h.symm
  erw [if_pos (hm.mpr ht), hx, colourRotation_add, hexp]; unfold crossing; rw [hx]
  by_cases hc : IsCrossingBond (F := torusFrame L u n) (y, i)
  · simp only [if_pos hc]
    have hcell : enclosingCell y = torusSiteInFrame (torusFrame L u n) (u + 1) (parentBlock L b.1) :=
      hy ▸ enclosingCell_torusSiteInFrame (F := torusFrame L u n) (n := n) (fun _ => rfl) b.1
    erw [if_pos hc, hcell]
    exact congrArg (expUnit (W (y, i) (topField L u θ)) * ·)
      (readAtLevel_torusSiteInFrame (CongruentAdmission.torusFrame_period_succ L u n) (singleColourField θ) (parentBlock L b.1) b.2).symm
  · simp only [if_neg hc, if_neg ht]; erw [if_neg hc, _root_.zero_apply, colourRotation_zero, mul_one]

theorem chartAngles_zero (h : ∀ b ∈ chartBonds L n,
    W (frameBond L u b) (topField L u (0 : TorusBond n → ℝ)) = 0) : chartAngles L u W 0 = 0 := funext fun b => by
  simp only [chartAngles, Pi.zero_apply, map_zero, add_zero]; split_ifs with hb
  · rw [h b hb, map_zero]
  · rfl

abbrev chartDerivative (b : TorusBond (n * L)) (c : TorusBond n) : imaginaryQuaternions :=
  bondDeriv (W (frameBond L u b)) (ColdStepAtMirrorFrames.uniformField (torusFrame L u n) (torusFrame L u n).top)
    ![(torusSiteInFrame (torusFrame L u n) (torusFrame L u n).top c.1, c.2)] ![unitGenerator]


theorem chartAngles_differential (han : ∀ b ∈ chartBonds L n, IsBondAnalyticAt (W (frameBond L u b))
    (ColdStepAtMirrorFrames.uniformField (torusFrame L u n) (torusFrame L u n).top)) :
    ContDiffAt ℝ 2 (chartAngles L u W) 0 ∧ ∀ b c, fderiv ℝ (chartAngles L u W) 0 (Pi.single c 1) b =
      if b ∈ chartBonds L n then imIComponent (chartDerivative L u W b c) +
        (if IsCrossingBond (F := torusFrame L u n) (frameBond L u b) ∧ (parentBlock L b.1, b.2) = c then 1 else 0)
      else 0 := by
  let G (b : TorusBond (n * L)) (V : TorusField n) :=
    W (frameBond L u b) (readAtLevel (torusFrame L u n) (torusFrame L u n).top V)
  have hc (b) (hb : b ∈ chartBonds L n) : ContDiffAt ℝ 2 (alongAngles (G b)) 0 := by
    exact contDiffAt_read_singleColourField (F := torusFrame L u n) (CongruentAdmission.torusFrame_period_succ L u n) _ (han b hb)
  have e (b) (hb : b ∈ chartBonds L n) : (fun θ => chartAngles L u W θ b) =
      fun θ => imIComponent (alongAngles (G b) θ) + crossing L u b θ :=
    funext fun θ => if_pos hb
  have hz (b) (hb : b ∉ chartBonds L n) : (fun θ => chartAngles L u W θ b) = fun _ => 0 :=
    funext fun θ => if_neg hb
  have hψ : ContDiffAt ℝ 2 (chartAngles L u W) 0 := contDiffAt_pi.mpr fun b => by
    by_cases hb : b ∈ chartBonds L n
    · rw [e b hb]
      exact (imIComponent.contDiff.contDiffAt.comp 0 (hc b hb)).add (crossing L u b).contDiff.contDiffAt
    · rw [hz b hb]; exact contDiffAt_const
  refine ⟨hψ, fun b c => ?_⟩
  have hcomp := (hasFDerivAt_pi'.1 ((hψ.differentiableAt (by norm_num)).hasFDerivAt :)) b
  refine (congrArg (fun D : (TorusBond n → ℝ) →L[ℝ] ℝ => D (Pi.single c 1)) hcomp.fderiv.symm).trans ?_
  by_cases hb : b ∈ chartBonds L n
  · have hd := (hc b hb).differentiableAt (by norm_num)
    have h := (imIComponent.hasFDerivAt (x := alongAngles (G b) 0)).comp 0 hd.hasFDerivAt
    have hd' : HasFDerivAt (fun θ => imIComponent (alongAngles (G b) θ))
        (imIComponent.comp (fderiv ℝ (alongAngles (G b)) 0)) 0 := h
    have hm := TorusChain.mixedDeriv_readAtLevel (F := torusFrame L u n) (CongruentAdmission.torusFrame_period_succ L u n)
      (W (frameBond L u b)) (trivialField n) ![c] ![unitGenerator]
    have ec : (fun l : Fin 1 => (torusSiteInFrame (torusFrame L u n) (torusFrame L u n).top (![c] l).1, (![c] l).2)) =
        ![(torusSiteInFrame (torusFrame L u n) (torusFrame L u n).top c.1, c.2)] := funext fun l => by
      fin_cases l
      rfl
    rw [ec] at hm
    have he : fderiv ℝ (alongAngles (G b)) 0 (Pi.single c 1) = chartDerivative L u W b c :=
      (mixedDeriv_single_eq_fderiv hd c).symm.trans hm
    rw [e b hb, if_pos hb, fderiv_fun_add hd'.differentiableAt (crossing L u b).differentiableAt,
      hd'.fderiv, (crossing L u b).fderiv, _root_.add_apply, ContinuousLinearMap.comp_apply, he]
    by_cases hcr : IsCrossingBond (F := torusFrame L u n) (frameBond L u b) <;> simp [crossing, hcr, Pi.single_apply]
  · rw [if_neg hb, hz b hb]; simp
end AngleMap
-- Final
variable {L n u : ℕ} [NeZero L] [NeZero n] {a ρ δ σA N0 : ℝ} {Nn : ℕ → ℝ}
private theorem eventually_minimizingCoordinates (P : StepHypotheses a ρ δ σA N0 Nn L u n) (B : TorusBond n → ℝ) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), IsMinimizingChart a (finiteCells (torusFrame L u n)) (topField L u (τ • B)) ρ
        (minimizingCoordinates a (finiteCells (torusFrame L u n)) (topField L u (τ • B)) ρ) ∧
      ∀ x i, minimizingCoordinates a (finiteCells (torusFrame L u n)) (topField L u (τ • B)) ρ x i =
        ((minimizingCoordinates a (finiteCells (torusFrame L u n)) (topField L u (τ • B)) ρ x i : imaginaryQuaternions) :
          ℍ[ℝ]).imI • unitGenerator :=
  ((Calculus.tendsto_smul_line_zero B).eventually (eventually_isCold_topField (L := L) (u := u) P.threshold_pos)).mono
    fun τ hτ => by
      obtain ⟨hw, he⟩ := P.fixedCoordinates hτ
      have hfixed := he (fun _ => halfRotation) (gaugeTransform_halfRotation_topField (τ • B))
      exact ⟨hw, fun x i => eq_smul_unitGenerator_of_fixed _ (hfixed x i)⟩
theorem StepHypotheses.exists_minimizer_curve (P : StepHypotheses a ρ δ σA N0 Nn L u n) (B : TorusBond n → ℝ) :
    ∃ γ : ℝ → TorusBond (n * L) → ℝ, ContDiffAt ℝ 2 γ 0 ∧ γ 0 = 0 ∧ deriv γ 0 = responseMap a ρ L u B ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ), readAtLevel (torusFrame L u n) u (singleColourField (γ τ)) =
        chartedField (minimizingCoordinates a (finiteCells (torusFrame L u n)) (topField L u (τ • B)) ρ) (topField L u (τ • B)) := by
  classical
  let W := torusCoordinate (F := torusFrame L u n) a ρ; let ψ := chartAngles L u W
  obtain ⟨hψ, hd⟩ := chartAngles_differential L u W fun b hb =>
    (P.regular_coordinates _ ((SharedEstimates.mem_chartBonds_iff P.side_odd P.two_le u b).mp hb)).1
  have hψ' : ContDiffAt ℝ 2 ψ ((0 : ℝ) • B) := by rw [zero_smul]; exact hψ
  have hs : ContDiffAt ℝ 2 (fun τ : ℝ => τ • B) 0 := contDiffAt_id.smul contDiffAt_const
  refine ⟨fun τ => ψ (τ • B), ContDiffAt.comp (f := fun τ : ℝ => τ • B) (g := ψ) 0 hψ' hs, ?_, ?_, ?_⟩
  · simp only [zero_smul]; refine chartAngles_zero L u W fun b _ => ?_
    change minimizingCoordinates a _ _ ρ _ _ = 0; rw [minimizingCoordinates_topField_zero P]
  · have hB : HasDerivAt (fun τ : ℝ => τ • B) B 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const B
    refine ((hψ'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hB).deriv.trans ?_
    rw [zero_smul]; funext b
    have eB : B = ∑ c, B c • (Pi.single c 1 : TorusBond n → ℝ) := funext fun c => by
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [eB]
    rw [map_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; refine congrArg (· * B c) ((hd b c).trans ?_)
    by_cases hb : b ∈ chartBonds L n
    · rw [if_pos hb]; exact (responseKernel_eq a ρ u b c).symm
    · rw [if_neg hb, responseKernel_eq_zero_of_tree P.side_odd P.two_le a ρ u c hb]
  · filter_upwards [eventually_minimizingCoordinates P B] with τ hτ
    exact readAtLevel_chartAngles L u W P.side_odd P.two_le (τ • B) fun b _ => hτ.2 _ _
/-- The energy gap is nonnegative and vanishes on the minimizing curve.
Its Hessian therefore has the response as a null direction. -/
private theorem response_minimum (P : StepHypotheses a ρ δ σA N0 Nn L u n)
    (hJ : ContDiffAt ℝ 2 (pairEnergy (n := n) a L u) 0) (hA : ContDiffAt ℝ 2 (colourAction a L (u + 1) (m := n)) 0)
    (B : TorusBond n → ℝ) : (∀ W, maxwellForm a L (u + 1) B B ≤ hessianAtZero
    (pairEnergy (n := n) a L u) (W, B) (W, B)) ∧ hessianAtZero (pairEnergy (n := n) a L u)
    (responseMap a ρ L u B, B) (responseMap a ρ L u B, B) = maxwellForm a L (u + 1) B B := by
  let gap (p : AnglePair L n) := pairEnergy a L u p - colourAction a L (u + 1) p.2
  have hgap : ContDiffAt ℝ 2 gap 0 := hJ.sub
    (ContDiffAt.comp (f := Prod.snd) (g := colourAction a L (u + 1)) (0 : AnglePair L n) hA contDiffAt_snd)
  have hpos (p : AnglePair L n) : 0 ≤ gap p := by
    unfold gap
    rw [sub_nonneg, colourAction_eq_iInf, ← blockEnergy_readAtLevel P.cut_action P.coupling_pos.le P.side_odd]
    refine ciInf_le ⟨0, ?_⟩ _; rintro _ ⟨W, rfl⟩
    exact add_nonneg (BlockAverages.MinimalChain.minimalAction_nonneg a P.coupling_pos.le
      (finiteCells (torusFrame L u n)) u W)
      (mul_nonneg P.coupling_pos.le (Finset.sum_nonneg fun c _ => blockFit_nonneg _ _ _))
  obtain ⟨γ, hγ, hγ0, hγ', hfield⟩ := P.exists_minimizer_curve B
  let Γ (τ : ℝ) : AnglePair L n := (γ τ, τ • B)
  have hΓ : ContDiffAt ℝ 2 Γ 0 := hγ.prodMk (contDiffAt_id.smul contDiffAt_const)
  have hΓ0 : Γ 0 = 0 := Prod.ext hγ0 (zero_smul ℝ B)
  have hΓ' : deriv Γ 0 = (responseMap a ρ L u B, B) := by
    have hb : HasDerivAt (fun τ : ℝ => τ • B) B 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const B
    rw [← hγ']; exact (((hγ.differentiableAt (by norm_num)).hasDerivAt).prodMk hb).deriv
  have hzero : (fun τ => gap (Γ τ)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hfield, eventually_minimizingCoordinates P B] with τ hf hm
    refine le_antisymm ?_ (hpos _)
    change pairEnergy a L u (γ τ, τ • B) - colourAction a L (u + 1) (τ • B) ≤ 0
    rw [sub_nonpos, colourAction_eq_iInf, ← blockEnergy_readAtLevel P.cut_action P.coupling_pos.le P.side_odd]
    rw [hf]; exact le_ciInf hm.1.2.2
  have h0 : gap 0 = 0 := (congrArg gap hΓ0).symm.trans hzero.eq_of_nhds
  have hmin : IsLocalMin gap 0 := Filter.Eventually.of_forall fun p => h0.le.trans (hpos p)
  have hess (W : TorusBond (n * L) → ℝ) : hessianAtZero gap (W, B) (W, B) =
        hessianAtZero (pairEnergy (n := n) a L u) (W, B) (W, B) - maxwellForm a L (u + 1) B B := by
    have h := ((SecondJet.of_contDiffAt (contDiffAt_along_line hJ (W, B))).sub
      (SecondJet.of_contDiffAt (contDiffAt_along_line hA B))).secondDeriv
    rw [deriv_deriv_along_line hJ, deriv_deriv_along_line hA, ← maxwellForm_singleColour_hessian hA] at h
    rwa [← deriv_deriv_along_line hgap]
  refine ⟨fun W => ?_, ?_⟩
  · rw [← sub_nonneg, ← hess, ← deriv_deriv_along_line hgap]
    refine Calculus.second_deriv_nonneg_of_local_min (contDiffAt_along_line hgap (W, B)) ?_
    exact Filter.Eventually.of_forall fun t => by simp only [zero_smul, h0]; exact hpos _
  · rw [← sub_eq_zero, ← hess, ← hΓ', ← deriv_deriv_along_curve hgap hmin.fderiv_eq_zero hΓ hΓ0, hzero.deriv.deriv_eq]
    simp
private theorem hessian_response_orthogonal (hJ : ContDiffAt ℝ 2 (pairEnergy (n := n) a L u) 0) (B : TorusBond n → ℝ)
    (hmin : ∀ D, hessianAtZero (pairEnergy (n := n) a L u) (responseMap a ρ L u B, B) (responseMap a ρ L u B, B) ≤
    hessianAtZero (pairEnergy (n := n) a L u) (D, B) (D, B)) (E : TorusBond (n * L) → ℝ) :
    hessianAtZero (pairEnergy (n := n) a L u) (responseMap a ρ L u B, B) ((E, 0) : AnglePair L n) = 0 := by
  set p : AnglePair L n := (responseMap a ρ L u B, B) with hp
  set q : AnglePair L n := (E, 0) with hq
  refine Quadratic.linearCoeff_eq_zero (a := hessianAtZero (pairEnergy (n := n) a L u) q q) fun ε => ?_
  have h := hmin (responseMap a ρ L u B + ε • E)
  have e : ((responseMap a ρ L u B + ε • E, B) : AnglePair L n) = p + ε • q := by
    rw [hp, hq]; exact Prod.ext rfl (by simp)
  rw [e] at h; simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at h
  rw [hessianAtZero_comm hJ q p] at h; nlinarith
private theorem hessian_pairEnergy (hL : Odd L) (hA : ContDiffAt ℝ 2 (colourAction a L u (m := n * L)) 0)
    (hJ : ContDiffAt ℝ 2 (pairEnergy (n := n) a L u) 0) (W : TorusBond (n * L) → ℝ) (B : TorusBond n → ℝ) :
    hessianAtZero (pairEnergy (n := n) a L u) ((W, B) : AnglePair L n) (W, B) =
      maxwellForm a L u W W + a * ∑ c : TorusBond n, (MomentLaw.contourAverage L W c - B c) ^ 2 := by
  have G := SecondJet.of_contDiffAt (contDiffAt_along_line hA W)
  have S := SecondJet.sum (Finset.univ : Finset (TorusBond n)) fun c _ => secondJet_pairFit hL W B c
  have h := (G.add (S.const_mul a)).secondDeriv
  rw [deriv_deriv_along_line hA W, ← maxwellForm_singleColour_hessian hA] at h; rwa [← deriv_deriv_along_line hJ]
open scoped Classical
private def bondIndicator (L u n : ℕ) [NeZero L] [NeZero n] (b : ↥(chordBonds (finiteCells (torusFrame L u n)))) :
    TorusBond (n * L) → ℝ :=
  fun c => if frameBond L u c = b.1 then 1 else 0
private theorem trivialHessian_eq (P : StepHypotheses a ρ δ σA N0 Nn L u n)
    (hJ : ContDiffAt ℝ 2 (pairEnergy (n := n) a L u) 0) (b b' : ↥(chordBonds (finiteCells (torusFrame L u n)))) :
    trivialHessian a L u n b b' = hessianAtZero (pairEnergy (n := n) a L u)
    ((bondIndicator L u n b, 0) : AnglePair L n) ((bondIndicator L u n b', 0) : AnglePair L n) := by
  have e (s s' : ℝ) : chartedEnergy a (pairCoordinates L u n b b' s s')
    (ColdStepAtMirrorFrames.uniformField (torusFrame L u n) (torusFrame L u n).top) = pairEnergy a L u
    (s • ((bondIndicator L u n b, 0) : AnglePair L n) + s' • ((bondIndicator L u n b', 0) : AnglePair L n)) := by
    set p : AnglePair L n := s • ((bondIndicator L u n b, 0) : AnglePair L n) +
      s' • ((bondIndicator L u n b', 0) : AnglePair L n) with hp
    have hp2 : p.2 = 0 := by simp [hp]
    have e2 : ColdStepAtMirrorFrames.uniformField (torusFrame L u n) (torusFrame L u n).top =
        readAtLevel (torusFrame L u n) (u + 1) (singleColourField p.2) := by
      rw [hp2, singleColourField_zero]; rfl
    have e1 : chartedField (pairCoordinates L u n b b' s s')
        (ColdStepAtMirrorFrames.uniformField (torusFrame L u n) (torusFrame L u n).top) =
        readAtLevel (torusFrame L u n) u (singleColourField p.1) := funext fun y => funext fun i => by
      set c : TorusBond (n * L) := (toTorusSite (n * L) y, i) with hc
      have hr : readAtLevel (torusFrame L u n) u (singleColourField p.1) y i = colourRotation (p.1 c) := rfl
      have hpc : p.1 c = s * bondIndicator L u n b c + s' * bondIndicator L u n b' c := by simp [hp]
      have hd (b₁ : ↥(chordBonds (finiteCells (torusFrame L u n)))) :
          bondIndicator L u n b₁ c = if (y, i) = b₁.1 then 1 else 0 := by
        have h : frameBond L u c = (y, i) := frameBond_toTorus L u n (y, i); simp only [bondIndicator, h]
      have hw : pairCoordinates L u n b b' s s' y i = (p.1 c) • unitGenerator := by
        simp only [hpc, hd, pairCoordinates, mul_ite, mul_one, mul_zero, add_smul]
      have hexp : expUnit (pairCoordinates L u n b b' s s' y i) = colourRotation (p.1 c) := hw.symm ▸ (by rfl)
      rw [hr]; unfold chartedField
      by_cases hcr : IsCrossingBond (F := torusFrame L u n) (y, i)
      · rw [if_pos hcr]; exact (congrArg (· * (1 : UnitQuaternion)) hexp).trans (mul_one _)
      · rw [if_neg hcr]; by_cases ht : IsAxialTreeBond (F := torusFrame L u n) (y, i)
        · rw [if_pos ht]
          have hne (d : FrameChordBond (torusFrame L u n)) : (y, i) ≠ d.1 :=
            fun h => (Finset.mem_filter.mp d.2).2 (h ▸ ht)
          rw [hpc, hd, hd, if_neg (hne b), if_neg (hne b')]; simp [colourRotation_zero]
        · rwa [if_neg ht]
    exact (congrArg₂ (fun W V => blockEnergy a (finiteCells (torusFrame L u n)) u W V) e1 e2).trans
      (blockEnergy_readAtLevel (u := u) P.cut_action P.coupling_pos.le P.side_odd p)
  show deriv (fun s => deriv (fun s' => chartedEnergy a (pairCoordinates L u n b b' s s')
    (ColdStepAtMirrorFrames.uniformField (torusFrame L u n) (torusFrame L u n).top)) 0) 0 = _
  simp only [e]; exact mixed_deriv_eq_hessianAtZero hJ _ _
/-- Work directly in the chart, since the only perturbations needed for the
completed square are the chord variables of the fluctuation. -/
private theorem chartEnergy_eq (P : StepHypotheses a ρ δ σA N0 Nn L u n)
    (hJ : ContDiffAt ℝ 2 (pairEnergy (n := n) a L u) 0) (η : MomentLaw.ChartBondIndex L u n → ℝ) :
    η ⬝ᵥ ((trivialHessian a L u n).mulVec η) = hessianAtZero (pairEnergy (n := n) a L u)
    ((MomentLaw.extendChart η, 0) : AnglePair L n) (MomentLaw.extendChart η, 0) := by
  have e : ((MomentLaw.extendChart η, 0) : AnglePair L n) =
      ∑ b, η b • ((bondIndicator L u n b, 0) : AnglePair L n) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; funext c; change MomentLaw.extendChart η c = _
      rw [MomentLaw.extendChart, Finset.sum_apply]; refine Finset.sum_congr rfl fun b _ => ?_
      change (if frameBond L u c = b.1 then η b else 0) = η b * bondIndicator L u n b c
      simp only [bondIndicator, mul_ite, mul_one, mul_zero]
    · rw [Prod.snd_sum]; simp
  rw [e, map_sum (hessianAtZero (pairEnergy (n := n) a L u)), _root_.sum_apply]
  simp only [map_sum, map_smul, _root_.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, trivialHessian_eq P hJ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b' _ => by ring

theorem maxwellStep_identity (P : StepHypotheses a ρ δ σA N0 Nn L u n)
    (hA : ContDiffAt ℝ 2 (colourAction a L u (m := n * L)) 0)
    (hA' : ContDiffAt ℝ 2 (colourAction a L (u + 1) (m := n)) 0)
    (B : TorusBond n → ℝ) (η : MomentLaw.ChartBondIndex L u n → ℝ) :
    let W := responseMap a ρ L u B + MomentLaw.extendChart η
    maxwellForm a L u W W + a * ∑ c : TorusBond n, (MomentLaw.contourAverage L W c - B c) ^ 2 =
      maxwellForm a L (u + 1) B B + η ⬝ᵥ ((trivialHessian a L u n).mulVec η) := by
  dsimp only
  have hJ := contDiffAt_pairEnergy (n := n) P.side_odd hA; obtain ⟨hmin, heq⟩ := response_minimum P hJ hA' B
  rw [← hessian_pairEnergy P.side_odd hA hJ, ← heq, chartEnergy_eq P hJ]
  let E := MomentLaw.extendChart η
  have e : ((responseMap a ρ L u B + E, B) : AnglePair L n) =
      (responseMap a ρ L u B, B) + ((E, 0) : AnglePair L n) := Prod.ext rfl (by simp)
  rw [e]; simp only [map_add, _root_.add_apply]
  rw [hessianAtZero_comm hJ ((E, 0) : AnglePair L n) (responseMap a ρ L u B, B),
    hessian_response_orthogonal (ρ := ρ) hJ B (fun D => heq.le.trans (hmin D))]
  ring
/-- The Hessian of the minimizing energy is the unrestricted fine-field minimum. -/
theorem StepHypotheses.quadraticMinimum (P : StepHypotheses a ρ δ σA N0 Nn L u n)
    (hf : ContDiffAt ℝ 2 (fun W : TorusBond (n * L) → ℝ => actionAtLevel a L u Finset.univ (singleColourField W)) 0)
    (hc : ContDiffAt ℝ 2 (fun B : TorusBond n → ℝ => actionAtLevel a L (u + 1) Finset.univ (singleColourField B)) 0)
    (B : TorusBond n → ℝ) : (∀ W : TorusBond (n * L) → ℝ, maxwellForm a L (u + 1) B B ≤ maxwellForm a L u W W +
      a * ∑ c : TorusBond n, (MomentLaw.contourAverage L W c - B c) ^ 2) ∧
    maxwellForm a L (u + 1) B B = maxwellForm a L u (responseMap a ρ L u B) (responseMap a ρ L u B) +
        a * ∑ c : TorusBond n, (MomentLaw.contourAverage L (responseMap a ρ L u B) c - B c) ^ 2 := by
  have hj := contDiffAt_pairEnergy (u := u) P.side_odd hf
  obtain ⟨hmin, heq⟩ := response_minimum P hj hc B
  exact ⟨fun W => (hmin W).trans_eq (hessian_pairEnergy P.side_odd hf hj W B),
    heq.symm.trans (hessian_pairEnergy P.side_odd hf hj _ _)⟩
end MaxwellStepProof
open MaxwellStepProof
/-- The hypotheses and the two action derivatives shared by both Maxwell identities. -/
theorem maxwellStepData (h1 : ActionSmoothAlongMoves) (h2 : ActionAtLevelIsCutAction)
    (h5 : flatTopVanishingStatement) (h6 : chartEquivarianceStatement) (T : ParameterAssignment)
    (hD : T.Admissible) (u n : ℕ) [NeZero n] (hn : 64 ≤ n) : StepHypotheses T.coupling T.ρA T.δ₁ T.σA
    (T.N 0) T.N T.side u n ∧ ContDiffAt ℝ 2 (colourAction T.coupling T.side u (m := n * T.side)) 0 ∧
    ContDiffAt ℝ 2 (colourAction T.coupling T.side (u + 1) (m := n)) 0 := by
  have hL : Odd T.side := hD.L_odd
  have ha : 0 < T.coupling := lt_of_lt_of_le one_pos hD.a_ge
  obtain ⟨-, -, -, -, hρ1, hσ, -, -, hch⟩ := hD.chain
  have hamb : IsAdmissibleAmbient (torusFrame T.side u n) := Or.inr fun _ => hn
  have hreg' := isOrthantRegular_finiteCells (F := torusFrame T.side u n) (extent_pos T.side u n) 1024
  have hflat : IsCold (finiteCells (torusFrame T.side u n)) (torusFrame T.side u n).top T.σA
      (ColdStepAtMirrorFrames.uniformField (torusFrame T.side u n) (torusFrame T.side u n).top) :=
    (h5 (torusFrame T.side u n) T.coupling _ ha.le hL).1 _ _ hσ
  obtain ⟨C, -, hC⟩ := h1 T.coupling T.δ₁ T.side T.lam T.ρA T.σA T.cg T.N ha hL hD.chain
  have hreg : ∀ {m : ℕ} [NeZero m], IsRegularRegion (Finset.univ : Finset (TorusSite m)) 1024 := fun z =>
    ⟨fun _ => 1, fun _ => Or.inl rfl, fun _ _ _ _ _ _ => Finset.mem_univ _⟩
  have hcold : ∀ {m : ℕ} [NeZero m], IsColdOn T.σA (Finset.univ : Finset (TorusSite m)) (trivialField m) := by
    intro m _ p _
    have : curvature (trivialField m) p.1 p.2.1 p.2.2 = 0 := by simp [curvature, holonomy, trivialField]
    rwa [this]
  have hL64 : 64 ≤ n * T.side := by nlinarith [(Nat.pos_of_ne_zero (NeZero.ne T.side) : 1 ≤ T.side)]
  exact
    ⟨{ coupling_pos := ha
       side_odd := hL
       two_le := by omega
       radius_lt_pi := lt_of_le_of_lt hρ1 (by linarith [Real.pi_gt_three])
       threshold_pos := hσ
       unique_minimizer := fun V hV => (hch (torusFrame T.side u n) 1024 _ rfl hamb le_rfl hreg' T.σA V hσ le_rfl hV).1
       regular_coordinates := (hch (torusFrame T.side u n) 1024 _ rfl hamb le_rfl hreg' T.σA _ hσ le_rfl hflat).2.2.2.1
       cut_action := h2
       chart_equivariance := h6 },
     contDiffAt_colourAction (hC u (n * T.side) hL64 _ _ hreg hcold).1,
     contDiffAt_colourAction (hC (u + 1) n hn _ _ hreg hcold).1⟩
end ResponseInTheExpansion
end YangMills.Construction
end
