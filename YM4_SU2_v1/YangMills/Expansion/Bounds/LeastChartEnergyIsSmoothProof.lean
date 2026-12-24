import YangMills.Expansion.Coupling.TotalOfAStepReadsNoBoundProof
import YangMills.Expansion.Coupling.DensityOfTheStepIsAnalyticAtParametersProof
noncomputable section
namespace YangMills.Construction.ChartedEnergyRegularity
open Set Filter Topology MeasureTheory
open BlockAverages hiding bondSpread
open ColdStepAtMirrorFrames Interpolation ReferenceDensity
variable {F : BlockFrame} {V : F.GaugeField F.top}
def bondBall (F : BlockFrame) (ρ : ℝ) : Set (StepVariable (finiteCells F)) := {η | ∀ b, ‖η b‖ ≤ ρ}
def logContourAverage (a ρ : ℝ) (c₀ : F.Site F.top × Fin 4) : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ :=
  fun η V' => Real.log ‖_root_.YangMills.Construction.BlockAverages.contourAverage (fieldAboveFrame true a ρ 0 V' η) c₀‖
theorem logContourNorm_zero (a ρ : ℝ) (m : ℕ) (c₀ : F.Site F.top × Fin 4) :
    (logContourNorm 0 a ρ m c₀ : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ) =
      logContourAverage a ρ c₀ := funext fun η => funext fun V' => by
  simp only [logContourNorm, logContourAverage, interpolatedField, fieldAboveFrame, ContourKernels.SharedEstimates.interpolatedCoords_zero]
def chartedEnergyOf (a ρ : ℝ) : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ :=
  fun η V' => chartedEnergyAtMinimizer a ρ V' η
theorem interpolatedEnergy_zero (a ρ : ℝ) (m : ℕ) :
    (interpolatedEnergy 0 a ρ m : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ) = chartedEnergyOf a ρ := by
  funext η V'
  simp only [interpolatedEnergy, chartedEnergyOf, chartedEnergyAtMinimizer, ContourKernels.SharedEstimates.interpolatedCoords_zero]
theorem contDiffAt_chartedEnergy {a ρA κ κ₂ δ₂ x ρ : ℝ} {m : ℕ} {K : ℕ → ℝ} {D : ℕ → ℕ → ℝ}
    (hne : Nonempty (FrameChordBond F)) (hK : ∀ η ∈ bondBall F ρ, HasInterpolationKernels 0 a ρA κ κ₂ δ₂ x m K D V η)
    {η : StepVariable (finiteCells F)} (hη : η ∈ bondBall F ρ) :
    ContDiffAt ℝ (2 : ℕ) (chartedEnergyAtMinimizer a ρA V) η := by
  have h := IteratedDerivative.MixedDerivAlong.contDiffAt_rotatedEval 2 V (interpolatedEnergy 0 a ρA m) η
    Fin.elim0 Fin.elim0 hne (fun l b u hl hu =>
      ((hK η hη).energy l 0 b u Fin.elim0 Fin.elim0 hl hu (fun i => i.elim0)).1)
  rw [interpolatedEnergy_zero] at h
  let g := fun y : StepVariable (finiteCells F) => (y, (0 : Fin 0 → ℝ))
  simpa only [Function.comp_def, g, IteratedDerivative.rotatedEval, chartedEnergyOf,
    leftTranslate_bondSpread_at_zero] using h.comp η (f := g) (by unfold g; fun_prop)
theorem eventually_parameter_floors : EventuallyInParameters fun T => 64 ≤ T.n₀ ∧ 5 / 4 * T.σ ≤ T.chainParams.s₀ := by
  apply eventuallyInParameters_iff.mpr
  filter_upwards [stepParameters_eventually_kernel_bounds (fun _ _ c _ => 4 / 5 * c.s₀)] with T h
  obtain ⟨ho, _, _, hn, _, _, _, _, hw⟩ := h
  have hs : 0 < T.chainParams.s₀ := ho.chain_admissible.classical.1.2.2.1
  exact ⟨hn, by linarith only [hw (by positivity)]⟩
/-- A uniform width bound suffices on the entire closed chart. -/
theorem eventually_contour_floors : EventuallyInParameters fun T => (64 ≤ T.n₀ ∧ 5 / 4 * T.σ ≤ T.chainParams.s₀) ∧
      5 * (T.L : ℝ) * (|T.Ct| * T.σ + T.σ / 64) ≤ 1 / 2 := by
  apply eventuallyInParameters_iff.mpr
  filter_upwards [eventuallyInParameters_iff.mp eventually_parameter_floors,
    stepParameters_eventually_scaled_width (fun _ L _ Ct => 5 * (L : ℝ) * (|Ct| + 1 / 64))
      (by norm_num : (0 : ℝ) < 1 / 2)] with T h hw
  exact ⟨h, by linarith only [hw]⟩

theorem coordsAboveFrame_norm_le (T : StepParameters) (hσ : 0 < T.σ) {m : ℕ}
    (h : InterpolatedFrameSmall 0 T.a T.chainParams.ρA T.Ct T.σ m V)
    {η : StepVariable (finiteCells F)} (hη : η ∈ bondBall F T.ballRadius) (b : FrameChordBond F) :
    ‖coordsAboveFrame true T.a T.ρA 0 V η b.1.1 b.1.2‖ ≤ T.chainParams.ρA ∧
    ‖coordsAboveFrame true T.a T.ρA 0 V η b.1.1 b.1.2‖ ≤ |T.Ct| * T.σ + T.σ / 64 := by
  have hb := h.norm_add_le b.1 b.2
  have h0 : interpolatedFrame 0 T.a T.chainParams.ρA m b.1 V =
      ColdStepAtMirrorFrames.stepFrame true T.a T.ρA 0 b.1 V := by
    simp [interpolatedFrame, ColdStepAtMirrorFrames.stepFrame]; rfl
  rw [coordsAboveFrame, ExponentBoundSteps.stepCoordinates_of_chordBond η b, ← h0]
  have he := (ExponentBoundSteps.norm_toImaginary (η b)).trans_le (hη b)
  have hn' := (h.norm_le b.1 b.2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hσ.le)
  exact ⟨(norm_add_le _ _).trans ((add_le_add le_rfl he).trans hb), (norm_add_le _ _).trans (add_le_add hn' he)⟩

theorem half_le_contourAverage (hC : ChartedFieldContourBound) (T : StepParameters)
    (hT : T.IsOrdered) (hFL : F.blockSide = T.L) (hs : ∀ i, 2 ≤ F.extent i)
    (hw : 5 * (T.L : ℝ) * (|T.Ct| * T.σ + T.σ / 64) ≤ 1 / 2) {m : ℕ}
    (h : InterpolatedFrameSmall 0 T.a T.chainParams.ρA T.Ct T.σ m V)
    {η : StepVariable (finiteCells F)} (hη : η ∈ bondBall F T.ballRadius) (c : F.Site F.top × Fin 4) :
    1 / 2 ≤ ‖BlockAverages.contourAverage (fieldAboveFrame true T.a T.ρA 0 V η) c‖ :=
  ContourKernels.UniformDerivativeBounds.half_le_norm_contourAverage hC
    (hFL ▸ hT.odd_L) hs (coordsAboveFrame true T.a T.ρA 0 V η) V
    (ε := |T.Ct| * T.σ + T.σ / 64) (by positivity [hT.σ_pos]) (by rwa [hFL])
    (fun b hb => (coordsAboveFrame_norm_le T hT.σ_pos h hη ⟨b, hb⟩).2) c

theorem chartedEnergyAtMinimizerRegular_holds (hC : ChartedFieldContourBound) (hFB : interpolatedFramesStatement)
    (hKe : interpolationKernelBoundsStatement) : chartedEnergyAtMinimizerRegular := by
  obtain ⟨Cq, Cz, Cr, h1⟩ := hFB
  obtain ⟨Kf, D, -, -, h2⟩ := hKe
  have A := EventuallyInParameters.and (EventuallyInParameters.and h1 h2) eventually_contour_floors
  unfold chartedEnergyAtMinimizerRegular EventuallyOrdered; refine EventuallyInParameters.mono A ?_
  rintro T ⟨⟨hFB, hKe⟩, ⟨h64, hσs⟩, hw⟩ hT hn t F V hF hV
  classical
  have hσ : 0 < T.σ := hT.σ_pos; obtain ⟨hFL, hFt, n, hside, hnn⟩ := id hF
  have hsm := ((hFB t T.coupling le_rfl).one_torus F V 0 hF hV le_rfl zero_le_one).small
  have hs := F.extent_ge_of_constant hside (by omega : 2 ≤ n)
  have hne := ExponentBoundSteps.nonempty_chordBonds (F := F) blocksCoverLowerLevel (hFL ▸ hT.odd_L) hs
  have hc := hT.chain_admissible
  obtain ⟨⟨hρ0, hρ1, hs₀, hδ, -, -, hC1, -⟩, hcl⟩ := hc.classical
  have hL := hc.inequalities; have hs0 : 0 < 5 / 4 * T.σ := by positivity
  have hCT : IsBlockTorus T.L F := ⟨hFL, n, by omega, hside⟩
  have hleast := (hcl F (5 / 4 * T.σ) V hCT hs0 hσs hV).1
  have hKst (η : StepVariable (finiteCells F)) (hη : η ∈ bondBall F T.ballRadius) :=
    hKe T.coupling t F V 0 η le_rfl hF hV le_rfl zero_le_one hη
  have hclosed : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < T.ballRadius) → η ∈ bondBall F T.ballRadius :=
    fun η h b => (h b).le
  refine ⟨fun η hη => ?_, ?_, fun η hη c hc' => ?_, hc.positivity.2.2.1, fun η u hη => ?_⟩
  · have h2 := contDiffAt_chartedEnergy hne hKst (hclosed η hη)
    exact (by exact_mod_cast h2 : ContDiffAt ℝ 2 (chartedEnergyAtMinimizer T.a T.ρA V) η).contDiffWithinAt
  · have hmin : IsLocalMin (chartedEnergyAtMinimizer T.a T.ρA V) 0 := Eventually.of_forall fun η => by
      have e0 : chartedEnergyAtMinimizer T.a T.ρA V (0 : StepVariable (finiteCells F)) =
          blockEnergy T.a (finiteCells F) F.depth (torusMinimizingField T.a T.ρA V) V := by
        change _ = blockEnergy T.a (finiteCells F) F.depth
          (chartedField (minimizingCoordinates T.a (finiteCells F) V T.ρA) V) V
        rw [← SharedProofs.fieldAboveFrame_zero]; rfl
      rw [e0]; exact hleast.2.2 _
    exact hmin.fderiv_eq_zero
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (half_le_contourAverage hC T hT hFL hs hw hsm (hclosed η hη) c)
  · have hηS := hclosed η hη; have hS2 := contDiffAt_chartedEnergy hne hKst hηS
    have hfloor := (hc.estimates F (5 / 4 * T.σ) V hCT hs0 (by linarith) hV).hessian
    have hcold := hsm.small_curvature_nearby η hηS
    rw [show (0 : ℝ) = segmentEnd true from rfl, interpolatedField_segmentEnd] at hcold
    exact HessianConvexity.chartedEnergy_floor hfloor blocksCoverLowerLevel
      (hFL ▸ hT.odd_L) (fun i => Nat.zero_lt_two.trans_le (hs i))
      (frameCoordField true T.a T.ρA 0 V) η u (by exact_mod_cast hS2)
      (fun b hb => (coordsAboveFrame_norm_le T hT.σ_pos hsm hηS ⟨b, hb⟩).1)
      (fun p hp => (hcold p hp).trans_le (by nlinarith))
end YangMills.Construction.ChartedEnergyRegularity
end
