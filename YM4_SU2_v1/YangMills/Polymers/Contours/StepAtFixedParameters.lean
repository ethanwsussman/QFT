import YangMills.Polymers.Contours.ParametersOfARenormalizationStep
import YangMills.Polymers.Contours.SettingsAndStates
namespace YangMills.Construction
open RenormalizationStepParameters
structure StepSettings.StepSetup.OnParameters (R : StepSettings.StepSetup) (T : ParameterAssignment) (y : ℝ) : Prop where
  params_eq : R.params = T.stepParameters y
  anchorRadius_eq : R.anchorRadius = T.ρA
  barrierFn_eq : R.barrierFn = T.cutoff
  le_coupling : y ≤ R.coupling
  isStep : R.IsStep
namespace StepSettings.StepSetup.OnParameters
variable {R : StepSettings.StepSetup} {T : ParameterAssignment} {y : ℝ}

theorem params_admissible (h : R.OnParameters T y) (hT : T.Admissible) (hy : T.floorMin ≤ y) :
    R.params.Admissible := h.params_eq.symm ▸ hT.fits y hy

theorem side_eq (h : R.OnParameters T y) : R.params.side = T.side := congrArg TorusLumps.StepParameters.side h.params_eq

theorem threshold_eq (h : R.OnParameters T y) : R.params.threshold = T.threshold :=
  congrArg TorusLumps.StepParameters.threshold h.params_eq

theorem coupling_nonneg (h : R.OnParameters T y) (hT : T.Admissible) : 0 ≤ R.params.coupling := by
  rw [h.params_eq]; exact zero_le_one.trans hT.a_ge

theorem n₀_ge (h : R.OnParameters T y) (hT : T.Admissible) : 4096 ≤ R.params.n₀ := by
  rw [h.params_eq]; exact hT.n₀_ge

theorem functional_trivial_pos (h : R.OnParameters T y) (hT : T.Admissible) {n : ℕ} [NeZero n]
    (hn : R.params.n₀ ≤ n) : 0 < R.functional n (TorusFields.trivialField n) :=
  h.isStep.1.1.positive n hn _ (TorusFields.isCold_trivialField_of_pos (h.threshold_eq.symm ▸ hT.σ_pos) n)


end StepSettings.StepSetup.OnParameters
theorem StepSettings.StepSetup.OnParameters.step_ballRadius_eq {R : StepSettings.StepSetup} {T : ParameterAssignment} {y : ℝ}
    (h : R.OnParameters T y) : R.ballRadius = T.ballRadius := by
  change R.params.threshold / 64 = _
  rw [h.params_eq] <;> rfl
theorem StepSettings.StepSetup.OnParameters.cutoff_at_ball {R : StepSettings.StepSetup} {T : ParameterAssignment} {y : ℝ}
    (h : R.OnParameters T y) (hT : T.Admissible) : ColdStepAtMirrorFrames.IsCutoff R.ballRadius R.barrierFn := by
  rw [h.step_ballRadius_eq, h.barrierFn_eq]; exact hT.cut
end YangMills.Construction
