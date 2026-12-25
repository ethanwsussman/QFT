import Solution.Polymers.Contours.TheFlowIsTheLawOfTheChain  import Solution.Polymers.Contours.AMoveReadAtZero  import Solution.Lattice.Coordinates.SchemesOfTheOneStepToolbox  import Solution.Lattice.Coordinates.WilsonGibbsMeasure  import Solution.Polymers.Contours.ImageStateKeepsTranslationsProof  set_option autoImplicit false
open scoped Classical  noncomputable section  open MeasureTheory  namespace YangMills.Construction  open TorusFields TorusLumps  open LumpContours hiding plaquetteEnergy  open BlockAverages hiding unitStep wilsonAction  namespace WilsonExpansion
def pointLabelSpace : LabelSpace := @LabelSpace.mk Unit inferInstance inferInstance (Measure.dirac ()) inferInstance (fun _ _ ω => ω) (fun _ => measurable_snd) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => MeasurePreserving.id _) (fun _ _ _ _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _) (fun _ _ _ _ _ => rfl)
variable (ℓ : StepParameters) (β : ℝ)  variable {ℓ β}  section
theorem weight_pos (ℓ : StepParameters) (m : ℕ) : 0 < ℓ.weight m := by unfold StepParameters.weight; generalize (16000 : ℕ) = n; exact mul_pos (lt_max_of_lt_left one_pos) (Real.exp_pos _)
end
theorem clusterRange_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : clusterRange x ≤ clusterRange y := Nat.ceil_mono (Real.rpow_le_rpow hx hxy (by norm_num))
instance isProbabilityMeasure_pointLabelSpace : IsProbabilityMeasure pointLabelSpace.μ := by show IsProbabilityMeasure (Measure.dirac ()); infer_instance
