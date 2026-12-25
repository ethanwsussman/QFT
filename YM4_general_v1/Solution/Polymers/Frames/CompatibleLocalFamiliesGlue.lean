import Solution.Minimizers.Chains.BoundedDifferences  import Solution.Polymers.Bounds.ReferenceAtParameters  import Solution.Polymers.Frames.BlockEnergyOnTwoTori  set_option autoImplicit false
open scoped Classical  set_option linter.unusedSectionVars false  namespace YangMills.Construction.Estimates  open ColdStepAtMirrorFrames Filter Topology  end YangMills.Construction.Estimates  namespace YangMills.Construction.ColdStepAtMirrorFrames  open BlockAverages  variable {F : BlockFrame}  namespace HessianConvexity
noncomputable def toImaginaryCLM : BondVector →L[ℝ] imaginaryQuaternions := _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondImaginaryIsometry.toLinearIsometry.toContinuousLinearMap
theorem norm_toImaginaryCLM (v : BondVector) : ‖toImaginaryCLM v‖ = ‖v‖ := _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondImaginaryIsometry.norm_map v
noncomputable abbrev ChordBond (F : BlockFrame) : Type := (FrameChordBond F)
theorem stepCoordinates_chordBond (η : StepVariable (finiteCells F)) (b : ChordBond F) : stepCoordinates η b.1.1 b.1.2 = toImaginaryCLM (η b) := by rw [stepCoordinates, dif_pos b.2]; rfl
