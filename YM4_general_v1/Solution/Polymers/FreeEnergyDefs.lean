import Solution.Polymers.Bounds.ReferenceAtParameters  import Solution.Polymers.Contours.TheFlowIsTheLawOfTheChain  set_option autoImplicit false
noncomputable section  namespace YangMills.Construction.FreeEnergies
structure IsFlowStep (T : RenormalizationStepParameters.ParameterAssignment) (y β : ℝ) (s : ℕ) (R : StepSettings.StepSetup) : Prop where
  onFamily : R.OnParameters T y
  depth_eq : R.depth = s
  coupling_eq : R.coupling = ClusterExpansionOfAStep.flowCoupling (T.stepParameters y) β s
  nextCoupling_eq : R.nextCoupling = ClusterExpansionOfAStep.flowCoupling (T.stepParameters y) β (s + 1)
  functional_eq : R.functional = ClusterExpansionOfAStep.flowFunctional (T.stepParameters y) β s
