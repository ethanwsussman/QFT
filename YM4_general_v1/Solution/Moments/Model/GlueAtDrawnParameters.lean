import Solution.Polymers.Bounds.ReferenceAtParameters  import Solution.Polymers.Contours.TheFlowIsTheLawOfTheChain  set_option autoImplicit false
section  open Filter Set  namespace YangMills.Construction.TotalDensities
structure AssignmentConstraints where
  property : ColdStepAtMirrorFrames.StepParameters → Prop
  sideFloor : ℝ → ℕ
  derivBoundFloor : ℝ → ℝ
  rateCeiling : RenormalizationStepParameters.ChainParameters → ℝ
  thresholdCeiling : RenormalizationStepParameters.ChainParameters → ℝ → ℝ
  n₀Floor : RenormalizationStepParameters.ChainParameters → ℝ → ℝ → ℕ
  CsFloor : RenormalizationStepParameters.ChainParameters → ℝ → ℝ → ℝ
  NFloor : ℕ → ℝ
structure AssignmentConstraints.Satisfiable (D : AssignmentConstraints) : Prop where
  property_eventually : ColdStepAtMirrorFrames.EventuallyInParameters D.property
  rateCeiling_pos : ∀ c, 0 < D.rateCeiling c
  thresholdCeiling_pos : ∀ c r, 0 < D.thresholdCeiling c r
structure AssignmentConstraints.IsMetBy (D : AssignmentConstraints) (T : RenormalizationStepParameters.ParameterAssignment) : Prop where
  side_ge : D.sideFloor T.coupling ≤ T.side
  derivBound_ge : D.derivBoundFloor T.coupling ≤ T.derivBound
  rt_le : T.rt ≤ D.rateCeiling T.toChainParameters
  threshold_le : T.threshold ≤ D.thresholdCeiling T.toChainParameters T.rt
  n₀_ge : D.n₀Floor T.toChainParameters T.rt T.threshold ≤ T.n₀
  Cs_ge : D.CsFloor T.toChainParameters T.rt T.threshold ≤ T.Cs
  N_ge : ∀ k, D.NFloor k ≤ T.N k
  holds : T.HoldsFrom D.property
def HoldsAtAdmissibleParameters (C : RenormalizationStepParameters.ParameterAssignment → ℝ → Prop) : Prop := ∃ D : AssignmentConstraints, D.Satisfiable ∧ ∀ T : RenormalizationStepParameters.ParameterAssignment, T.Admissible → D.IsMetBy T → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → C T y
end YangMills.Construction.TotalDensities  end  namespace YangMills.Construction.TotalDensities  open RenormalizationStepParameters
noncomputable def AssignmentConstraints.combine (A B : AssignmentConstraints) : AssignmentConstraints where
  property S := A.property S ∧ B.property S
  sideFloor a := max (A.sideFloor a) (B.sideFloor a)
  derivBoundFloor a := max (A.derivBoundFloor a) (B.derivBoundFloor a)
  rateCeiling D := min (A.rateCeiling D) (B.rateCeiling D)
  thresholdCeiling D r := min (A.thresholdCeiling D r) (B.thresholdCeiling D r)
  n₀Floor D r s := max (A.n₀Floor D r s) (B.n₀Floor D r s)
  CsFloor D r s := max (A.CsFloor D r s) (B.CsFloor D r s)
  NFloor k := max (A.NFloor k) (B.NFloor k)
theorem HoldsAtAdmissibleParameters.and {P₁ P₂ : ParameterAssignment → ℝ → Prop} (h₁ : HoldsAtAdmissibleParameters P₁) (h₂ : HoldsAtAdmissibleParameters P₂) : HoldsAtAdmissibleParameters fun T y => P₁ T y ∧ P₂ T y := by obtain ⟨⟨A, hA, g₁⟩, ⟨B, hB, g₂⟩⟩ := h₁, h₂; refine ⟨A.combine B, ⟨ColdStepAtMirrorFrames.EventuallyInParameters.and hA.property_eventually hB.property_eventually, fun D => lt_min (hA.rateCeiling_pos D) (hB.rateCeiling_pos D), fun D r => lt_min (hA.thresholdCeiling_pos D r) (hB.thresholdCeiling_pos D r)⟩, fun T hT hM => ?_⟩; obtain ⟨c, nss, hc, hS⟩ := hM.holds; have m₂ : B.IsMetBy T := ⟨le_trans (le_max_right _ _) hM.side_ge, le_trans (le_max_right _ _) hM.derivBound_ge, le_trans hM.rt_le (min_le_right _ _), le_trans hM.threshold_le (min_le_right _ _), le_trans (le_max_right _ _) hM.n₀_ge, le_trans (le_max_right _ _) hM.Cs_ge, fun k => le_trans (le_max_right _ _) (hM.N_ge k), ⟨c, nss, hc, fun y hy => (hS y hy).2⟩⟩; obtain ⟨y₁, f₁⟩ := g₁ T hT (show A.IsMetBy T from ⟨le_trans (le_max_left _ _) hM.side_ge, le_trans (le_max_left _ _) hM.derivBound_ge, le_trans hM.rt_le (min_le_left _ _), le_trans hM.threshold_le (min_le_left _ _), le_trans (le_max_left _ _) hM.n₀_ge, le_trans (le_max_left _ _) hM.Cs_ge, fun k => le_trans (le_max_left _ _) (hM.N_ge k), ⟨c, nss, hc, fun y hy => (hS y hy).1⟩⟩); obtain ⟨y₂, f₂⟩ := g₂ T hT m₂; exact ⟨max y₁ y₂, fun y hy => ⟨f₁ y (le_trans (le_max_left _ _) hy), f₂ y (le_trans (le_max_right _ _) hy)⟩⟩
theorem HoldsAtAdmissibleParameters.mono {P₁ P₂ : ParameterAssignment → ℝ → Prop} (h : HoldsAtAdmissibleParameters P₁) (himp : ∀ T y, T.Admissible → P₁ T y → P₂ T y) : HoldsAtAdmissibleParameters P₂ := by obtain ⟨A, hA, g⟩ := h; exact ⟨A, hA, fun T hT hM => Exists.elim (g T hT hM) fun y₀ f => ⟨y₀, fun y hy => himp T y hT (f y hy)⟩⟩
