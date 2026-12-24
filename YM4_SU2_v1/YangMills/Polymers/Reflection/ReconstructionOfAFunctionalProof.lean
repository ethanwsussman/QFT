import YangMills.Continuum.Spectrum.DampedMultipliers
import YangMills.Polymers.Fields.FivePointInequality
import YangMills.Gibbs.Reflection.ReconstructionOfAFunctional
import YangMills.Gibbs.Reflection.ReflectionFormsAndContraction
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix NNReal
namespace YangMills.Construction.ReflectionPositivity.Reconstruction
open YangMills.Construction.SeparatedTuples YangMills.Construction.ReflectionPositivity.TupleForm YangMills.Construction.HilbertSpaceBasics
open YangMills.Construction.InfiniteLattice (AmbientSpace)
open YangMills.Construction.ReflectionPositivity.FormProperties (shiftedSpan coe_shiftedSpan pushSpan_translate_mem)
theorem timeComponent_embedSpatial (a : Fin 3 → ℝ) : TimeAxis.timeComponent (embedSpatial a) = 0 := by
  simp [TimeAxis.timeComponent, TimeAxis.timeIdx, embedSpatial]
theorem embedSpatial_add (a b : Fin 3 → ℝ) :
    embedSpatial (a + b) = embedSpatial a + embedSpatial b := funext fun i => by
  fin_cases i <;> simp [embedSpatial]
theorem embedSpatial_zero : embedSpatial 0 = 0 := funext fun i => by
  fin_cases i <;> simp [embedSpatial]
theorem embedSpatial_smul (s : ℝ) (a : Fin 3 → ℝ) : embedSpatial (s • a) = s • embedSpatial a := funext fun i => by
  fin_cases i <;> simp [embedSpatial]
section Shifts
variable (hAct : SeparatedTuples.BasicFacts.PushSpanProperties)
include hAct
theorem shiftedSpan_zero (F : PositiveSpan) : shiftedSpan 0 F = F := by
  have hτ := isEuclidIsometry_translate 0; refine Subtype.ext ?_
  rw [coe_shiftedSpan hAct (by simp [TimeAxis.timeComponent])]; exact (hAct _ _ hτ hτ 0 0 F.1).2.2.1
theorem spanClass_pushSpan (σ : TupleFunctional) (h : IsPosSemidef (reflectionForm σ))
    {v : AmbientSpace} (hv : 0 ≤ TimeAxis.timeComponent v) (F : PositiveSpan) :
    spanClass σ h (pushSpan (translate v) F.1) = posClass σ h (shiftedSpan v F) := by
  rw [spanClass, dite_eq_left (pushSpan_translate_mem hAct hv F.2)]
  congr 1; exact Subtype.ext (coe_shiftedSpan hAct hv F).symm
end Shifts
structure ReconstructionInputs (σ : TupleFunctional) (D₀ : Set ℝ)
    (h : IsPosSemidef (reflectionForm σ)) : Prop where
  push : SeparatedTuples.BasicFacts.PushSpanProperties
  correlation_continuous : ∀ F : PositiveSpan, ContinuousOn (reflectedCorrelation σ F)
    {v | 0 ≤ TimeAxis.timeComponent v}
  hyp : ContractionHypotheses σ D₀
variable {σ : TupleFunctional} {D₀ : Set ℝ} {h : IsPosSemidef (reflectionForm σ)}
theorem inner_posClass (_S : ReconstructionInputs σ D₀ h) (F F' : PositiveSpan) :
    ⟪posClass σ h F, posClass σ h F'⟫_ℂ = reflectionForm σ F F' :=
  UniformSpace.Completion.inner_coe (E := FormSpace (reflectionForm σ) h) (𝕜 := ℂ) F F'
theorem dense_range_posClass (_S : ReconstructionInputs σ D₀ h) : Dense (Set.range (posClass σ h)) :=
  UniformSpace.Completion.denseRange_coe (α := FormSpace (reflectionForm σ) h)
theorem inner_ext_posClass (S : ReconstructionInputs σ D₀ h) (A B A' B' : PhysicalSpace σ h →L[ℂ] PhysicalSpace σ h)
    (e : ∀ F G, ⟪A (posClass σ h F), B (posClass σ h G)⟫_ℂ = ⟪A' (posClass σ h F), B' (posClass σ h G)⟫_ℂ)
    (x y : PhysicalSpace σ h) : ⟪A x, B y⟫_ℂ = ⟪A' x, B' y⟫_ℂ := by
  have hd : DenseRange (posClass σ h) := dense_range_posClass S
  refine hd.induction_on₂ (p := fun u v => ⟪A u, B v⟫_ℂ = ⟪A' u, B' v⟫_ℂ) ?_ e x y
  exact isClosed_eq (by fun_prop) (by fun_prop)
theorem clm_ext_posClass (S : ReconstructionInputs σ D₀ h) {A B : PhysicalSpace σ h →L[ℂ] PhysicalSpace σ h}
    (hAB : ∀ F, A (posClass σ h F) = B (posClass σ h F)) : A = B := by
  have hd : DenseRange (posClass σ h) := dense_range_posClass S
  exact DFunLike.coe_injective (hd.equalizer A.continuous B.continuous (funext hAB))
theorem reflectionForm_spatialShift (S : ReconstructionInputs σ D₀ h) (a : Fin 3 → ℝ) (F F' : PositiveSpan) :
    reflectionForm σ (shiftedSpan (embedSpatial a) F) (shiftedSpan (embedSpatial a) F') = reflectionForm σ F F' :=
  FormProperties.reflectionForm_shiftedSpan_spatial S.push S.hyp.translateInvariant (timeComponent_embedSpatial a) F F'
theorem closure_timeSet (S : ReconstructionInputs σ D₀ h) : closure D₀ = Ici 0 := by
  rw [← closure_Ioi]
  exact subset_antisymm (closure_mono S.hyp.subset_pos) (closure_minimal S.hyp.dense isClosed_closure)
theorem shiftOperator_spec (S : ReconstructionInputs σ D₀ h) {v : AmbientSpace} (hv : 0 ≤ TimeAxis.timeComponent v)
    (hb : ∀ F, (reflectionForm σ (shiftedSpan v F) (shiftedSpan v F)).re ≤ (reflectionForm σ F F).re) :
    (∀ F, shiftOperator σ h v (posClass σ h F) = posClass σ h (shiftedSpan v F)) ∧ ‖shiftOperator σ h v‖ ≤ 1 := by
  let T := (posClass σ h).comp (shiftLinearMap v)
  have ht (F : PositiveSpan) : T F = posClass σ h (shiftedSpan v F) := by
    simp only [T, LinearMap.comp_apply]
    rw [shiftLinearMap, dite_eq_left (fun _ hF => pushSpan_translate_mem S.push hv hF)]
    exact congrArg (posClass σ h) (Subtype.ext (coe_shiftedSpan S.push hv F).symm)
  have hn (F : PositiveSpan) : ‖posClass σ h F‖ = formSeminorm (reflectionForm σ) F :=
    UniformSpace.Completion.norm_coe (E := FormSpace (reflectionForm σ) h) F
  have bound (F : PositiveSpan) : ‖T F‖ ≤ ‖posClass σ h F‖ := by rw [ht, hn, hn]; exact Real.sqrt_le_sqrt (hb F)
  obtain ⟨he, hnorm⟩ := DenseLinearExtension.contraction (V := PositiveSpan) (E := PhysicalSpace σ h)
    (posClass σ h) T (show DenseRange (posClass σ h) from dense_range_posClass S) bound
  exact ⟨fun F => (he F).trans (ht F), hnorm⟩
theorem timeComponent_timeVec_nonneg (t : ℝ≥0) : 0 ≤ TimeAxis.timeComponent ((t : ℝ) • timeBasisVec) :=
  le_of_le_of_eq t.2 (FormProperties.timeComponent_smul_coordVec _).symm
theorem timeShift_spec (S : ReconstructionInputs σ D₀ h) (t : ℝ≥0) :
    (∀ F, timeShift σ h t (posClass σ h F) = posClass σ h (shiftedSpan ((t : ℝ) • timeBasisVec) F)) ∧
      ‖timeShift σ h t‖ ≤ 1 := shiftOperator_spec S (timeComponent_timeVec_nonneg t) fun F => by
  have he := FormProperties.reflectedCorrelation_two_mul S.push S.hyp.translateInvariant t.2 F
  exact (congrArg Complex.re he.symm).le.trans (Complex.le_def.mp (S.hyp.contraction F t t.2)).1
theorem timeShift_posClass (S : ReconstructionInputs σ D₀ h) (t : ℝ≥0) (F : PositiveSpan) : timeShift σ h t
    (posClass σ h F) = posClass σ h (shiftedSpan ((t : ℝ) • timeBasisVec) F) := (timeShift_spec S t).1 F
theorem isOpSemigroup_timeShift (S : ReconstructionInputs σ D₀ h) : IsOpSemigroup (timeShift σ h) := by
  refine ⟨clm_ext_posClass S fun F => ?_, fun t t' => clm_ext_posClass S fun F => ?_⟩
  · rw [timeShift_posClass S]; simp [shiftedSpan_zero S.push]
  · show timeShift σ h t (timeShift σ h t' (posClass σ h F)) = _
    rw [timeShift_posClass S, timeShift_posClass S, timeShift_posClass S,
      FormProperties.shiftedSpan_shiftedSpan S.push (timeComponent_timeVec_nonneg t)
        (timeComponent_timeVec_nonneg t'), NNReal.coe_add, add_smul]
theorem isSelfAdjoint_timeShift (S : ReconstructionInputs σ D₀ h) (t : ℝ≥0) : IsSelfAdjoint (timeShift σ h t) := by
  refine LinearMap.IsSymmetric.isSelfAdjoint fun x y =>
    (inner_ext_posClass S 1 (timeShift σ h t) (timeShift σ h t) 1 ?_ x y).symm
  intro F F'; simp only [_root_.one_apply_eq_self]
  rw [timeShift_posClass S, timeShift_posClass S, inner_posClass S, inner_posClass S]
  exact FormProperties.reflectionForm_shiftedSpan_right S.push S.hyp.translateInvariant t.2 F F'
theorem timeComponent_embedSpatial_nonneg (a : Fin 3 → ℝ) : 0 ≤ TimeAxis.timeComponent (embedSpatial a) :=
  (timeComponent_embedSpatial a).ge
theorem spaceShift_posClass (S : ReconstructionInputs σ D₀ h) (a : Fin 3 → ℝ) (F : PositiveSpan) :
    spaceShift σ h a (posClass σ h F) = posClass σ h (shiftedSpan (embedSpatial a) F) :=
  (shiftOperator_spec S (timeComponent_embedSpatial_nonneg a)
    (fun G => (congrArg Complex.re (reflectionForm_spatialShift S a G G)).le)).1 F
theorem inner_spaceShift (S : ReconstructionInputs σ D₀ h) (a : Fin 3 → ℝ)
    (φ ψ : PhysicalSpace σ h) : ⟪spaceShift σ h a φ, spaceShift σ h a ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  refine inner_ext_posClass S (spaceShift σ h a) (spaceShift σ h a) 1 1 (@fun F F' => ?_) φ ψ
  simp only [_root_.one_apply_eq_self, spaceShift_posClass S, inner_posClass S, reflectionForm_spatialShift S]
theorem spaceShift_zero (S : ReconstructionInputs σ D₀ h) : spaceShift σ h 0 = 1 := clm_ext_posClass S fun F => by
  rw [spaceShift_posClass S, embedSpatial_zero, shiftedSpan_zero S.push]; rfl
theorem spaceShift_mul (S : ReconstructionInputs σ D₀ h) (a a' : Fin 3 → ℝ) :
    spaceShift σ h a * spaceShift σ h a' = spaceShift σ h (a + a') := clm_ext_posClass S fun F => by
  show spaceShift σ h a (spaceShift σ h a' (posClass σ h F)) = _
  rw [spaceShift_posClass S, spaceShift_posClass S, spaceShift_posClass S,
    FormProperties.shiftedSpan_shiftedSpan S.push (timeComponent_embedSpatial_nonneg a)
      (timeComponent_embedSpatial_nonneg a'), embedSpatial_add]
theorem isUnitaryOp_spaceShift (S : ReconstructionInputs σ D₀ h) (a : Fin 3 → ℝ) : IsUnitaryOp (spaceShift σ h a) := by
  have hs : star (spaceShift σ h a) * spaceShift σ h a = 1 :=
    (spaceShift σ h a).inner_map_map_iff_adjoint_comp_self.mp (inner_spaceShift S a)
  have hinv : spaceShift σ h a * spaceShift σ h (-a) = 1 := by
    rw [spaceShift_mul S, add_neg_cancel, spaceShift_zero S]
  exact ⟨hs, by rw [left_inv_eq_right_inv hs hinv]; exact hinv⟩
theorem spaceShift_comm_timeShift (S : ReconstructionInputs σ D₀ h) (a : Fin 3 → ℝ) (t : ℝ≥0) :
    spaceShift σ h a * timeShift σ h t = timeShift σ h t * spaceShift σ h a := clm_ext_posClass S fun F => by
  show spaceShift σ h a (timeShift σ h t (posClass σ h F)) = timeShift σ h t (spaceShift σ h a (posClass σ h F))
  rw [timeShift_posClass S, spaceShift_posClass S, spaceShift_posClass S, timeShift_posClass S,
    FormProperties.shiftedSpan_shiftedSpan S.push (timeComponent_embedSpatial_nonneg a)
    (timeComponent_timeVec_nonneg t), FormProperties.shiftedSpan_shiftedSpan S.push
    (timeComponent_timeVec_nonneg t) (timeComponent_embedSpatial_nonneg a), add_comm]
theorem matrixElementFormula_holds (S : ReconstructionInputs σ D₀ h) : MatrixElementFormula σ h := fun F F' t a => by
  have hsum : 0 ≤ TimeAxis.timeComponent ((t : ℝ) • timeBasisVec + embedSpatial a) := by
    rw [FormProperties.timeComponent_add]
    exact add_nonneg (timeComponent_timeVec_nonneg t) (timeComponent_embedSpatial_nonneg a)
  rw [spaceShift_posClass S, timeShift_posClass S, FormProperties.shiftedSpan_shiftedSpan S.push
    (timeComponent_timeVec_nonneg t) (timeComponent_embedSpatial_nonneg a), inner_posClass S]
  unfold reflectionForm; rw [coe_shiftedSpan S.push hsum]
section Cone
variable (S : ReconstructionInputs σ D₀ h)
include S
theorem inner_fivePointOp_posClass (i : Fin 3) (F : PositiveSpan) (t' : ℝ≥0) : ⟪posClass σ h F, DirectSpectrum.five
    (timeShift σ h) (spaceShift σ h) t' i (posClass σ h F)⟫_ℂ = fivePointCombination σ F t' i := by
  have mm (s : ℝ≥0) (a : Fin 3 → ℝ) : ⟪posClass σ h F, timeShift σ h s (spaceShift σ h a (posClass σ h F))⟫_ℂ =
    reflectedCorrelation σ F ((s : ℝ) • timeBasisVec + embedSpatial a) := matrixElementFormula_holds S F F s a
  have m₂ (s : ℝ≥0) : ⟪posClass σ h F, timeShift σ h s (posClass σ h F)⟫_ℂ =
      reflectedCorrelation σ F ((s : ℝ) • timeBasisVec) := by
    have := mm s 0; rwa [spaceShift_zero S, embedSpatial_zero, add_zero] at this
  have m₁ : ⟪posClass σ h F, posClass σ h F⟫_ℂ = reflectedCorrelation σ F 0 := by
    simpa [(isOpSemigroup_timeShift S).1] using m₂ 0
  simp only [DirectSpectrum.five, add_apply, sub_apply, smul_apply,
    _root_.one_apply_eq_self, inner_add_right, inner_sub_right, inner_smul_right,
    mul_apply_eq_comp, m₁, m₂, mm, fivePointCombination, spatialBasisVec, embedSpatial_smul]
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, neg_smul, sub_eq_add_neg]

theorem five_operator (h5 : ∀ t ∈ D₀, ∀ i (F : PositiveSpan), 0 ≤ fivePointCombination σ F t i)
    (t : ℝ≥0) (i : Fin 3) : 0 ≤ DirectSpectrum.five (timeShift σ h) (spaceShift σ h) t i := by
  refine LatticeConventions.CoarseStepFivePoint.nonneg_on_classes (dense_range_posClass S) _ fun F => ?_
  rw [inner_fivePointOp_posClass S]
  have hc (v : ℝ → AmbientSpace) (hv : Continuous v)
      (ht : ∀ s : ℝ, 0 ≤ s → 0 ≤ v s 3) : ContinuousOn (fun s => reflectedCorrelation σ F (v s)) (closure D₀) := by
    rw [closure_timeSet S]; exact (S.correlation_continuous F).comp hv.continuousOn fun s hs => ht s hs
  have he : ContinuousOn (fun s => fivePointCombination σ F s i) (closure D₀) := by
    unfold fivePointCombination
    refine (((continuousOn_const.sub (continuousOn_const.mul ?_)).add ?_).add ?_).add ?_
    all_goals
      refine hc _ (by fun_prop) fun s hs => ?_
      simp [timeBasisVec, PeriodicLattice.coordVec, TimeAxis.timeIdx, embedSpatial, hs]
  exact le_on_closure (fun s hs => h5 s hs i F) continuousOn_const he (by rw [closure_timeSet S]; exact t.2)
end Cone
theorem reconstructionTheorem_proof (hMove : MovingTests.TranslatesTendsto)
    (hFacts : SeparatedTuples.BasicFacts.MainFacts) : ReconstructionTheorem := by
  intro σ D₀ hc hfive; have hp := FormProperties.isPosSemidef_reflectionForm σ hc.reflectionPositive
  have S : ReconstructionInputs σ D₀ hp := ⟨hFacts.2, fun F =>
    FormProperties.continuousOn_spanExtension_value hFacts.2 hFacts.1 hMove hc.continuous F.2 F.2, hc⟩
  obtain ⟨C,hCone,hr⟩ := DirectSpectrum.build (timeShift σ hp) (spaceShift σ hp)
    (isOpSemigroup_timeShift S).1 (isOpSemigroup_timeShift S).2
    (isSelfAdjoint_timeShift S) (fun t => (timeShift_spec S t).2) (spaceShift_zero S) (spaceShift_mul S)
    (fun v => Unitary.mem_iff.mpr (isUnitaryOp_spaceShift S v)) (spaceShift_comm_timeShift S) (five_operator S hfive)
  refine ⟨hp,C,hCone,fun v hv F => ?_⟩
  have e : v 3 • timeBasisVec + embedSpatial (DirectSpectrum.spatial v) = v := funext fun i => by
    fin_cases i <;> simp [timeBasisVec, PeriodicLattice.coordVec, TimeAxis.timeIdx,
      embedSpatial, DirectSpectrum.spatial]
  rw [hr v hv, _root_.mul_apply_eq_comp,spaceShift_posClass S,timeShift_posClass S,
      FormProperties.shiftedSpan_shiftedSpan S.push (timeComponent_timeVec_nonneg _)
        (timeComponent_embedSpatial_nonneg _),spanClass_pushSpan S.push σ hp hv]
  exact congrArg (posClass σ hp) (congrArg (fun w => shiftedSpan w F) e)
end YangMills.Construction.ReflectionPositivity.Reconstruction
