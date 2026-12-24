import YangMills.Polymers.Bounds.ExpansionOfAMeanInTheTop
import YangMills.Minimizers.Chains.CriticalChainsOfTurnedTops
noncomputable section
namespace YangMills.Construction.Estimates
open BlockAverages ColdStepAtMirrorFrames Interpolation
variable {F : BlockFrame}
namespace DisplacementCoordinates
open BlockAverages.CriticalChainFirstOrder (imaginaryUnitI norm_imaginaryUnitI)
def normalize (X : imaginaryQuaternions) : imaginaryQuaternions := UnitSphereBounds.normalizeWith imaginaryUnitI X
theorem norm_normalize (X : imaginaryQuaternions) : ‖normalize X‖ = 1 := UnitSphereBounds.norm_normalizeWith _ norm_imaginaryUnitI X
def normScaling {k : ℕ} (X : Fin k → imaginaryQuaternions) : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun i => ‖X i‖ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i
theorem bondSpread_normScaling {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (τ : Fin k → ℝ) : ColdStepAtMirrorFrames.bondSpread c X τ =
      ColdStepAtMirrorFrames.bondSpread c (fun l => normalize (X l)) (normScaling X τ) := funext fun y => funext fun i => by
  refine Finset.sum_congr rfl fun l _ => ?_; split_ifs
  · rw [(show normScaling X τ l = ‖X l‖ * τ l by simp [normScaling]), mul_comm, mul_smul]
    exact congrArg (τ l • ·) (UnitSphereBounds.norm_smul_normalizeWith imaginaryUnitI (X l)).symm
  · rfl
end DisplacementCoordinates
open DisplacementCoordinates in
/-- A sufficiently long list of unit rotations tests joint smoothness. Pad the given
list with zero directions, then restrict the extra coordinates to zero. -/
theorem joint_contDiffAt_of_long_rotations {order : ℕ}
    {G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ} {V : F.GaugeField F.top}
    {η : StepVariable (finiteCells F)}
    (hsm : ∀ (j : ℕ) (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions), order ≤ j →
      AreUnitVectors X → ContDiffAt ℝ (order : ℕ) (IteratedDerivative.rotatedEval G V c X) (η, 0))
    {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) :
    ContDiffAt ℝ (order : ℕ) (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
      G q.2 (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X q.1) V)) (0, η) := by
  let c' := Fin.addCases (motive := fun _ => F.Site F.top × Fin 4) c fun _ : Fin order => (0, 0)
  let X' := Fin.addCases (motive := fun _ => imaginaryQuaternions) X fun _ : Fin order => 0
  let pad : (Fin k → ℝ) →L[ℝ] (Fin (k + order) → ℝ) := ContinuousLinearMap.pi fun i =>
    Fin.addCases (motive := fun _ => (Fin k → ℝ) →L[ℝ] ℝ) (fun i => ContinuousLinearMap.proj i) (fun _ => 0) i
  have hpad (τ : Fin k → ℝ) : ColdStepAtMirrorFrames.bondSpread c' X' (pad τ) =
      ColdStepAtMirrorFrames.bondSpread c X τ := by
    funext y i; simp [ColdStepAtMirrorFrames.bondSpread, Fin.sum_univ_add, c', X', pad]
  -- The same linear map pads the parameters and rescales the unit directions.
  let L := (normScaling X').comp pad
  have hp : ContDiff ℝ (order : ℕ) (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) => (q.2, L q.1)) :=
    contDiff_snd.prodMk (L.contDiff.comp contDiff_fst)
  have hb : ContDiffAt ℝ (order : ℕ) (IteratedDerivative.rotatedEval G V c' (fun i => normalize (X' i))) (η, L 0) := by
    rw [map_zero]; exact hsm _ c' (fun i => normalize (X' i)) (by omega) (fun i => norm_normalize _)
  refine (ContDiffAt.comp (0, η) hb hp.contDiffAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  exact congrArg (fun Z => G q.2 (leftTranslate Z V)) ((hpad q.1).symm.trans (bondSpread_normScaling c' X' (pad q.1)))
theorem joint_contDiffAt_of_high_order_displacements {order : ℕ}
    {G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ} {V : F.GaugeField F.top}
    {η : StepVariable (finiteCells F)}
    (hsm : ∀ (l j : ℕ) (b : Fin l → (FrameChordBond F))
      (u : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions),
      order ≤ l + j → (∀ i, ‖u i‖ = 1) → AreUnitVectors X → ContDiffAt ℝ (order : ℕ) (jointDisplacement G η V b u c X) 0)
    {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) :
    ContDiffAt ℝ (order : ℕ) (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
      G q.2 (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X q.1) V)) (0, η) :=
  by
    classical
    refine joint_contDiffAt_of_long_rotations (order := order) (G := G) (V := V) (η := η) ?_ c X
    intro j c' X' hj hX; let e := Fintype.equivFin (IteratedDerivative.MixedDerivAlong.CoordSlot F 0)
    exact IteratedDerivative.MixedDerivAlong.contDiffAt_rotatedEval_of_coordinateTest 0 V G η c' X' e
      (hsm _ j _ _ c' X' (by omega) (fun i => by simp) hX)
theorem jointlyContDiffOnBallsOfDisplacements_holds : JointlyContDiffOnBallsOfDisplacements := by
  intro F ρ V G hG k c X η hη
  exact joint_contDiffAt_of_high_order_displacements (order := 3) (G := G) (V := V) (η := η)
    (fun l j b u c X _ => hG η hη l j b u c X) c X
end YangMills.Construction.Estimates
end
