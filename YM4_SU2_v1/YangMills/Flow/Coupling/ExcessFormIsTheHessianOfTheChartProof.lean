import YangMills.Flow.Coupling.LeastFieldAndBlockMap
open Filter
open scoped Topology Quaternion
noncomputable section
namespace YangMills.Construction.RunningCouplingSlope
namespace ExcessHessianChart
open BlockAverages ReferenceDensity
open ColdStepAtMirrorFrames hiding bondSpread
open TorusFields hiding unitStep
open scoped Classical
/-- The Hessian vanishes on tangents to a branch of local minima. -/
private theorem hessian_on_minimum_branch {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {E : A × B → ℝ} {s : B → A} {P : B →L[ℝ] A} (hE : ContDiffAt ℝ 2 E (0, 0))
    (hs0 : s 0 = 0) (hP : HasFDerivAt s P 0) (hmin : ∀ᶠ b in 𝓝 (0 : B), IsLocalMin E (s b, b)) (x : A) (y : B) :
    fderiv ℝ (fderiv ℝ E) (0, 0) (x, y) (x, y) = fderiv ℝ (fderiv ℝ E) (0, 0) (x - P y, 0) (x - P y, 0) := by
  set H := fderiv ℝ (fderiv ℝ E) (0, 0)
  have hD1 : ContDiffAt ℝ 1 (fderiv ℝ E) (0, 0) := hE.fderiv_right (m := 1) (by norm_num)
  have hDd : HasFDerivAt (fderiv ℝ E) H (0, 0) := (hD1.differentiableAt (by norm_num)).hasFDerivAt
  have hsym : IsSymmSndFDerivAt ℝ E (0, 0) := hE.isSymmSndFDerivAt (by simp)
  let γ : B → A × B := fun b => (s b, b)
  let Γ : B →L[ℝ] A × B := P.prod (ContinuousLinearMap.id ℝ B)
  have hγ0 : γ 0 = (0, 0) := by simp [γ, hs0]
  have hγ : HasFDerivAt γ Γ 0 := hP.prodMk (hasFDerivAt_id 0)
  have hg : HasFDerivAt (fun b => fderiv ℝ E (γ b)) (H.comp Γ) 0 :=
    (show HasFDerivAt (fderiv ℝ E) H (γ 0) by rw [hγ0]; exact hDd).comp 0 hγ
  have hz : H.comp Γ = 0 := by
    have he : (fun b => fderiv ℝ E (γ b)) =ᶠ[𝓝 0] fun _ => 0 := hmin.mono fun _ h => h.fderiv_eq_zero
    exact (hg.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const (0 : A × B →L[ℝ] ℝ) (0 : B))
  have hy : H (Γ y) = 0 := DFunLike.congr_fun hz y
  have he : ((x, y) : A × B) = (x - P y, 0) + Γ y := by simp [Γ]
  rw [he, map_add H, hy, add_zero, map_add, (hsym _ _ : H (x - P y, 0) (Γ y) = H (Γ y) (x - P y, 0)), hy]; simp
private theorem quatExp_neg_mul (q : ℍ[ℝ]) : NormedSpace.exp (-q) * NormedSpace.exp q = 1 := by
  letI : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
  rw [← NormedSpace.exp_add_of_commute (Commute.refl q).neg_left, neg_add_cancel, NormedSpace.exp_zero]
private theorem quatExp_contDiffAt (q : ℍ[ℝ]) : ContDiffAt ℝ 2 (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) q :=
  (NormedSpace.exp_analytic (𝕂 := ℝ) q).contDiffAt
private theorem hasDerivAt_expChord (w x : ℍ[ℝ]) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp (w + r • x)) (expLeftDeriv w x * NormedSpace.exp w) 0 := by
  rw [expLeftDeriv_apply, mul_assoc, quatExp_neg_mul, mul_one]
  exact LineCalculus.hasDerivAt_comp_add_smul_zero ((quatExp_contDiffAt w).differentiableAt (by norm_num))
private theorem hasDerivAt_quatExp_smul (q : ℍ[ℝ]) : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • q)) q 0 := by
  simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) q (0 : ℝ)
private theorem contDiffAt_quatExp_comp {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {y₀ : Y}
    {f : Y → ℍ[ℝ]} (h : ContDiffAt ℝ 2 f y₀) : ContDiffAt ℝ 2 (fun y => NormedSpace.exp (f y)) y₀ :=
  (quatExp_contDiffAt (f y₀)).comp y₀ h
private alias coe_expUnit := _root_.YangMills.Construction.GaugeFixing.coe_expUnit
private theorem re_eq_zero_of_unit_curve {Z : ℝ → UnitQuaternion} {q : ℍ[ℝ]}
    (h : HasDerivAt (fun r => (Z r : ℍ[ℝ])) (q * (Z 0 : ℍ[ℝ])) 0) : q.re = 0 := by
  have h2 := h.inner ℝ h
  have hc : (fun r => inner ℝ (Z r : ℍ[ℝ]) (Z r : ℍ[ℝ])) = fun _ => (1 : ℝ) := funext fun r => by
    rw [Quaternion.inner_def, Unitary.mul_star_self_of_mem (Z r).2]; simp
  rw [hc] at h2; have hd := h2.unique (hasDerivAt_const _ _)
  rw [real_inner_comm, Quaternion.inner_def, mul_assoc, Unitary.mul_star_self_of_mem (Z 0).2, mul_one] at hd
  linarith
private theorem quaternion_ext_of_components {p q : ℍ[ℝ]} (h0 : p.re = q.re)
    (h : ∀ α, imaginaryComponents p α = imaginaryComponents q α) : p = q := Quaternion.ext _ _ h0 (h 0) (h 1) (h 2)
variable {F : BlockFrame}
section
variable (γ : F.Site F.depth → imaginaryQuaternions) (w ξ : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (v : F.Site F.top → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
private def gaugePath (r : ℝ) : F.Site F.depth → UnitQuaternion := fun y => expUnit (r • (-γ y))
private def chartPath (r : ℝ) : F.GaugeField F.depth :=
  chartedField (fun y i => w y i + r • ξ y i) (rotatedField (r • v) V)
private def fieldPath (r : ℝ) : F.GaugeField F.depth :=
  BlockAverages.gaugeTransform (gaugePath γ r) (chartPath w ξ v V r)
private def chartLeftVelocity (y : F.Site F.depth) (i : Fin 4) : ℍ[ℝ] :=
  if IsCrossingBond (y, i) then
    expLeftDeriv (w y i) (ξ y i) + NormedSpace.exp (w y i : ℍ[ℝ]) * (v (enclosingCell y) i : ℍ[ℝ]) *
      NormedSpace.exp (-(w y i : ℍ[ℝ]))
  else if IsAxialTreeBond (y, i) then 0 else expLeftDeriv (w y i) (ξ y i)
private theorem rotatedField_zero :
    rotatedField (0 : F.Site F.top → Fin 4 → imaginaryQuaternions) V = V := funext fun y => funext fun i => by
  simp [rotatedField, _root_.YangMills.Construction.TorusFields.expUnit_zero]
private theorem chartPath_zero :
    chartPath w ξ v V 0 = chartedField w V := by simp [chartPath, zero_smul, rotatedField_zero]
private theorem fieldPath_zero : fieldPath γ w ξ v V 0 = chartedField w V := funext fun y => funext fun i => by
  simp [fieldPath, BlockAverages.gaugeTransform, gaugePath, chartPath_zero, zero_smul, _root_.YangMills.Construction.TorusFields.expUnit_zero]
private theorem hasDerivAt_chartPath (y : F.Site F.depth) (i : Fin 4) :
    HasDerivAt (fun r => ((chartPath w ξ v V r y i : UnitQuaternion) : ℍ[ℝ]))
      (chartLeftVelocity w ξ v y i * ((chartedField w V y i : UnitQuaternion) : ℍ[ℝ])) 0 := by
  by_cases hc : IsCrossingBond (y, i)
  · simp only [chartPath, chartedField, if_pos hc, rotatedField, Submonoid.coe_mul, coe_expUnit, Submodule.coe_add,
      Submodule.coe_smul, Pi.smul_apply]
    have h2 := (hasDerivAt_quatExp_smul (v (enclosingCell y) i : ℍ[ℝ])).mul_const
      ((V (enclosingCell y) i : UnitQuaternion) : ℍ[ℝ])
    refine ((hasDerivAt_expChord (w y i : ℍ[ℝ]) (ξ y i : ℍ[ℝ])).mul h2).congr_deriv ?_
    simp only [chartLeftVelocity, if_pos hc, zero_smul, add_zero, NormedSpace.exp_zero, one_mul]
    simp only [add_mul, mul_assoc]
    rw [← mul_assoc (NormedSpace.exp (-_)) (NormedSpace.exp _), quatExp_neg_mul, one_mul]
  · by_cases ht : IsAxialTreeBond (y, i)
    · simpa [chartPath, chartedField, chartLeftVelocity, hc, ht] using hasDerivAt_const (0 : ℝ) (1 : ℍ[ℝ])
    · simpa [chartPath, chartLeftVelocity, chartedField, hc, ht, coe_expUnit] using
        hasDerivAt_expChord (w y i : ℍ[ℝ]) (ξ y i : ℍ[ℝ])
private theorem coe_fieldPath (r : ℝ) (y : F.Site F.depth) (i : Fin 4) :
    ((fieldPath γ w ξ v V r y i : UnitQuaternion) : ℍ[ℝ]) =
      NormedSpace.exp (r • (-(γ y : ℍ[ℝ]))) * ((chartPath w ξ v V r y i : UnitQuaternion) : ℍ[ℝ]) *
        NormedSpace.exp (r • (γ (y + unitStep F.depth i) : ℍ[ℝ])) := by
  simp only [fieldPath, BlockAverages.gaugeTransform, gaugePath, LeastQuarticGauge.expUnit_inv, Submonoid.coe_mul, coe_expUnit]
  simp
private theorem hasDerivAt_fieldPath (y : F.Site F.depth) (i : Fin 4) :
    HasDerivAt (fun r => ((fieldPath γ w ξ v V r y i : UnitQuaternion) : ℍ[ℝ]))
      ((chartLeftVelocity w ξ v y i + covariantDifference (chartedField w V) γ (y, i)) *
        ((chartedField w V y i : UnitQuaternion) : ℍ[ℝ])) 0 := by
  simp only [coe_fieldPath]
  have h := ((hasDerivAt_quatExp_smul (-(γ y : ℍ[ℝ]))).mul (hasDerivAt_chartPath w ξ v V y i)).mul
    (hasDerivAt_quatExp_smul (γ (y + unitStep F.depth i) : ℍ[ℝ]))
  refine h.congr_deriv ?_
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, chartPath_zero, covariantDifference, Pi.mul_apply]
  rw [add_mul, sub_mul, mul_assoc _ _ ((chartedField w V y i : UnitQuaternion) : ℍ[ℝ]),
    GaugeFixing.coe_inv_mul_coe, mul_one]
  noncomm_ring
private theorem contDiffAt_quatExp_smul (q : ℍ[ℝ]) : ContDiffAt ℝ 2 (fun r : ℝ => NormedSpace.exp (r • q)) 0 :=
  contDiffAt_quatExp_comp (contDiffAt_id.smul contDiffAt_const)
private theorem contDiffAt_fieldPath (y : F.Site F.depth) (i : Fin 4) :
    ContDiffAt ℝ 2 (fun r => ((fieldPath γ w ξ v V r y i : UnitQuaternion) : ℍ[ℝ])) 0 := by
  simp only [coe_fieldPath]; refine ((contDiffAt_quatExp_smul _).mul ?_).mul (contDiffAt_quatExp_smul _)
  have hl : ContDiffAt ℝ 2 (fun r : ℝ => NormedSpace.exp ((w y i : ℍ[ℝ]) + r • (ξ y i : ℍ[ℝ]))) 0 :=
    contDiffAt_quatExp_comp (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  by_cases hc : IsCrossingBond (y, i)
  · simp only [chartPath, chartedField, if_pos hc, rotatedField, Submonoid.coe_mul, coe_expUnit, Submodule.coe_add,
      Submodule.coe_smul, Pi.smul_apply]
    exact hl.mul ((contDiffAt_quatExp_smul _).mul contDiffAt_const)
  · by_cases ht : IsAxialTreeBond (y, i)
    · simp only [chartPath, chartedField, if_neg hc, if_pos ht]; exact contDiffAt_const
    · simpa [chartPath, chartedField, hc, ht, coe_expUnit] using hl
end
private def toEuclid : imaginaryQuaternions →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  bondImaginaryIsometry.symm.toLinearIsometry.toContinuousLinearMap
private theorem toImaginary_toEuclid (u : imaginaryQuaternions) : toImaginary (toEuclid u) = u :=
  bondImaginaryIsometry.apply_symm_apply u
private alias toImaginary_add := _root_.YangMills.Construction.Interpolation.TopVariation.toImaginary_add
private alias toImaginary_smul := _root_.YangMills.Construction.Interpolation.TopVariation.toImaginary_smul
private theorem imaginaryComponents_add (p q : ℍ[ℝ]) (α : Fin 3) :
    imaginaryComponents (p + q) α = imaginaryComponents p α + imaginaryComponents q α := by
  fin_cases α <;> simp [imaginaryComponents]
private theorem imaginaryComponents_smul (c : ℝ) (p : ℍ[ℝ]) (α : Fin 3) :
    imaginaryComponents (c • p) α = c * imaginaryComponents p α := by
  fin_cases α <;> simp [imaginaryComponents]
private theorem stepCoordinates_zero : stepCoordinates (0 : StepVariable (finiteCells F)) = 0 :=
  funext fun x => funext fun i => (stepCoordinateMap (finiteCells F) x i).map_zero
private theorem stepCoordinates_smul (c : ℝ) (η : StepVariable (finiteCells F)) :
    stepCoordinates (c • η) = c • stepCoordinates η :=
  funext fun x => funext fun i => (stepCoordinateMap (finiteCells F) x i).map_smul c η
private abbrev topDimension (F : BlockFrame) : ℕ := Fintype.card (TopCoord F)
private def topCoordEquiv (F : BlockFrame) : TopCoord F ≃ Fin (topDimension F) := Fintype.equivFin _
private def topBond (F : BlockFrame) (l : Fin (topDimension F)) := ((topCoordEquiv F).symm l).1.1
private def topAxis (F : BlockFrame) (l : Fin (topDimension F)) := BondMoves.imaginaryBasis ((topCoordEquiv F).symm l).2
private def topRotation : (Fin (topDimension F) → ℝ) →L[ℝ]
    (F.Site F.top → Fin 4 → imaginaryQuaternions) :=
  ContinuousLinearMap.pi fun y => ContinuousLinearMap.pi fun i => FrameCurves.bondSpreadCLM (topBond F) (topAxis F) y i
private theorem topRotation_apply (σ : Fin (topDimension F) → ℝ) :
    topRotation σ = bondSpread (topBond F) (topAxis F) σ :=
  funext fun y => funext fun i => FrameCurves.bondSpreadCLM_apply (topBond F) (topAxis F) y i σ
private def rotationCoords (v : F.Site F.top → Fin 4 → imaginaryQuaternions) : Fin (topDimension F) → ℝ :=
  fun l => topCoords v ((topCoordEquiv F).symm l)
private theorem topRotation_rotationCoords (hTop : ∀ y i, (y, i) ∈ innerBonds (finiteCells F) F.top)
    (v : F.Site F.top → Fin 4 → imaginaryQuaternions) : topRotation (rotationCoords v) = v := funext fun y => funext fun i => by
  rw [topRotation_apply]
  refine Eq.trans ?_ (BondMoves.LocalReparametrization.sum_coordinatesForEquiv_smul
    (β := ↥(innerBonds (finiteCells F) F.top)) (topCoordEquiv F).symm (fun b => v b.1.1 b.1.2) ⟨(y, i), hTop y i⟩)
  exact Finset.sum_congr rfl fun _ _ => if_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩ rfl rfl
private def stepPointOf (x : ChartCoord F → ℝ) : StepVariable (finiteCells F) :=
  fun b => WithLp.toLp 2 fun c => x (b, c)
private theorem second_fderiv_eq_chartedHessian_form {a ρ : ℝ} {V : F.GaugeField F.top} {B : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B] {E : StepVariable (finiteCells F) × B → ℝ}
    (hE : ContDiffAt ℝ 2 E (0, 0)) (c : ℝ) (hEq : ∀ η, chartedEnergyAtMinimizer a ρ V η = E (η, 0) + c)
    (x : ChartCoord F → ℝ) : fderiv ℝ (fderiv ℝ E) (0, 0) (stepPointOf x, 0) (stepPointOf x, 0) =
    dotProduct x (Matrix.mulVec (chartedHessian a ρ V 0) x) := by
  set H := fderiv ℝ (fderiv ℝ E) (0, 0) with hH
  have hsec (u w : StepVariable (finiteCells F)) :
      secondDerivAlong (chartedEnergyAtMinimizer a ρ V) 0 u w = H (w, 0) (u, 0) := by
    let A := ContinuousLinearMap.inl ℝ (StepVariable (finiteCells F)) B
    let Ec := fun y => E y + c
    have hc : ContDiffAt ℝ 2 Ec (A 0) := by simpa [A, Ec] using hE.add (contDiffAt_const (c := c))
    have heq : chartedEnergyAtMinimizer a ρ V = Ec ∘ A := funext hEq
    rw [secondDerivAlong, heq, LineCalculus.second_fderiv_apply_const (hc.comp 0 A.contDiff.contDiffAt)]
    have hd : fderiv ℝ Ec = fderiv ℝ E := funext fun _ => fderiv_add_const c
    simpa [A, hH, hd] using LineCalculus.second_fderiv_comp_clm A hc w u
  have hS (i) (j) : chartedHessian a ρ V 0 i j = H (bondVariation j.1 (EuclideanSpace.single j.2 1), 0)
        (bondVariation i.1 (EuclideanSpace.single i.2 1), 0) := hsec _ _
  have hx : (stepPointOf x, (0 : B)) = ∑ i : ChartCoord F, x i •
    ((bondVariation i.1 (EuclideanSpace.single i.2 (1 : ℝ)) : StepVariable (finiteCells F)), (0 : B)) := by
    rw [eq_sum_bondBasisVector (stepPointOf x)]; ext1
    · simp [Prod.fst_sum, bondBasisVector, stepPointOf]
    · simp [Prod.snd_sum]
  rw [hx]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    dotProduct, Matrix.mulVec, hS, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
private abbrev minimizerChart (a ρ : ℝ) (V : F.GaugeField F.top) : F.Site F.depth → Fin 4 → imaginaryQuaternions :=
  coordsAboveFrame true a ρ 0 V 0
private def chartExcess (a ρ : ℝ) (V : F.GaugeField F.top)
    (p : StepVariable (finiteCells F) × (Fin (topDimension F) → ℝ)) : ℝ := excessEnergy a
    (chartedField (fun y i => minimizerChart a ρ V y i + stepCoordinates p.1 y i)
    (rotatedField (topRotation p.2) V)) (rotatedField (topRotation p.2) V)
private def minimizerBranch (a ρ : ℝ) (V : F.GaugeField F.top) (σ : Fin (topDimension F) → ℝ) :
    StepVariable (finiteCells F) := fun b => toEuclid (minimizingBondCoordinate a ρ
    (finiteCells F) b.1 (rotatedField (topRotation σ) V) - minimizerChart a ρ V b.1.1 b.1.2)
private theorem contDiffAt_chartExcess (a ρ : ℝ) (V : F.GaugeField F.top) (hC2 : SmoothExcessAt a ρ V) :
    ContDiffAt ℝ 2 (chartExcess a ρ V) (0, 0) := by
  let Y := StepVariable (finiteCells F) × (Fin (topDimension F) → ℝ)
  let U (p : Y) := rotatedField (topRotation p.2) V
  let w (p : Y) := fun y i => minimizerChart a ρ V y i + stepCoordinates p.1 y i
  have hU : IsAnalyticFieldFamily U (0, 0) := by
    intro x i; simp only [U, topRotation_apply]
    exact (isAnalyticFieldFamily_rotatedField (topBond F) (topAxis F) V x i).comp
        (f := Prod.snd) (x := ((0,0) : Y)) analyticAt_snd
  have hw : IsAnalyticFieldFamily (fun p => chartedField (w p) (U p)) (0, 0) := by
    refine analyticAt_chartedField_of_not_tree (w := w) (V := U) (fun x i _ => ?_) hU
    exact analyticAt_const.add (((imaginaryQuaternions.subtypeL.comp
      (stepCoordinateMap (finiteCells F) x i)).analyticAt 0).comp
        (f := Prod.fst) (x := ((0,0) : Y)) analyticAt_fst)
  refine hC2 Y (0, 0) (fun p => chartedField (w p) (U p)) U ?_ ?_
    (fun x i => (hw x i).contDiffAt) (fun x i => (hU x i).contDiffAt)
  · simp [w,U,rotatedField_zero,stepCoordinates_zero,stepMinimizer,fieldAboveFrame,minimizerChart]
  · simp [U,rotatedField_zero]
private theorem minimizerBranch_zero (a ρ : ℝ) (V : F.GaugeField F.top) : minimizerBranch a ρ V 0 = 0 := funext fun b => by
  simp [minimizerBranch, minimizerChart, SharedProofs.minimizerCoords_zero, minimizingBondCoordinate, rotatedField_zero]
private theorem analyticAt_minimizerBranch {a ρ : ℝ} {V : F.GaugeField F.top} (hana : ∀ b ∈ chordBonds (finiteCells F),
      IsBondAnalyticAt (minimizingBondCoordinate a ρ (finiteCells F) b) V) :
    AnalyticAt ℝ (minimizerBranch a ρ V) 0 := analyticAt_pi_iff.2 fun b => by
  have h := hana b.1 b.2 (topDimension F) (topBond F) (topAxis F)
  simp only [minimizerBranch, topRotation_apply]
  exact toEuclid.analyticAt _ |>.comp (h.sub analyticAt_const)
/-- Only chord values affect the field. The tree values of a minimizer
need not be recovered from the coordinate correction. -/
private theorem chartExcess_minimizerBranch {a ρ : ℝ} {V : F.GaugeField F.top} {σ : Fin (topDimension F) → ℝ}
    (hLow : ∀ y i, (y, i) ∈ innerBonds (finiteCells F) F.depth) (hσ : ∃ w, IsMinimizingChart a
    (finiteCells F) (rotatedField (topRotation σ) V) ρ w) : chartExcess a ρ V (minimizerBranch a ρ V σ, σ) = 0 := by
  refine Eq.trans ?_ (MinimizersFormOneGaugeOrbit.step_excess_zero hσ)
  rw [stepMinimizer, SharedProofs.fieldAboveFrame_zero]
  refine congrArg (fun W => excessEnergy a W (rotatedField (topRotation σ) V))
    (chartedField_eq_of_agree_off_tree _ (@fun y i h => ?_))
  have hb : (y, i) ∈ chordBonds (finiteCells F) := Finset.mem_filter.2 ⟨hLow y i,h⟩
  simp only [stepCoordinates, dif_pos hb, minimizerBranch, toImaginary_toEuclid]; exact add_sub_cancel _ _

private def topCoordsOf : (TopCoord F → ℝ) →ₗ[ℝ] (Fin (topDimension F) → ℝ) :=
  LinearMap.pi fun l => LinearMap.proj ((topCoordEquiv F).symm l)

/-- Combine the differential of the minimizing chart with the rotation of crossing bonds. -/
private def topLinear (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (P : (Fin (topDimension F) → ℝ) →L[ℝ] StepVariable (finiteCells F)) : (TopCoord F → ℝ) →ₗ[ℝ] (ChartCoord F → ℝ) :=
  let N : (TopCoord F → ℝ) → ChartCoord F → ℝ := fun u i =>
    imaginaryComponents (expLeftDeriv (w i.1.1.1 i.1.1.2) (toImaginary (P (topCoordsOf u) i.1))) i.2 +
      if IsCrossingBond i.1.1 then
        imaginaryComponents (NormedSpace.exp (w i.1.1.1 i.1.1.2 : ℍ[ℝ]) *
          (topRotation (topCoordsOf u) (enclosingCell i.1.1.1) i.1.1.2 : ℍ[ℝ]) *
          NormedSpace.exp (-(w i.1.1.1 i.1.1.2 : ℍ[ℝ]))) i.2
      else 0
  { toFun := N
    map_add' := fun u u' => funext fun i => by
      simp only [N, Pi.add_apply, map_add, toImaginary_add, Submodule.coe_add,
        imaginaryComponents_add, mul_add, add_mul]
      split_ifs <;> (try simp only [add_zero]) <;> ring
    map_smul' := fun c u => funext fun i => by
      simp only [N, Pi.smul_apply, map_smul, toImaginary_smul, Submodule.coe_smul,
        imaginaryComponents_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply, smul_eq_mul]
      split_ifs <;> (try simp only [mul_zero, add_zero]) <;> ring }

private theorem excessHessian_eq_chartedHessian_of_hypotheses
    (a ρ : ℝ) (ha : 0 < a) (V : F.GaugeField F.top) (hTop : ∀ y i, (y, i) ∈ innerBonds (finiteCells F) F.top)
    (hLow : ∀ y i, (y, i) ∈ innerBonds (finiteCells F) F.depth) (hmin : ∀ᶠ σ in 𝓝 (0 : Fin (topDimension F) → ℝ),
      ∃ w, IsMinimizingChart a (finiteCells F) (rotatedField (topRotation σ) V) ρ w)
    (hana : ∀ b ∈ chordBonds (finiteCells F), IsBondAnalyticAt (minimizingBondCoordinate a ρ (finiteCells F) b) V)
    (hC2 : SmoothExcessAt a ρ V) (hvel : SecondDerivExcessEnergyEqExcessHessianAt a ρ F V)
    (hgauge : ∀ (g : F.Site F.depth → UnitQuaternion), (∀ z : F.Cell, g (cellCentre F.depth z) = 1) →
      ∀ (W : F.GaugeField F.depth) (V' : F.GaugeField F.top),
        excessEnergy a (BlockAverages.gaugeTransform g W) V' = excessEnergy a W V') :
    ExcessHessianEqChartHessianAt a ρ F V := by
  have hE := contDiffAt_chartExcess a ρ V hC2
  have hPd := (analyticAt_minimizerBranch hana).differentiableAt.hasFDerivAt
  have hcrit : ∀ᶠ σ in 𝓝 (0 : Fin (topDimension F) → ℝ),
      IsLocalMin (chartExcess a ρ V) (minimizerBranch a ρ V σ, σ) := by
    filter_upwards [hmin] with σ hσ
    exact Eventually.of_forall fun z =>
      (chartExcess_minimizerBranch hLow hσ).trans_le (MinimizersFormOneGaugeOrbit.excess_nonneg ha _ _)
  let M := topLinear (minimizerChart a ρ V) (fderiv ℝ (minimizerBranch a ρ V) 0)
  refine ⟨M, fun A v x γ hγ hch htr => ?_⟩
  set P := fderiv ℝ (minimizerBranch a ρ V) 0 with hP
  set σ := rotationCoords v with hσ; set η' := stepPointOf x + P σ with hη
  set ξ := stepCoordinates η' with hξ; set w := minimizerChart a ρ V with hw
  have hA (y) (i) : (A y i : ℍ[ℝ]) = chartLeftVelocity w ξ v y i + covariantDifference (chartedField w V) γ (y, i) := by
    have hd := hasDerivAt_fieldPath γ w ξ v V y i
    have hre : (chartLeftVelocity w ξ v y i + covariantDifference (chartedField w V) γ (y, i)).re = 0 := by
      exact re_eq_zero_of_unit_curve (Z := fun r => fieldPath γ w ξ v V r y i) (by rwa [fieldPath_zero])
    refine quaternion_ext_of_components (by rw [hre]; exact (A y i).2) fun α => ?_
    have hb := hLow y i
    by_cases ht : IsAxialTreeBond (y, i)
    · have hb' : (y, i) ∈ treeEdges F := Finset.mem_filter.2 ⟨hb, ht⟩
      have h1 : imaginaryComponents (A y i : ℍ[ℝ]) α =
          imaginaryComponents (covariantDifference (chartedField w V) γ (y, i)) α := htr ⟨⟨(y, i), hb'⟩, α⟩
      rwa [show chartLeftVelocity w ξ v y i = 0 by simp [chartLeftVelocity, if_neg ht.1, if_pos ht], zero_add]
    · have hb' : (y, i) ∈ chordBonds (finiteCells F) := Finset.mem_filter.2 ⟨hb, ht⟩
      have h1 : imaginaryComponents (A y i : ℍ[ℝ]) α = imaginaryComponents (expLeftDeriv
        (w y i) (toImaginary (stepPointOf x ⟨(y, i), hb'⟩))) α + imaginaryComponents (covariantDifference
        (chartedField w V) γ (y, i)) α + M (topCoords v) (⟨(y, i), hb'⟩, α) := hch ⟨⟨(y, i), hb'⟩, α⟩
      have hcoords : topCoordsOf (topCoords v) = rotationCoords v := rfl
      simp only [M, topLinear, LinearMap.coe_mk, AddHom.coe_mk, hcoords, topRotation_rotationCoords hTop] at h1
      have hξy : (ξ y i : ℍ[ℝ]) = (toImaginary (stepPointOf x ⟨(y, i), hb'⟩) : ℍ[ℝ]) +
          (toImaginary (P σ ⟨(y, i), hb'⟩) : ℍ[ℝ]) := by
        simp only [hξ, stepCoordinates, dif_pos hb', hη, Pi.add_apply, toImaginary_add, Submodule.coe_add]
      rw [imaginaryComponents_add, h1]
      by_cases hc : IsCrossingBond (y, i) <;>
        simp only [chartLeftVelocity, hc, ht, if_true, if_false, hξy, map_add,
          imaginaryComponents_add, hw, hP, hσ] <;> ring
  have hZ0 : fieldPath γ w ξ v V 0 = stepMinimizer a ρ V := fieldPath_zero γ w ξ v V
  have hZ'0 : (fun r : ℝ => rotatedField (r • v) V) 0 = V := by simp [rotatedField_zero]
  have hc2 : ∀ x i, ContDiffAt ℝ 2 (fun r : ℝ => ((rotatedField (r • v) V x i : UnitQuaternion) : ℍ[ℝ])) 0 := fun y i => by
    simp only [rotatedField, Submonoid.coe_mul, coe_expUnit, Pi.smul_apply, Submodule.coe_smul]
    exact (contDiffAt_quatExp_smul _).mul contDiffAt_const
  have hd2 : ∀ x i, HasDerivAt (fun r : ℝ => ((rotatedField (r • v) V x i : UnitQuaternion) : ℍ[ℝ]))
      ((v x i : ℍ[ℝ]) * (((fun r : ℝ => rotatedField (r • v) V) 0 x i : UnitQuaternion) : ℍ[ℝ])) 0 := fun y i => by
    rw [hZ'0]; simp only [rotatedField, Submonoid.coe_mul, coe_expUnit, Pi.smul_apply, Submodule.coe_smul]
    exact (hasDerivAt_quatExp_smul _).mul_const _
  have hd1 : ∀ x i, HasDerivAt (fun r => ((fieldPath γ w ξ v V r x i : UnitQuaternion) : ℍ[ℝ]))
      ((A x i : ℍ[ℝ]) * ((fieldPath γ w ξ v V 0 x i : UnitQuaternion) : ℍ[ℝ])) 0 := fun y i => by
    rw [fieldPath_zero, hA]; exact hasDerivAt_fieldPath γ w ξ v V y i
  have hv := (hvel (fieldPath γ w ξ v V) (fun r => rotatedField (r • v) V) A v hZ0 hZ'0
    (contDiffAt_fieldPath γ w ξ v V) hc2 hd1 hd2).2
  have hZ'1 : rotatedField ((0 : ℝ) • v) V = V := hZ'0; rw [hZ0, hZ'1] at hv
  have hkey : (fun r : ℝ => excessEnergy a (fieldPath γ w ξ v V r) (rotatedField (r • v) V)) =
      fun r : ℝ => chartExcess a ρ V
        (r • ((η', σ) : StepVariable (finiteCells F) × (Fin (topDimension F) → ℝ))) := funext fun r => by
    have hcentre (z : F.Cell) : gaugePath γ r (cellCentre F.depth z) = 1 := by
      simp [gaugePath, hγ, _root_.YangMills.Construction.TorusFields.expUnit_zero]
    have htop : topRotation (r • σ) = r • v := by rw [map_smul, hσ, topRotation_rotationCoords hTop]
    unfold fieldPath; rw [hgauge _ hcentre]
    simp only [chartPath, chartExcess, Prod.smul_fst, Prod.smul_snd, htop, stepCoordinates_smul]; rfl
  rw [← hv, hkey]
  have h1 := LineCalculus.second_deriv_along_line (x := 0) (d := (η', σ)) hE; simp only [zero_add] at h1
  have h2 := hessian_on_minimum_branch (P := P) hE (minimizerBranch_zero a ρ V) hPd hcrit η' σ
  have h3 := second_fderiv_eq_chartedHessian_form (V := V) (a := a) (ρ := ρ) hE
    (minimalAction a (finiteCells F) F.top V) (fun η => by
    have e : chartedEnergyAtMinimizer a ρ V η = blockEnergy a (finiteCells F) F.depth
        (chartedField (fun y i => minimizerChart a ρ V y i + stepCoordinates η y i) V) V := by
      show blockEnergy a (finiteCells F) F.depth (chartedField (coordsAboveFrame true a ρ 0 V η) V) V = _
      simp [minimizerChart, coordsAboveFrame, stepCoordinates_zero]; rfl
    rw [e]; simp only [chartExcess, map_zero, rotatedField_zero, excessEnergy]
    ring) x
  have h4 : η' - P σ = stepPointOf x := hη.symm ▸ add_sub_cancel_right _ _
  rw [h4] at h2; exact h1.trans (h2.trans h3)
end ExcessHessianChart
open BlockAverages ColdStepAtMirrorFrames ReferenceDensity TorusFields ExcessHessianChart in
theorem excessHessianEqChartHessian_holds (hN : MinimizerNearTrivialField)
    (hGC : BlockAverages.gaugeCovarianceStatement) : ExcessHessianEqChartHessian := by
  intro a ha L hL inst t m ρ hm h0 h1
  have hs : ∀ i, 0 < (torusFrame L t m).extent i := fun _ => show 0 < m by
    have := hL.2; omega
  have hinner (j) (y : (torusFrame L t m).Site j) (i : Fin 4) :=
    FibreHessianSteps.mem_innerBonds_all (F := torusFrame L t m) hL.1 hs (j := j) (y, i)
  filter_upwards [(hN a ha L hL t m ρ hm h0 h1).2] with V₀ hQ
  obtain ⟨hnear, -, hpos, hana, hC2, hvel⟩ := hQ
  let V := readAtLevel (torusFrame L t m) (torusFrame L t m).top V₀
  have ht : Continuous (fun σ => rotatedField (topRotation σ) V) :=
    continuous_pi fun y => continuous_pi fun i => (TorusFields.continuous_expUnit.comp
    ((continuous_apply i).comp ((continuous_apply y).comp topRotation.continuous))).mul continuous_const
  have hlim := ht.tendsto 0; simp only [map_zero, rotatedField_zero] at hlim
  refine ⟨hvel, hpos, ?_⟩
  exact excessHessian_eq_chartedHessian_of_hypotheses a ρ ha V
    (hinner (torusFrame L t m).top) (hinner (torusFrame L t m).depth) (hlim.eventually hnear) hana hC2 hvel
    (fun g hg W V' => by
      unfold excessEnergy
      rw [GaugeFixing.blockEnergy_gaugeTransform (F := torusFrame L t m) hGC hL.pos a _ g hg])
end YangMills.Construction.RunningCouplingSlope
end
