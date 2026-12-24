import YangMills.Flow.Coupling.FibreDirectionsAtALeastPointProof
import YangMills.Expansion.Coupling.FunctionOfTheWholeChain
import YangMills.Flow.Towers.QuadraticFormsAndTransposesOnTheRealSpacesProof
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.RunningCouplingSlope.GaugeChangeHessian
open Filter Tower Matrices FibreActionProof
open MinimizerDrift (levelFieldDeriv levelFieldDeriv_eq_tangentTransport)
open CompactPointChain (chainActionCoords contDiffAt_chainAction_coords ofCoords_leftChart_line)
open MinimizerHessian (gaugeExpCurve leftGaugeGenerator rightGaugeGenerator
  ofCoords_twoSidedExp coordsOfForms_gaugeOrbit_mul)
open scoped Topology
section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {Φ : A → ℝ} {x : A}
noncomputable def pullChart (Φ : A → ℝ) (x a : A) : ℝ := Φ (expChart x a)
theorem contDiffAt_pullChart (hΦ : ContDiffAt ℝ 2 Φ x) : ContDiffAt ℝ 2 (pullChart Φ x) 0 :=
  (show ContDiffAt ℝ 2 Φ (expChart x 0) by simpa [expChart_zero] using hΦ).comp 0 (FibreActionProof.contDiffAt_expChart x 0)
theorem hessian_pullChart_diag (hΦ : ContDiffAt ℝ 2 Φ x) (a : A) : fderiv ℝ (fderiv ℝ (pullChart Φ x)) 0 a a =
      fderiv ℝ (fderiv ℝ Φ) x (a * x) (a * x) + fderiv ℝ Φ x (a * a * x) := by
  let p (s : ℝ) := expChart x (s • a)
  have hp : ContDiffAt ℝ 2 p 0 := (FibreActionProof.contDiffAt_expChart x _).comp 0
      (show ContDiffAt ℝ 2 (fun s : ℝ => s • a) 0 from contDiffAt_id.smul contDiffAt_const)
  have hd (s : ℝ) : HasDerivAt p (NormedSpace.exp (s • a) * a * x) s :=
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) a s :).mul_const x
  have h1 : deriv p 0 = a * x := by simpa using (hd 0).deriv
  have h2 : deriv (deriv p) 0 = a * a * x := by
    rw [show deriv p = fun s => NormedSpace.exp (s • a) * a * x from funext fun s => (hd s).deriv]
    simpa using (((hasDerivAt_exp_smul_const (𝕂 := ℝ) a (0 : ℝ) :).mul_const a).mul_const x).deriv
  rw [← MinimizerHessian.second_deriv_comp_line (contDiffAt_pullChart hΦ)]
  exact (LineCalculus.second_deriv_comp_curve hΦ hp (by simp [p, expChart_zero])).trans (by rw [h1, h2])
theorem hessian_pullChart (hΦ : ContDiffAt ℝ 2 Φ x) (a b : A) : fderiv ℝ (fderiv ℝ (pullChart Φ x)) 0 a b =
    fderiv ℝ (fderiv ℝ Φ) x (a * x) (b * x) + (1 / 2 : ℝ) * fderiv ℝ Φ x ((a * b + b * a) * x) := by
  have hG := contDiffAt_pullChart hΦ
  have h := hessian_pullChart_diag hΦ (a + b); simp only [add_mul, mul_add, map_add, add_apply] at h ⊢
  rw [hG.isSymmSndFDerivAt (by norm_num) b a, hΦ.isSymmSndFDerivAt (by norm_num) (b * x) (a * x)] at h
  linarith [hessian_pullChart_diag hΦ a, hessian_pullChart_diag hΦ b]
end
section
variable {L n k : ℕ} [NeZero L]
theorem leftDeriv_eq_fderiv {X : ChainPoint L n k} (hX : IsCompactValued X) (a : ℝ) (ξ : LevelForms L n k) : leftDeriv
    (chainAction a) X ξ = fderiv ℝ (chainActionCoords a) (toCoordinates X) (toAlgebraValues ξ * toCoordinates X) := by
  have h := MinimizerDrift.hasDerivAt_comp_leftChart_line (contDiffAt_chainAction_coords hX a) (toAlgebraValues ξ)
  simpa only [leftDeriv, ← ofCoords_leftChart_line] using! h.deriv
theorem leftSecondDeriv_eq_hessian {X : ChainPoint L n k} (hX : IsCompactValued X) (a : ℝ)
    (ξ ξ' : LevelForms L n k) : leftSecondDeriv (chainAction a) X ξ ξ' = fderiv ℝ
    (fderiv ℝ (pullChart (chainActionCoords a) (toCoordinates X))) 0 (toAlgebraValues ξ) (toAlgebraValues ξ') := by
  have h := Calculus.hasDerivAt_iterated_directional (contDiffAt_pullChart (contDiffAt_chainAction_coords hX a))
    (toAlgebraValues ξ) (toAlgebraValues ξ')
  simpa only [leftSecondDeriv, ← FibreActionProof.ofCoordinates_expChart, map_add, map_smul] using! h.deriv
theorem I_smul_mul_cancel {W M N : ComplexMatrix2} (hW : IsUnit W.det)
    (h : (Complex.I • M) * W = (Complex.I • N) * W) : M = N := by
  suffices h1 : Complex.I • M = Complex.I • N from smul_right_injective _ Complex.I_ne_zero h1
  · simpa [mul_assoc, Matrix.mul_nonsing_inv _ hW] using congrArg (· * W⁻¹) h
section
variable (hxor : Tower.OrientationDichotomyThroughTop L n k) {X : ChainPoint L n k} (hX : IsCompactValued X)
include hxor X hX
theorem topDeriv_spec : IsTopDeriv X (topDeriv X) :=
  Classical.epsilon_spec (p := IsTopDeriv X) (MinimizerDrift.exists_tangentTransport_linear hxor hX le_rfl)
end
theorem exists_gaugeOrbit_linear (hxor : Tower.OrientationDichotomyThroughTop L n k) {X : ChainPoint L n k}
    (hX : IsCompactValued X) : ∃ O : vertexFunctionSpace L n k 0 →ₗ[ℝ] LevelForms L n k, ∀ l,
    formValues (O l) = gaugeOrbitValues X (l : Vertex L n k 0 → ComplexMatrix2) := by
  have hex (l : vertexFunctionSpace L n k 0) : ∃ ζ : LevelForms L n k, formValues ζ = gaugeOrbitValues X l.val := by
    have hl := MinimizerDrift.vertexFunction_apply_mem l
    let fine := RealLinearMaps.covDiffOnRealForms X.fine
      (fun b _ => (hX.2 0 (Nat.zero_le _)).1 b trivial) (hxor 0 (Nat.zero_le _)) l
    have m1 (i : Fin k) : (gaugeOrbitValues X l.val).2 i ∈ edgeFormSpace L n k (i + 1) := by
      simp only [gaugeOrbitValues]
      refine Tower.extendOddly_edgeForm (hxor _ i.2) fun c hc => ?_; simp only [dif_pos hc]
      exact ComplexMatrix2.hermitianTraceless.sub_mem
        (ComplexMatrix2.conjugateBy_mem_hermitianTraceless (hX.1 _ _) _ (hl _)) (hl _)
    exact ⟨(fine,fun i => ⟨_,m1 i⟩),rfl⟩
  choose O hO using hex
  refine ⟨{ toFun := O, map_add' := fun l l' => ?_, map_smul' := fun r l => ?_ }, hO⟩
  · apply Quiet.Orbit.algebra_inj; rw [map_add]; funext i
    simp only [Pi.add_apply,MinimizerHessian.gaugeOrbit_algebra (hO _),Submodule.coe_add,
      LeftChartGauge.conjugateBy_add,smul_sub,smul_add]
    abel
  · apply Quiet.Orbit.algebra_inj; rw [map_smul]; funext i
    simp only [Pi.smul_apply,MinimizerHessian.gaugeOrbit_algebra (hO _),Submodule.coe_smul,
      RingHom.id_apply,LeftChartGauge.conjugateBy_smul,← smul_sub]
    rw [smul_comm]
end

theorem diag_second {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => f (s + t)) 0) 0 = deriv (deriv f) 0 := by
  simp_rw [deriv_comp_const_add f, add_zero]
private theorem second_relative {f : ℝ → ComplexMatrix2} (hf : ContDiffAt ℝ 2 f 0) (W : ComplexMatrix2) :
    deriv (deriv fun r => Complex.I⁻¹ • (f r * W)) 0 = Complex.I⁻¹ • (deriv (deriv f) 0 * W) := by
  have h : deriv (fun r => Complex.I⁻¹ • (f r * W)) =ᶠ[𝓝 0] fun r => Complex.I⁻¹ • (deriv f r * W) := by
    filter_upwards [LineCalculus.eventually_differentiable hf] with r hr
    rw [deriv_fun_const_smul_field, deriv_mul_const hr]
  rw [h.deriv_eq, deriv_fun_const_smul_field,
    deriv_mul_const ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))]
open MinimizerHessian (gaugeExpCurve_mem_compact contDiffAt_smul_line twoSidedExp_mem_compact)
open MinimizerDrift (eventually_isCompactValued_leftChart contDiffAt_levelField_coords)
theorem fibreHessianAfterGaugeChange_holds (hC : ContourMeanGaugeCovariant) (hg : Tower.ActionFacts.Statement) :
    FibreHessianAfterGaugeChange := fun a L hL k n hk hn => by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  haveI : NeZero L := ⟨hL.pos.ne'⟩
  have hxor : Tower.OrientationDichotomyThroughTop L n (k' + 1) := RealLinearMaps.orientationThroughTop hL hn
  intro X hX hMap μ hμ ξ ℓ hℓ hξ; let l := (ℓ : Vertex L n (k' + 1) 0 → ComplexMatrix2)
  have hs (x) : l x ∈ ComplexMatrix2.hermitianTraceless := MinimizerDrift.vertexFunction_apply_mem ℓ x
  let ζ₀ := gaugeOrbitMap X ℓ; have hζ₀ : formValues ζ₀ = gaugeOrbitValues X l := hMap.orbit_spec ℓ
  have hker : topDeriv X (ξ + ζ₀) = 0 := LinearMap.mem_ker.mp hξ
  have hM (c : PositiveEdge L n (k' + 1) (k' + 1)) : tangentTransport X (ξ + ζ₀) (k' + 1) c.1 = 0 := by
    rw [← topDeriv_spec hxor hX (ξ + ζ₀), hker]; rfl
  let u (r : ℝ) := expChart (toCoordinates X) (r • toAlgebraValues ξ)
  let y (r : ℝ) := NormedSpace.exp (r • leftGaugeGenerator l) * u r * NormedSpace.exp (r • rightGaugeGenerator l)
  have hy : ContDiffAt ℝ 2 y 0 := by
    have h (b : Coordinate L n (k' + 1) → ComplexMatrix2) :=
      (contDiffAt_normedExp ((fun r : ℝ => r • b) 0)).comp 0 (contDiffAt_smul_line b)
    exact ((h _).mul ((h (toAlgebraValues ξ)).mul contDiffAt_const)).mul (h _)
  have y0 : y 0 = toCoordinates X := by simp [y, u, expChart_zero]
  have yd : deriv y 0 = toAlgebraValues (ξ + ζ₀) * toCoordinates X := by
    have hl := hasDerivAt_exp_smul_const (𝕂 := ℝ) (leftGaugeGenerator l) (0 : ℝ)
    have hr := hasDerivAt_exp_smul_const (𝕂 := ℝ) (rightGaugeGenerator l) (0 : ℝ)
    have hu := MinimizerDrift.hasDerivAt_leftChart_line (toCoordinates X) (toAlgebraValues ξ)
    rw [map_add, add_mul, coordsOfForms_gaugeOrbit_mul hX hζ₀]; refine ((hl.mul hu).mul hr).deriv.trans ?_
    simp [expChart_zero, l]
    <;> abel
  have yr (r ι) : y r ι ∈ PeriodicLattice.compactGaugeGroup := by
    exact twoSidedExp_mem_compact (x := u r) (MinimizerDrift.line_mem hX ξ r) hs r ι
  obtain ⟨ζ, h₁, h₂⟩ := MinimizerHessian.compare_fibre_curve hxor hX a _ y hy y0 yd yr (by
    intro c; change levelFieldDeriv X _ c.1 _ = 0
    rw [levelFieldDeriv_eq_tangentTransport hX _ _ le_rfl c.1 c.2, hM, smul_zero, zero_mul])
  have dec (r) : ofCoordinates (y r) = gaugeTransformPoint (gaugeExpCurve l r) (ofCoordinates (u r)) :=
    ofCoords_twoSidedExp l hs (u r) r
  have hu : ∀ᶠ r in 𝓝 0, IsCompactValued (ofCoordinates (u r)) := eventually_isCompactValued_leftChart hxor hX ξ
  have act : (fun r => chainActionCoords a (y r)) =ᶠ[𝓝 0] fun r : ℝ => chainAction a (expMove (r • ξ) X) := by
    filter_upwards [hu] with r hr
    rw [chainActionCoords, dec, FibreActionProof.chainAction_gaugeTransformPoint hC hL hn hg a
      (X := ofCoordinates (u r)) (hr.2 0 (Nat.zero_le _)) (v := gaugeExpCurve l r) (gaugeExpCurve_mem_compact hs r)]
    exact congrArg (chainAction a) (ofCoords_leftChart_line ξ r)
  have ha₂ : leftSecondDeriv (chainAction a) X ξ ξ = deriv (deriv fun r => chainActionCoords a (y r)) 0 := by
    simp only [leftSecondDeriv, ← add_smul, act.deriv.deriv_eq]
    exact diag_second (fun r : ℝ => chainAction a (expMove (r • ξ) X))
  have dr (r : ℝ) : (fun z => ComplexMatrix2.matExp (Complex.I • (-chainDrift X (r • ξ) (k' + 1) z))) =
      restrictVertexFunction (k' + 1) (gaugeExpCurve l r) := by
    change _ = gaugeExpCurve (restrictVertexFunction (k' + 1) l) r
    rw [show restrictVertexFunction (k' + 1) l = chainDrift X ξ (k' + 1) by
      exact (congrArg Subtype.val hℓ).trans (hMap.drift_spec ξ)]
    rw [← hMap.drift_spec, ← hMap.drift_spec, map_smul]; funext z
    simp only [gaugeExpCurve, Submodule.coe_smul, Pi.smul_apply, Complex.coe_smul, smul_neg]
  have eq : restrictToPositiveEdges
      (topDeriv X (-ζ) : Edge L n (k' + 1) (k' + 1) → ComplexMatrix2) = topSecondVariation X ξ ξ := by
    funext c; let W := levelField X (k' + 1) c.1
    let f (r : ℝ) := levelField (ofCoordinates (y r)) (k' + 1) c.1
    have hf : ContDiffAt ℝ 2 f 0 := (contDiffAt_levelField_coords hX le_rfl c.1).comp_contDiffWithinAt_of_eq 0 hy y0
    have top : (fun r : ℝ => topRelativeField X (r • ξ) c) =ᶠ[𝓝 0] fun r => Complex.I⁻¹ • (f r * W⁻¹) := by
      filter_upwards [hu] with r hr
      unfold f
      rw [dec, FibreActionProof.levelField_gaugeTransformPoint hC hL hn (ofCoordinates (u r)) (v := gaugeExpCurve l r)
        (fun x => FibreActionProof.det_eq_one_of_compact (gaugeExpCurve_mem_compact hs r x)) _ le_rfl]
      unfold u; rw [ofCoords_leftChart_line, topRelativeField, dr]
    have ht : topSecondVariation X ξ ξ c = Complex.I⁻¹ • (deriv (deriv f) 0 * W⁻¹) := by
      simp only [topSecondVariation, ← add_smul]
      exact (diag_second (fun r : ℝ => topRelativeField X (r • ξ) c)).trans
        (top.deriv.deriv_eq.trans (second_relative hf _))
    have hz : (Complex.I • tangentTransport X ζ (k' + 1) c.1) * W = -deriv (deriv f) 0 :=
      (levelFieldDeriv_eq_tangentTransport hX ζ _ le_rfl c.1 c.2).symm.trans (h₂ c)
    have hW : IsUnit W.det := FibreActionProof.isUnit_det_of_compact ((hX.2 _ le_rfl).1 c.1 (Set.mem_univ _))
    change (topDeriv X (-ζ) : Edge L n (k' + 1) (k' + 1) → ComplexMatrix2) c.1 = _
    rw [map_neg, Submodule.coe_neg, Pi.neg_apply, hMap.topDeriv_spec, ht, ← neg_eq_iff_eq_neg.mpr hz,
      neg_mul, mul_assoc, Matrix.mul_nonsing_inv _ hW, mul_one, smul_neg, inv_smul_smul₀ Complex.I_ne_zero]
  have c1 := (hμ (-ζ)).symm; rw [edgeFormPairing, eq, leftDeriv_eq_fderiv hX, map_neg, neg_mul, map_neg] at c1
  rw [MinimizerHessian.fibreHessian_eq_line hX _, gaugedFormValue, ha₂, c1]
  exact (sub_eq_iff_eq_add.mp h₁).trans (by rw [sub_neg_eq_add, add_comm])
theorem _root_.YangMills.SharedProofs.expMove_zero {L n k : ℕ} {X : ChainPoint L n k} (hX : X.fine ∈
    fieldsIn L n k 0 PeriodicLattice.complexGaugeGroup) (η : LevelForms L n k) : expMove ((0 : ℝ) • η) X = X := by
  simp only [expMove, zero_smul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, ZeroMemClass.coe_zero,
    smul_zero, ComplexMatrix2.matExp, NormedSpace.exp_zero, one_mul, CurveDifferentialsProof.expTwist_zero hX]
end YangMills.Construction.RunningCouplingSlope.GaugeChangeHessian
