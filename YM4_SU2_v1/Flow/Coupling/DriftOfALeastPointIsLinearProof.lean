import YangMills.Flow.Coupling.PlainIteratesAreHolomorphicAtARadiusProof
import YangMills.Gibbs.Coordinates.CovarianceOfComplexContourVariablesProof
import YangMills.Flow.Coupling.ActionOnTheFibreUnderAGaugeFunctionProof

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace YangMills.Construction.RunningCouplingSlope.MinimizerDrift
open Filter YangMills.Construction.Tower YangMills.Construction.Matrices
open scoped Topology
open FibreActionProof
variable {L n k : ℕ} in
variable [NeZero L] in
theorem contDiffAt_levelField_coords {X : ChainPoint L n k} (hX : IsCompactValued X) {j : ℕ}
    (hj : j ≤ k) (b : Edge L n k j) (r : WithTop ℕ∞ := 2) : ContDiffAt ℝ r
    (fun w => levelField (ofCoordinates w) j b) (toCoordinates X) := (smooth_coordinates hX r).level j hj b
section AlongLeftChart
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem hasDerivAt_leftChart_line (x a : A) : HasDerivAt (fun r : ℝ => expChart x (r • a)) (a * x) 0 := by
  simpa [expChart] using ((hasDerivAt_exp_smul_const (𝕂 := ℝ) a (0 : ℝ)).mul_const x :)
theorem hasDerivAt_comp_leftChart_line {Ψ : A → F} {x : A} (hΨ : ContDiffAt ℝ 2 Ψ x) (a : A) :
    HasDerivAt (fun r : ℝ => Ψ (expChart x (r • a))) (fderiv ℝ Ψ x (a * x)) 0 := by
  exact (hΨ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hasDerivAt_leftChart_line x a) (by simp [expChart_zero])
end AlongLeftChart
-- Tangent coordinates
variable {L n k : ℕ} [NeZero L]
instance instFintypeEdge {j : ℕ} : Fintype (Edge L n k j) := Fintype.ofFinite _
def levelFieldDeriv (X : ChainPoint L n k) (j : ℕ) (b : Edge L n k j) : (Coordinate L n k →
    ComplexMatrix2) →L[ℝ] ComplexMatrix2 := fderiv ℝ (fun w => levelField (ofCoordinates w) j b) (toCoordinates X)
theorem levelField_ofCoords_opposite (w : Coordinate L n k → ComplexMatrix2) {j : ℕ} (hj : j ≤ k)
    {b : Edge L n k j} (hb : ¬b.IsPositivelyOriented) :
    levelField (ofCoordinates w) j b = (levelField (ofCoordinates w) j b.opposite)⁻¹ := by
  cases j with
  | zero =>
    have e : ∀ b' : Edge L n k 0, levelField (ofCoordinates w) 0 b' =
        fieldOfPositiveValues (fun b => w (Sum.inl b)) b' := fun _ => rfl
    rw [e, e, ChainActionFibreSmooth.fieldOfPositiveValues_of_not_pos _ hb,
      MeanStableFields.fieldOfPositiveValues_of_pos _ (PeriodicLattice.Bond.opposite_isPositivelyOriented hb)]
  | succ j => exact ChainActionFibreSmooth.levelField_succ_of_not_pos _ hj hb
theorem tangentTransport_succ_pos (X : ChainPoint L n k) (ξ : LevelForms L n k) {j : ℕ}
    (h : j < k) {b : Edge L n k (j + 1)} (hb : b.IsPositivelyOriented) : tangentTransport X ξ (j + 1) b =
    ComplexMatrix2.conjugateBy (X.noise ⟨j, h⟩ ⟨b, hb⟩) (holLeftDifferential normalizedMean
    (levelField X j) (tangentTransport X ξ j) b) + (ξ.2 ⟨j, h⟩ : Edge L n k (j + 1) → ComplexMatrix2) b := by
  simp only [tangentTransport, dif_pos h, extendOddly, if_pos hb, dif_pos hb]
theorem levelField_leftChart_zero {X : ChainPoint L n k} (hX : IsCompactValued X)
    (a : Coordinate L n k → ComplexMatrix2) (j : ℕ) :
    levelField (ofCoordinates (expChart (toCoordinates X) ((0 : ℝ) • a))) j = levelField X j := by
  rw [zero_smul, expChart_zero, ofCoordinates_toCoordinates (hX.2 0 (Nat.zero_le _))]
theorem hasDerivAt_levelField_line {X : ChainPoint L n k} (hX : IsCompactValued X) {j : ℕ}
    (hj : j ≤ k) (b : Edge L n k j) (a : Coordinate L n k → ComplexMatrix2) : HasDerivAt
    (fun r : ℝ => levelField (ofCoordinates (expChart (toCoordinates X) (r • a))) j b) (levelFieldDeriv X j b
    (a * toCoordinates X)) 0 := hasDerivAt_comp_leftChart_line (contDiffAt_levelField_coords hX hj b) a
/-- On a physical branch the normalization is holomorphic and group-valued.
Restricting its differential to real curves gives the tangent recursion. -/
theorem compact_mean {j : ℕ} [Fintype (Edge L n k j)] {V : Edge L n k j → ComplexMatrix2} (hV : V ∈ fieldSpace L n k j)
    (c : Edge L n k (j+1)) (hr : meanRadius V c ≠ 0) : normalizedMean V c ∈ PeriodicLattice.compactGaugeGroup ∧
    AnalyticAt ℂ (fun W => meanRadius W c) V ∧ AnalyticAt ℂ (fun W => normalizedMean W c) V := by
  have hq := QuaternionicContourMeans.contourMean_mem_quaternionMatrices (fun b => hV.1 b trivial) c
  have hd := SharedProofs.det_contourMean_ne_zero hr
  exact ⟨ComplexMatrix2.normalize_quaternionMatrix_mem_specialUnitary hq hd,
    SmoothChain.analyticAt_contour_normalization V (isUnit_det_of_mem_fieldSpace hV)
      c (ComplexMatrix2.det_quaternionMatrix_mem_slitPlane hq hd) hr⟩
/-- A real curve through W determines the complex twist velocity once
the positive bonds agree. On reverse bonds differentiate the inverse. -/
theorem hasDerivAt_expTwist_line {j : ℕ} {W v : Edge L n k j → ComplexMatrix2} (hW : W ∈ fieldSpace L n k j)
    {f : ℝ → Edge L n k j → ComplexMatrix2} (hf : HasDerivAt f v 0) (h0 : f 0 = W)
    (hrev : ∀ t (b : Edge L n k j), ¬ b.IsPositivelyOriented → f t b = (f t b.opposite)⁻¹)
    (B : Edge L n k j → ComplexMatrix2) (hpos : ∀ b : Edge L n k j, b.IsPositivelyOriented →
    v b = (Complex.I • B b) * W b) : HasDerivAt (fun t : ℂ => PeriodicLattice.expTwist (t • B) W) v 0 := by
  have hp (b : Edge L n k j) (hb : b.IsPositivelyOriented) :
      HasDerivAt (fun t : ℂ => ComplexMatrix2.matExp (Complex.I • (t • B b)) * W b) (v b) 0 := by
    rw [hpos b hb]; exact (HolDifferentialAtOneProof.hasDerivAt_matExp_I_smul (B b)).mul_const (W b)
  refine hasDerivAt_pi.2 fun b => ?_; by_cases hb : b.IsPositivelyOriented
  · simpa only [PeriodicLattice.expTwist,if_pos hb,Pi.smul_apply] using! hp b hb
  · let c := b.opposite; have hu := isUnit_det_of_mem_fieldSpace hW c
    have hr : HasDerivAt (fun t => (f t c)⁻¹) (v b) 0 := by
      rw [← show (fun t => f t b) = fun t => (f t c)⁻¹ from funext fun t => hrev t b hb]
      exact hasDerivAt_pi.1 hf b
    have e := hr.unique (ComplexMatrix2.hasDerivAt_matrix_inv (hasDerivAt_pi.1 hf c) (by rw [h0]; exact hu))
    rw [h0] at e; simp only [PeriodicLattice.expTwist,if_neg hb,Pi.smul_apply]
    exact (ComplexMatrix2.hasDerivAt_matrix_inv (hp c (PeriodicLattice.Bond.opposite_isPositivelyOriented hb))
      (by simpa [ComplexMatrix2.matExp] using hu)).congr_deriv
        (by simpa [ComplexMatrix2.matExp] using e.symm)
theorem levelFieldDeriv_eq_tangentTransport {X : ChainPoint L n k} (hX : IsCompactValued X)
    (ξ : LevelForms L n k) : ∀ j, j ≤ k → ∀ b : Edge L n k j, b.IsPositivelyOriented →
      levelFieldDeriv X j b (toAlgebraValues ξ * toCoordinates X) =
        (Complex.I • tangentTransport X ξ j b) * levelField X j b := fun j => by
  induction j with
  | zero =>
    intro _ b hb
    have e : (fun w : Coordinate L n k → ComplexMatrix2 => levelField (ofCoordinates w) 0 b) =
        fun w => w (Sum.inl ⟨b, hb⟩) := funext fun w => by
      exact MeanStableFields.fieldOfPositiveValues_of_pos (fun c => w (Sum.inl c)) hb
    rw [levelFieldDeriv, e, (hasFDerivAt_apply (𝕜 := ℝ)
      (F' := fun _ : Coordinate L n k => ComplexMatrix2) (Sum.inl ⟨b, hb⟩) (toCoordinates X)).fderiv]
    rfl
  | succ j ih =>
    intro hj b hb; have h : j < k := hj
    have hj' : j ≤ k := h.le; have hr := hX.2 j hj'
    obtain ⟨hun,-,ha⟩ := compact_mean hr b (SharedProofs.meanRadius_ne_zero hX ⟨j,h⟩ ⟨b,hb⟩)
    set n₀ := X.noise ⟨j, h⟩ ⟨b, hb⟩ with hn₀; set u := normalizedMean (levelField X j) b with hu
    set d := toAlgebraValues ξ * toCoordinates X with hd'
    have hPd := ha.differentiableAt.hasFDerivAt
    let DP := fderiv ℂ (fun V : Edge L n k j → ComplexMatrix2 => normalizedMean V b) (levelField X j)
    set vel : Edge L n k j → ComplexMatrix2 := fun b' => levelFieldDeriv X j b' d with hvel
    have hB : HasDerivAt (fun r : ℝ => levelField
      (ofCoordinates (expChart (toCoordinates X) (r • toAlgebraValues ξ))) j) vel 0 :=
      hasDerivAt_pi.2 fun b' => hasDerivAt_levelField_line hX hj' b' (toAlgebraValues ξ)
    have hA := hasDerivAt_expTwist_line hr hB (levelField_leftChart_zero hX _ _)
      (fun _ _ hb => levelField_ofCoords_opposite _ hj' hb) (tangentTransport X ξ j) (ih hj')
    have hPA := hPd.comp_hasDerivAt_of_eq 0 hA
      (RealLinearMaps.expTwist_zero_smul (LevelwiseMeans.mem_fieldsIn_of_mem hr) _).symm
    have hPB := (hPd.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hB (levelField_leftChart_zero hX _ _).symm
    have hN : HasDerivAt (fun r : ℝ => expChart (toCoordinates X) (r • toAlgebraValues ξ)
        (Sum.inr ⟨⟨j, h⟩, ⟨b, hb⟩⟩ : Coordinate L n k)) (d (Sum.inr ⟨⟨j, h⟩, ⟨b, hb⟩⟩)) 0 :=
      (hasDerivAt_pi.1 (hasDerivAt_leftChart_line (toCoordinates X) (toAlgebraValues ξ))) _
    have hL0 := hasDerivAt_levelField_line hX hj b (toAlgebraValues ξ)
    have hval := hL0.unique ((hN.mul hPB).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [TransportLocality.levelField_positive _ h hb]
      rfl))
    simp only [Function.comp_apply, levelField_leftChart_zero hX] at hval; rw [zero_smul, expChart_zero] at hval
    change levelFieldDeriv X (j + 1) b d = d (Sum.inr ⟨⟨j,h⟩, ⟨b,hb⟩⟩) * u + n₀ * DP vel at hval
    have hnr : n₀ ∈ PeriodicLattice.compactGaugeGroup := hX.1 _ _
    have hY : HasDerivAt (fun t : ℂ => normalizedMean (PeriodicLattice.expTwist
        (t • tangentTransport X ξ j) (levelField X j)) b * u⁻¹) (DP vel * u⁻¹) 0 :=
      hPA.mul_const _
    have hξ : d (Sum.inr ⟨⟨j, h⟩, ⟨b, hb⟩⟩) =
        (Complex.I • (ξ.2 ⟨j, h⟩ : Edge L n k (j + 1) → ComplexMatrix2) b) * n₀ := rfl
    rw [hval, hξ, TransportLocality.levelField_positive X h hb, tangentTransport_succ_pos X ξ h hb,
      holLeftDifferential, IdentityChartCurves.extendOddly_of_pos _ hb, logDirectionalDeriv, ← hu, ← hn₀]
    rw [hY.deriv, ComplexMatrix2.conjugateBy]
    simp only [smul_add, add_mul, smul_smul, Matrix.smul_mul, Matrix.mul_smul,
      mul_inv_cancel₀ Complex.I_ne_zero, one_smul]
    simp only [mul_assoc, Matrix.nonsing_inv_mul_cancel_left n₀ _ (isUnit_det_of_compact hnr),
      Matrix.nonsing_inv_mul u (isUnit_det_of_compact hun), mul_one]
    abel
-- Compact points
theorem eventually_isCompactValued {E : Type} [TopologicalSpace E] {z : E}
    (hxor : Tower.OrientationDichotomyThroughTop L n k) {X : ChainPoint L n k} (hX : IsCompactValued X) {p : E →
    Coordinate L n k → ComplexMatrix2} (hp : ContinuousAt p z) (h0 : p z = toCoordinates X) (hr : ∀ᶠ r in 𝓝 z,
    ∀ ι, p r ι ∈ PeriodicLattice.compactGaugeGroup) : ∀ᶠ r in 𝓝 z, IsCompactValued (ofCoordinates (p r)) := by
  have h2 : ∀ᶠ r in 𝓝 z, ∀ (i : Fin k) (c : PositiveEdge L n k (i + 1)),
      meanRadius (levelField (ofCoordinates (p r)) i) c.1 ≠ 0 := by
    refine eventually_all.2 fun i => eventually_all.2 fun c => ?_
    have hc : ContinuousAt (fun w => meanRadius (levelField (ofCoordinates w) i) c.1) (toCoordinates X) :=
      ((smooth_coordinates hX 2).radius i c).continuousAt
    rw [← h0] at hc; apply (hc.comp hp).eventually_ne
    simpa only [Function.comp_apply, h0, ofCoordinates_toCoordinates (hX.2 0 (Nat.zero_le _))] using
      SharedProofs.meanRadius_ne_zero hX i c
  filter_upwards [h2, hr] with r h3 h4
  exact FibreActionProof.isCompactValued_of_meanRadius_ne_zero hxor
    (FibreActionProof.fieldOfPositiveValues_mem_fieldSpace (w := fun c => p r (.inl c))
      (fun c => h4 (.inl c)) (hxor 0 (Nat.zero_le _))) (fun i c => h4 (.inr ⟨i,c⟩)) h3

theorem chart_mem {X : ChainPoint L n k} (hX : IsCompactValued X) (ξ : LevelForms L n k) (i : Coordinate L n k) :
    expChart (toCoordinates X) (toAlgebraValues ξ) i ∈ PeriodicLattice.compactGaugeGroup := by
  rw [expChart_apply]; refine FibreActionProof.compact_mul_mem ?_ (toCoordinates_mem_compact hX i)
  rcases i with b | ⟨j,c⟩
  · exact matExp_I_smul_mem_compact (ξ.1.2.1 b.1 b.2)
  · exact matExp_I_smul_mem_compact ((ξ.2 j).2.1 c.1 c.2)

theorem line_mem {X : ChainPoint L n k} (hX : IsCompactValued X) (ξ : LevelForms L n k) (r : ℝ) (i : Coordinate L n k) :
    expChart (toCoordinates X) (r • toAlgebraValues ξ) i ∈ PeriodicLattice.compactGaugeGroup := by
  rw [← map_smul]; exact chart_mem hX _ i
theorem eventually_isCompactValued_leftChart (hxor : Tower.OrientationDichotomyThroughTop L n k)
    {X : ChainPoint L n k} (hX : IsCompactValued X) (ξ : LevelForms L n k) : ∀ᶠ r in 𝓝 (0 : ℝ),
      IsCompactValued (ofCoordinates (expChart (toCoordinates X) (r • toAlgebraValues ξ))) := by
  refine eventually_isCompactValued hxor hX
    (hasDerivAt_leftChart_line (toCoordinates X) (toAlgebraValues ξ)).continuousAt
    (by simp [expChart_zero]) (Eventually.of_forall (line_mem hX ξ))
section SecondOrderIdentities
theorem tangentTransport_eq {X : ChainPoint L n k} (hX : IsCompactValued X) (ξ : LevelForms L n k)
    {j : ℕ} (hj : j ≤ k) {b : Edge L n k j} (hb : b.IsPositivelyOriented) : tangentTransport X ξ j b =
    Complex.I⁻¹ • (levelFieldDeriv X j b (toAlgebraValues ξ * toCoordinates X) * (levelField X j b)⁻¹) := by
  rw [levelFieldDeriv_eq_tangentTransport hX ξ j hj b hb, mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_of_compact ((hX.2 j hj).1 b (Set.mem_univ _))), mul_one,
    smul_smul, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
variable (hxor : Tower.OrientationDichotomyThroughTop L n k)
variable {X : ChainPoint L n k}
include hxor X
theorem tangentTransport_mem (hX : IsCompactValued X) (ξ : LevelForms L n k) {j : ℕ} (hj : j ≤ k) {b : Edge L n k j}
    (hb : b.IsPositivelyOriented) : tangentTransport X ξ j b ∈ ComplexMatrix2.hermitianTraceless := by
  have hW : levelField X j b ∈ PeriodicLattice.compactGaugeGroup := (hX.2 j hj).1 b (Set.mem_univ _)
  rw [tangentTransport_eq hX ξ hj hb]
  refine RealLinearMaps.inv_I_smul_deriv_mem (m := fun r => levelField
    (ofCoordinates (expChart (toCoordinates X) (r • toAlgebraValues ξ))) j b * (levelField X j b)⁻¹)
    ((hasDerivAt_levelField_line hX hj b (toAlgebraValues ξ)).mul_const _) ?_ ?_
  · simp only [levelField_leftChart_zero hX]; exact Matrix.mul_nonsing_inv _ (isUnit_det_of_compact hW)
  · filter_upwards [eventually_isCompactValued_leftChart hxor hX ξ] with r hr
    exact FibreActionProof.compact_mul_mem ((hr.2 j hj).1 b (Set.mem_univ _)) (FibreActionProof.compact_inv_mem hW)
theorem tangentTransport_mem_edgeFormSpace (hX : IsCompactValued X) (ξ : LevelForms L n k)
    {j : ℕ} (hj : j ≤ k) : tangentTransport X ξ j ∈ edgeFormSpace L n k j := by
  cases j with
  | zero => exact ξ.1.2
  | succ j =>
    have h : j < k := hj
    obtain ⟨f, hf⟩ : ∃ f, tangentTransport X ξ (j + 1) = extendOddly f := by
      simp only [tangentTransport, dif_pos h]; exact ⟨_, rfl⟩
    rw [hf]; refine Tower.extendOddly_edgeForm (hxor _ hj) (f := f) fun b hb => ?_
    rw [← IdentityChartCurves.extendOddly_of_pos f hb, ← hf]; exact tangentTransport_mem hxor hX ξ hj hb
end SecondOrderIdentities
-- Gauge constraints
theorem vertexFunction_apply_mem {j : ℕ} (l : vertexFunctionSpace L n k j) (x : Vertex L n k j) :
    (l : Vertex L n k j → ComplexMatrix2) x ∈ ComplexMatrix2.hermitianTraceless := l.2 x (Set.mem_univ x)
-- Chain Drift
theorem exists_tangentTransport_linear (hxor : Tower.OrientationDichotomyThroughTop L n k) {X : ChainPoint L n k}
    (hX : IsCompactValued X) {j : ℕ} (hj : j ≤ k) : ∃ M : LevelForms L n k →ₗ[ℝ] edgeFormSpace L n k j, ∀ ξ,
    (M ξ : Edge L n k j → ComplexMatrix2) = tangentTransport X ξ j := by
  refine ⟨
    { toFun := fun ξ => ⟨tangentTransport X ξ j, tangentTransport_mem_edgeFormSpace hxor hX ξ hj⟩
      map_add' := fun ξ ξ' => FibreActionProof.edgeForm_ext fun b hb => ?_
      map_smul' := fun r ξ => FibreActionProof.edgeForm_ext fun b hb => ?_ }, fun ξ => rfl⟩
  · change tangentTransport X (ξ + ξ') j b = tangentTransport X ξ j b + tangentTransport X ξ' j b
    rw [tangentTransport_eq hX _ hj hb, tangentTransport_eq hX _ hj hb,
      tangentTransport_eq hX _ hj hb, map_add, add_mul, map_add, add_mul, smul_add]
  · change tangentTransport X (r • ξ) j b = r • tangentTransport X ξ j b
    rw [tangentTransport_eq hX _ hj hb, tangentTransport_eq hX _ hj hb, map_smul,
      smul_mul_assoc, map_smul, smul_mul_assoc, smul_comm]
theorem exists_chainDrift_linear (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) {X : ChainPoint L n k} (hX : IsCompactValued X) :
    ∀ j, j ≤ k → ∃ T : LevelForms L n k →ₗ[ℝ] vertexFunctionSpace L n k j, ∀ ξ,
      (T ξ : Vertex L n k j → ComplexMatrix2) = chainDrift X ξ j := fun j => by
  induction j with
  | zero => intro _; exact ⟨0, fun ξ => rfl⟩
  | succ j ih =>
    intro hj; have h : j < k := hj; obtain ⟨T, hT⟩ := ih h.le
    obtain ⟨M, hM⟩ := exists_tangentTransport_linear (RealLinearMaps.orientationThroughTop hL hn) hX h.le
    letI : NeZero L := ⟨hL.pos.ne'⟩
    obtain ⟨A, hA⟩ := RealLinearMaps.average_linear (hX.2 j h.le)
    obtain ⟨C, hC⟩ := RealLinearMaps.drift_linear hL hn h (hX.2 j h.le); refine ⟨A ∘ₗ T + C ∘ₗ M, fun ξ => ?_⟩
    change (A (T ξ) : Vertex L n k (j + 1) → ComplexMatrix2) + (C (M ξ) : Vertex L n k (j + 1) → ComplexMatrix2) = _
    rw [hA, hC, hT, hM]; rfl
end YangMills.Construction.RunningCouplingSlope.MinimizerDrift
end
