import YangMills.Flow.Coupling.SmoothChainAction
import YangMills.Flow.Towers.CurvesReadInTheChartAtOneProof
import YangMills.Flow.Towers.LinearMapsOnTheRealSpacesProof
import YangMills.Flow.Towers.TheActionOnATowerProof
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.RunningCouplingSlope.ChainActionFibreSmooth
open Filter Tower Matrices
section Levels
variable {L n k : ℕ}
theorem levelField_fibreMove_of_le {k' : ℕ} (X : ChainPoint L n (k' + 1)) (ξ : LevelForms L n (k' + 1)) :
    ∀ j, j ≤ k' → levelField (fibreMove X ξ) j = levelField (expMove ξ X) j := fun j => by
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj; have h : j < k' + 1 := by omega
    rw [levelField_succ _ h, levelField_succ _ h, ih (by omega)]
    congr 1; funext c; simp [fibreMove, show j ≠ k' by omega]
theorem levelField_top_fibreMove {k' : ℕ} {X : ChainPoint L n (k' + 1)} (hX : IsCompactValued X) {ξ : LevelForms L n
    (k' + 1)} (hm : IsCompactValued (expMove ξ X)) : levelField (fibreMove X ξ) (k' + 1) = levelField X (k' + 1) := by
  have h : k' < k' + 1 := Nat.lt_succ_self k'
  have pos (b : Edge L n (k' + 1) (k' + 1)) (hb : b.IsPositivelyOriented) :
      levelField (fibreMove X ξ) (k' + 1) b = levelField X (k' + 1) b := by
    have hu := PeriodicLattice.SingleStepEstimate.det_isUnit_of_mem ((hm.2 (k' + 1) le_rfl).1 b (Set.mem_univ _))
    have hx := PeriodicLattice.SingleStepEstimate.det_isUnit_of_mem ((hX.2 (k' + 1) le_rfl).1 b (Set.mem_univ _))
    rw [TransportLocality.levelField_positive _ h hb, levelField_fibreMove_of_le X ξ k' le_rfl]
    simp only [fibreMove, if_pos trivial]
    rw [mul_assoc, ← TransportLocality.levelField_positive (expMove ξ X) h hb,
      Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hx, mul_assoc, Matrix.nonsing_inv_mul _ hu, mul_one]
  funext b
  if hb : b.IsPositivelyOriented then exact pos b hb else ?neg
  · rw [levelField_succ_of_not_pos _ h hb, levelField_succ_of_not_pos _ h hb,
      pos _ (PeriodicLattice.Bond.opposite_isPositivelyOriented hb)]
end Levels
end YangMills.Construction.RunningCouplingSlope.ChainActionFibreSmooth
namespace YangMills.Construction.RunningCouplingSlope.FibreActionProof
noncomputable section
open Filter Tower Matrices
section ExpChart
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
def expChart (x a : A) : A := NormedSpace.exp a * x
theorem expChart_zero (x : A) : expChart x 0 = x := by simp [expChart]
theorem contDiffAt_normedExp (a : A) : ContDiffAt ℝ 2 (NormedSpace.exp : A → A) a :=
  (NormedSpace.exp_analytic (𝕂 := ℝ) a).contDiffAt
theorem contDiffAt_expChart (x a : A) : ContDiffAt ℝ 2 (expChart x) a := (contDiffAt_normedExp a).mul contDiffAt_const
end ExpChart
section Quaternions
theorem compact_mul_mem {g h : ComplexMatrix2} (hg : g ∈ PeriodicLattice.compactGaugeGroup)
    (hh : h ∈ PeriodicLattice.compactGaugeGroup) :
    g * h ∈ PeriodicLattice.compactGaugeGroup := ComplexMatrix2.specialUnitary.mul_mem hg hh
theorem compact_inv_mem {g : ComplexMatrix2} (hg : g ∈ PeriodicLattice.compactGaugeGroup) :
    g⁻¹ ∈ PeriodicLattice.compactGaugeGroup := PeriodicLattice.BlockAverageContinuity.inv_mem_compactGaugeGroup hg
theorem det_eq_one_of_compact {g : ComplexMatrix2} (hg : g ∈ PeriodicLattice.compactGaugeGroup) :
    g.det = 1 := PeriodicLattice.TransposeFormulas.det_eq_one_of_compact hg
theorem isUnit_det_of_compact {g : ComplexMatrix2} (hg : g ∈ PeriodicLattice.compactGaugeGroup) :
    IsUnit g.det := PeriodicLattice.SingleStepEstimate.det_isUnit_of_mem hg
end Quaternions
theorem fieldOfPositiveValues_mem_fieldSpace {L n k j : ℕ} {w : PositiveEdge L n k j → ComplexMatrix2}
    (hw : ∀ c, w c ∈ PeriodicLattice.compactGaugeGroup) (hx : Tower.OrientationDichotomyAtLevel L n k j) :
    fieldOfPositiveValues w ∈ fieldSpace L n k j := by
  exact fieldOfPositiveValues_mem_of_inv hx hw (fun c => compact_inv_mem (hw c))
    (fun c => Matrix.nonsing_inv_nonsing_inv _ (isUnit_det_of_compact (hw c)))
-- Curves
theorem matExp_I_smul_mem_compact {A : ComplexMatrix2} (hA : A ∈ ComplexMatrix2.hermitianTraceless) :
    ComplexMatrix2.matExp (Complex.I • A) ∈ PeriodicLattice.compactGaugeGroup := PeriodicLattice.TwistedTransport.matExp_mem_compactGaugeGroup hA
theorem normedExp_pi_apply {ι : Type*} [Fintype ι] (x : ι → ComplexMatrix2) (i : ι) :
    NormedSpace.exp x i = ComplexMatrix2.matExp (x i) := by
  letI : NormedAlgebra ℚ ComplexMatrix2 := NormedAlgebra.restrictScalars ℚ ℝ ComplexMatrix2
  exact congrFun (Pi.exp_def x) i
section Coordinates
variable {L n k : ℕ}
abbrev Coordinate (L n k : ℕ) : Type := PositiveEdge L n k 0 ⊕ (Σ i : Fin k, PositiveEdge L n k (i + 1))
instance [NeZero L] : Fintype (Coordinate L n k) := Fintype.ofFinite _
def ofCoordinates (w : Coordinate L n k → ComplexMatrix2) : ChainPoint L n k :=
  ⟨fieldOfPositiveValues fun b => w (Sum.inl b), fun i c => w (Sum.inr ⟨i, c⟩)⟩
def toCoordinates (X : ChainPoint L n k) : Coordinate L n k → ComplexMatrix2 :=
  Sum.elim (fun b => X.fine b.1) fun p => X.noise p.1 p.2
theorem ofCoordinates_toCoordinates {X : ChainPoint L n k} (hX : X.fine ∈ fieldSpace L n k 0) :
    ofCoordinates (toCoordinates X) = X := by
  obtain ⟨U, N⟩ := X; simp only [ofCoordinates, toCoordinates, Sum.elim_inl, Sum.elim_inr]
  congr 1; exact Tower.fieldOfPositiveValues_recover fun b => hX.2 b (Set.mem_univ _)
variable [NeZero L]
theorem smooth_coordinates {X : ChainPoint L n k} (hX : IsCompactValued X) (r : WithTop ℕ∞) :
    SmoothChain.SmoothAt ofCoordinates r (toCoordinates X) := by
  have hc (ι : Coordinate L n k) : ContDiffAt ℝ r (fun w : Coordinate L n k → ComplexMatrix2 => w ι)
    (toCoordinates X) := (contDiff_apply ℝ (fun _ => ComplexMatrix2) ι).contDiffAt
  have hf : X.fine ∈ fieldSpace L n k 0 := hX.2 0 (Nat.zero_le _)
  refine ⟨fun b => ?_, fun i c => hc (.inr ⟨i,c⟩), by rwa [ofCoordinates_toCoordinates hf]⟩
  by_cases h : b.IsPositivelyOriented
  · simp only [ofCoordinates, MeanStableFields.fieldOfPositiveValues_of_pos _ h]; exact hc _
  · simp only [ofCoordinates, ChainActionFibreSmooth.fieldOfPositiveValues_of_not_pos _ h]
    exact SmoothChain.contDiffAt_matInv (hc _) (isUnit_det_of_mem_fieldSpace hf b.opposite)
-- Tangents
def toAlgebraValues : LevelForms L n k →ₗ[ℝ] (Coordinate L n k → ComplexMatrix2) where
  toFun ξ := Sum.elim (fun b => Complex.I • (ξ.1 : Edge L n k 0 → ComplexMatrix2) b.1) fun p =>
    Complex.I • (ξ.2 p.1 : Edge L n k (p.1 + 1) → ComplexMatrix2) p.2.1
  map_add' ξ ξ' := funext fun ι => by
    rcases ι with b | p <;> simp [smul_add]
  map_smul' r ξ := funext fun ι => by
    rcases ι with b | p
    · exact smul_comm Complex.I r ((ξ.1 : Edge L n k 0 → ComplexMatrix2) b.1)
    · exact smul_comm Complex.I r ((ξ.2 p.1 : Edge L n k (p.1 + 1) → ComplexMatrix2) p.2.1)
theorem expChart_apply (x a : Coordinate L n k → ComplexMatrix2) (ι : Coordinate L n k) :
    expChart x a ι = ComplexMatrix2.matExp (a ι) * x ι := by simp only [expChart, Pi.mul_apply, normedExp_pi_apply]
theorem ofCoordinates_expChart {X : ChainPoint L n k} (ξ : LevelForms L n k) :
    ofCoordinates (expChart (toCoordinates X) (toAlgebraValues ξ)) = expMove ξ X := by
  simp only [ofCoordinates, expMove]; congr 1
  · simp only [expChart_apply]; exact RealLinearMaps.fieldOfPositiveValues_exp_mul X.fine ξ.1
  · funext i c; rw [expChart_apply]; rfl
-- Compact Points
theorem isCompactValued_of_meanRadius_ne_zero (hxor : Tower.OrientationDichotomyThroughTop L n k)
    {X' : ChainPoint L n k} (hb : X'.fine ∈ fieldSpace L n k 0)
    (hn : ∀ i c, X'.noise i c ∈ PeriodicLattice.compactGaugeGroup) (hl : ∀ (i : Fin k)
    (c : PositiveEdge L n k (i + 1)), meanRadius (levelField X' i) c.1 ≠ 0) : IsCompactValued X' := by
  refine ⟨hn, fun j => ?_⟩
  induction j with
  | zero => intro _; exact hb
  | succ j ih =>
    intro hj; have h : j < k := hj; have hr := ih h.le
    refine (ChainActionFibreSmooth.levelField_succ X' h).symm ▸ fieldOfPositiveValues_mem_fieldSpace (fun c => compact_mul_mem (hn _ _) ?_) (hxor _ hj)
    exact ComplexMatrix2.normalize_quaternionMatrix_mem_specialUnitary
      (QuaternionicContourMeans.contourMean_mem_quaternionMatrices (fun b' => hr.1 b' (Set.mem_univ _)) c.1)
      (SharedProofs.det_contourMean_ne_zero (hl ⟨j, h⟩ c))
theorem toCoordinates_mem_compact {X : ChainPoint L n k} (hX : IsCompactValued X) (ι : Coordinate L n k) :
    toCoordinates X ι ∈ PeriodicLattice.compactGaugeGroup := by
  rcases ι with b | p
  · exact (hX.2 0 (Nat.zero_le _)).1 b.1 (Set.mem_univ _)
  · exact hX.1 _ _
theorem restrictVertexFunction_extendByZero (g : Vertex L n k k → ComplexMatrix2) :
    restrictVertexFunction k (_root_.YangMills.Construction.Tower.extendByZero g) = g := funext fun y => by
  simp only [restrictVertexFunction, PeriodicLattice.restrictGaugeMap, _root_.YangMills.Construction.Tower.extendByZero]
  have hc := SharedProofs.coe_toSublattice (NeZero.pos L) (PeriodicLattice.levelDepth_antitone k (Nat.zero_le k)) y
  have hex : ∃ y' : Vertex L n k k, (y' : PeriodicLattice.FourTorus L n) =
      (y.toSublattice (PeriodicLattice.levelDepth k 0) : Vertex L n k 0) := ⟨y, hc.symm⟩
  rw [dif_pos hex]; congr 1; exact Subtype.ext (hex.choose_spec.trans hc)
end Coordinates
section GaugeTransport
variable {L n k : ℕ}
private theorem fieldOfPositiveValues_gauge {j : ℕ} {g : Vertex L n k j → ComplexMatrix2}
    (hg : ∀ x, IsUnit (g x).det) (w : PositiveEdge L n k j → ComplexMatrix2) :
    fieldOfPositiveValues (fun c : PositiveEdge L n k j => g c.1.source * w c * (g c.1.target)⁻¹) =
      PeriodicLattice.gaugeTransform g (fieldOfPositiveValues w) := funext fun b => by
  show _ = g b.source * fieldOfPositiveValues w b * (g b.target)⁻¹
  by_cases hb : b.IsPositivelyOriented
  · simp only [fieldOfPositiveValues, dif_pos hb]
  · simp only [fieldOfPositiveValues, dif_neg hb, dif_pos (PeriodicLattice.Bond.opposite_isPositivelyOriented hb)]
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (hg _), mul_assoc]; rfl
variable (hC : ContourMeanGaugeCovariant) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
include hC hL hn
theorem levelField_gaugeTransformPoint (X : ChainPoint L n k)
    {v : Vertex L n k 0 → ComplexMatrix2} (hv : ∀ x, (v x).det = 1) : ∀ j ≤ k, levelField (gaugeTransformPoint v X) j =
      PeriodicLattice.gaugeTransform (restrictVertexFunction j v) (levelField X j) := by
  haveI : NeZero L := ⟨hL.pos.ne'⟩
  have hu (x) : IsUnit (v x).det := by simp [hv]
  intro j
  induction j with
  | zero =>
    intro _
    change PeriodicLattice.gaugeTransform v X.fine = PeriodicLattice.gaugeTransform (restrictVertexFunction 0 v) X.fine
    rw [GaugeCovarianceProof.restrictVertexFunction_zero hL.pos]
  | succ j ih =>
    intro hj; have h : j < k := hj
    rw [ChainActionFibreSmooth.levelField_succ _ h, ChainActionFibreSmooth.levelField_succ _ h,
      ih h.le, ← fieldOfPositiveValues_gauge (g := restrictVertexFunction (j + 1) v) (fun x => hu _)]
    apply congrArg fieldOfPositiveValues; funext c
    have hs (y : Vertex L n k (j+1)) : restrictVertexFunction j v (y.toSublattice (PeriodicLattice.levelDepth k j)) =
      restrictVertexFunction (j+1) v y := congrFun (GaugeCovarianceProof.restrictVertexFunction_succ hL.pos j v) y
    rw [(hC L hL n k j hn h (levelField X j) (restrictVertexFunction j v) (fun _ => hv _) c.1 c.2).2, hs, hs]
    let g := restrictVertexFunction (j + 1) v c.1.source
    change g * X.noise ⟨j, h⟩ c * g⁻¹ * (g * normalizedMean (levelField X j) c.1 *
        (restrictVertexFunction (j + 1) v c.1.target)⁻¹) =
      g * (X.noise ⟨j, h⟩ c * normalizedMean (levelField X j) c.1) * (restrictVertexFunction (j + 1) v c.1.target)⁻¹
    simp only [mul_assoc, Matrix.nonsing_inv_mul_cancel_left g _ (hu _)]

theorem meanRadius_gaugeTransformPoint (X : ChainPoint L n k)
    {v : Vertex L n k 0 → ComplexMatrix2} (hv : ∀ x, (v x).det = 1) (i : Fin k) (c : PositiveEdge L n k (i + 1)) :
    meanRadius (levelField (gaugeTransformPoint v X) i) c.1 = meanRadius (levelField X i) c.1 := by
  rw [levelField_gaugeTransformPoint hC hL hn X hv i i.2.le]
  exact (hC L hL n k i hn i.2 _ (restrictVertexFunction i v) (fun _ => hv _) c.1 c.2).1

theorem chainAction_gaugeTransformPoint (hg : Tower.ActionFacts.Statement)
    (a : ℝ) {X : ChainPoint L n k} (hX : X.fine ∈ fieldSpace L n k 0) {v : Vertex L n k 0 → ComplexMatrix2}
    (hv : v ∈ gaugeGroupAt L n k 0) : chainAction a (gaugeTransformPoint v X) = chainAction a X := by
  have hp : plaquetteAction L n k (gaugeTransformPoint v X).fine = plaquetteAction L n k X.fine :=
    hg L k n hL hn X.fine hX v hv
  unfold chainAction; rw [hp]
  apply congrArg (fun z : ℝ => plaquetteAction L n k X.fine + a * z)
  refine Finset.sum_congr rfl fun i _ => finsum_congr fun c => ?_
  rw [meanRadius_gaugeTransformPoint hC hL hn X (v := v) (fun x => det_eq_one_of_compact (hv x)) i c]
  apply congrArg (fun z : ℝ => (meanRadius (levelField X i) c.1).re * z)
  let g := restrictVertexFunction (i + 1) v c.1.source
  change traceDefect (g * X.noise i c * g⁻¹) = traceDefect (X.noise i c)
  simp only [traceDefect, ComplexMatrix2.halfTrace, ComplexMatrix2.fullTrace]
  have hinv : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul _ (isUnit_det_of_compact (hv _))
  rw [Matrix.trace_mul_comm, ← mul_assoc, hinv, one_mul]
end GaugeTransport
variable {L n k j : ℕ} in
theorem edgeForm_ext {A B : edgeFormSpace L n k j} (h : ∀ b : Edge L n k j, b.IsPositivelyOriented →
      (A : Edge L n k j → ComplexMatrix2) b = (B : Edge L n k j → ComplexMatrix2) b) :
    A = B := Subtype.ext (SharedProofs.eq_of_eq_on_positive A.2.2 B.2.2 h)
end
end YangMills.Construction.RunningCouplingSlope.FibreActionProof
