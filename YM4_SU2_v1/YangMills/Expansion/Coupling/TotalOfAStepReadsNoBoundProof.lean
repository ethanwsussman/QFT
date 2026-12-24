import YangMills.Response.Frames.OneLeastChart
import YangMills.Expansion.Coupling.TotalOfAStepReadsNoBound
import YangMills.Expansion.Coupling.FunctionOfTheWholeChain
open scoped Topology Quaternion
namespace YangMills.Construction.RunningCouplingSlope
section
open Filter YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.TorusFields YangMills.Construction.ReferenceDensity
open YangMills.Construction.SlopeCoefficient
namespace CutoffIndependence
variable {F : BlockFrame}
theorem _root_.YangMills.SharedProofs.minimizerCoords_zero (a ρ : ℝ) (V : F.GaugeField F.top) :
    coordsAboveFrame true a ρ 0 V 0 = minimizingCoordinates a (finiteCells F) V ρ := by
  have hzero (x i) : stepCoordinates (0 : StepVariable (finiteCells F)) x i = 0 :=
    (stepCoordinateMap (finiteCells F) x i).map_zero
  funext x i; simp [coordsAboveFrame, ColdStepAtMirrorFrames.stepFrame, minimizingBondCoordinate, hzero]
theorem _root_.YangMills.SharedProofs.fieldAboveFrame_zero (a ρ : ℝ) (V : F.GaugeField F.top) :
    fieldAboveFrame true a ρ 0 V 0 = chartedField (minimizingCoordinates a (finiteCells F) V ρ) V := by
  rw [fieldAboveFrame, SharedProofs.minimizerCoords_zero]
private theorem stepLogAmplitude_congr {a ρ ρ' : ℝ} {V : F.GaugeField F.top}
    (h : minimizingCoordinates a (finiteCells F) V ρ = minimizingCoordinates a (finiteCells F) V ρ') :
    stepLogAmplitude a ρ V = stepLogAmplitude a ρ' V := by
  have e : coordsAboveFrame true a ρ 0 V = coordsAboveFrame true a ρ' 0 V := funext fun η => funext fun x => funext fun i => by
    simp only [coordsAboveFrame, ColdStepAtMirrorFrames.stepFrame, if_true, minimizingBondCoordinate, h]
  have hE : chartedEnergyAtMinimizer a ρ V = chartedEnergyAtMinimizer a ρ' V :=
    funext fun η => congrArg (fun u => chartedEnergy a u V) (congrFun e η)
  have hh : chartedHessian a ρ V 0 = chartedHessian a ρ' V 0 := by unfold chartedHessian; rw [hE]
  simp only [stepLogAmplitude, hh, fieldAboveFrame, e]
end CutoffIndependence
namespace MinimizersFormOneGaugeOrbit
variable {F : BlockFrame}
theorem excess_nonneg {a : ℝ} (ha : 0 < a) (U : F.GaugeField F.depth) (V : F.GaugeField F.top) :
    0 ≤ excessEnergy a U V := by
  rw [excessEnergy, sub_nonneg]
  refine ciInf_le (f := fun W => blockEnergy a (finiteCells F) F.depth W V) ⟨0, ?_⟩ U
  rintro _ ⟨W, rfl⟩
  exact add_nonneg (BlockAverages.MinimalChain.minimalAction_nonneg a ha.le _ _ W)
    (mul_nonneg ha.le (Finset.sum_nonneg fun c _ => BlockAverages.MinimalChain.blockFit_nonneg _ _ _))
theorem step_excess_zero {a ρ : ℝ} {V : F.GaugeField F.top} (h : ∃ w, IsMinimizingChart a (finiteCells F) V ρ w) :
    excessEnergy a (stepMinimizer a ρ V) V = 0 := by
  have hw : IsMinimizingChart a (finiteCells F) V ρ (minimizingCoordinates a (finiteCells F) V ρ) := by
    simpa only [minimizingCoordinates, dif_pos h] using h.choose_spec
  rw [stepMinimizer, SharedProofs.fieldAboveFrame_zero, excessEnergy, sub_eq_zero]
  exact (ciInf_eq_of_forall_ge_of_forall_gt_exists_lt hw.2.2 (fun _ hw => ⟨_, hw⟩)).symm
end MinimizersFormOneGaugeOrbit
open CutoffIndependence in
theorem stepGaugeTotal_independent_of_cutoff
    (hN : RunningCouplingSlope.MinimizerNearTrivialField) : StepGaugeTotalIndependentOfCutoff := by
  intro a ha L hL inst t ρ ρ' h0 h1 h0' h1'
  filter_upwards [eventually_ge_atTop (2 * L)] with n hn
  have key : ∀ᶠ V in 𝓝 (trivialField n), minimizingCoordinates a (finiteCells (torusFrame L t n))
    (readAtLevel (torusFrame L t n) (torusFrame L t n).top V) ρ = minimizingCoordinates a
    (finiteCells (torusFrame L t n)) (readAtLevel (torusFrame L t n) (torusFrame L t n).top V) ρ' := by
    filter_upwards [(hN a ha L hL t n ρ hn h0 h1).2, (hN a ha L hL t n ρ' hn h0' h1').2] with V hV hV'
    exact hV.2.1.trans hV'.2.1.symm
  filter_upwards [key] with V hV
  unfold stepGaugeTotal; rw [stepLogAmplitude_congr hV, stepLogAmplitude_congr key.self_of_nhds]
end

noncomputable section
open Tower BlockAverages ColdStepAtMirrorFrames TorusLumps
variable {L n k : ℕ}

def finalNoise : LevelForms L n (k + 1) →ₗ[ℝ] Tower.edgeFormSpace L n (k + 1) (k + 1) := (LinearMap.proj
    (Fin.last k) : ((i : Fin (k + 1)) → Tower.edgeFormSpace L n (k + 1) (i + 1)) →ₗ[ℝ] _) ∘ₗ LinearMap.snd ℝ _ _
def SlotCoordsIsometry : Prop := ∀ L : ℕ, Conventions.IsAdmissibleBlockingFactor L → ∀ k n : ℕ, 0 < n →
    LevelFormsEuclidean L n (k + 1) ∧ Tower.EdgeFormsEuclidean L n (k + 1) (k + 1) ∧
    ∃ (p : LevelForms L n (k + 1) →ₗ[ℝ] EuclideanSpace ℝ (ChainCoord L n (k + 1)))
      (s : EuclideanSpace ℝ (ChainCoord L n (k + 1)) →ₗ[ℝ] LevelForms L n (k + 1))
      (i : Tower.edgeFormSpace L n (k + 1) (k + 1) →ₗ[ℝ] LevelForms L n (k + 1)),
      (∀ ξ, WithLp.ofLp (p ξ) = slotCoords ξ) ∧ (∀ ξ ξ', levelPairing (formValues ξ) (formValues ξ') =
        dotProduct (WithLp.ofLp (p ξ)) (WithLp.ofLp (p ξ')) +
          (Tower.edgeFormPairing ((finalNoise ξ : Tower.edgeFormSpace L n (k + 1) (k + 1)) : Tower.Edge L n (k + 1) (k + 1) → Matrices.ComplexMatrix2)
            ((finalNoise ξ' : Tower.edgeFormSpace L n (k + 1) (k + 1)) : Tower.Edge L n (k + 1) (k + 1) → Matrices.ComplexMatrix2)).re) ∧
      p ∘ₗ s = LinearMap.id ∧ finalNoise ∘ₗ s = 0 ∧ p ∘ₗ i = 0 ∧ finalNoise ∘ₗ i = LinearMap.id
end
open BlockAverages ColdStepAtMirrorFrames Conventions
def ChainActionIsSumOfExcesses : Prop := ∀ a : ℝ, 0 < a → ∀ L : ℕ, IsAdmissibleBlockingFactor L → ∀ k n : ℕ, 0 < n →
    ∀ (X : ChainPoint L n (k + 1)), IsCompactValued X →
      ∀ (Z : (j : Fin (k + 1)) → (frameAtStep L n (k + 1) j).GaugeField (frameAtStep L n (k + 1) j).depth)
        (Z' : (j : Fin (k + 1)) → (frameAtStep L n (k + 1) j).GaugeField (frameAtStep L n (k + 1) j).top),
        (∀ (j : Fin (k + 1)) (b : (frameAtStep L n (k + 1) j).Site (frameAtStep L n (k + 1) j).depth × Fin 4),
          levelField X j (edgeOfCoords j b) = SoftAverages.quaternionToMatrix ((Z j b.1 b.2 : UnitQuaternion) : ℍ[ℝ])) →
        (∀ (j : Fin (k + 1)) (b : (frameAtStep L n (k + 1) j).Site (frameAtStep L n (k + 1) j).top × Fin 4),
          levelField X (j + 1) (edgeOfCoords (j + 1) b) =
            SoftAverages.quaternionToMatrix ((Z' j b.1 b.2 : UnitQuaternion) : ℍ[ℝ])) →
        chainAction a X = minimalAction a (finiteCells (frameAtStep L n (k + 1) (Fin.last k)))
              (frameAtStep L n (k + 1) (Fin.last k)).top (Z' (Fin.last k)) +
            ∑ j : Fin (k + 1), excessEnergy a (Z j) (Z' j)
end YangMills.Construction.RunningCouplingSlope
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace YangMills.Construction.RunningCouplingSlope
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Filter
open Tower BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps ReferenceDensity
  LinearConstraint GaussianConstraint SlopeCoefficient Conventions
namespace ChainLogWeightSteps
section BlockDiagonal
variable {J : Type} [Fintype J] [DecidableEq J] {ι : J → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
theorem mulVec_blockDiagonal'_apply (M : ∀ j, Matrix (ι j) (ι j) ℝ) (u : (Σ j, ι j) → ℝ) (j : J) (i : ι j) :
    Matrix.mulVec (Matrix.blockDiagonal' M) u ⟨j, i⟩ = Matrix.mulVec (M j) (fun i' => u ⟨j, i'⟩) i := by
  simp only [dotProduct, Matrix.mulVec]; rw [Fintype.sum_sigma, Fintype.sum_eq_single j]
  · exact Finset.sum_congr rfl fun i' _ => by rw [Matrix.blockDiagonal'_apply_eq]
  · refine @fun j' hj' => Finset.sum_eq_zero fun i' _ => ?_
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hj'), zero_mul]
theorem dotProduct_mulVec_blockDiagonal' (M : ∀ j, Matrix (ι j) (ι j) ℝ) (u : (Σ j, ι j) → ℝ) :
    dotProduct u (Matrix.mulVec (Matrix.blockDiagonal' M) u) =
      ∑ j, dotProduct (fun i => u ⟨j, i⟩) (Matrix.mulVec (M j) fun i => u ⟨j, i⟩) := by
  unfold dotProduct; rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    congrArg (u ⟨j, i⟩ * ·) (mulVec_blockDiagonal'_apply M u j i)
theorem det_blockDiagonal'_eq_prod [LinearOrder J] (M : ∀ j, Matrix (ι j) (ι j) ℝ) :
    (Matrix.blockDiagonal' M).det = ∏ j, (M j).det := by
  rw [(Matrix.blockTriangular_blockDiagonal' M).det_fintype]; refine Finset.prod_congr rfl fun j _ => ?_
  suffices e : (Matrix.blockDiagonal' M).toSquareBlock Sigma.fst j =
      (M j).submatrix (Equiv.sigmaSubtype j) (Equiv.sigmaSubtype j) by rw [e, Matrix.det_submatrix_equiv_self]
  · ext ⟨⟨j₁, i⟩, h⟩ ⟨⟨j₂, i'⟩, h'⟩
    obtain rfl : j₁ = j := h; obtain rfl : j₂ = j₁ := h'
    simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.blockDiagonal'_apply_eq]
end BlockDiagonal
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem dotProduct_mulVec_fromBlocks_one (H : Matrix α α ℝ) (w : α ⊕ β → ℝ) :
    dotProduct w (Matrix.mulVec (Matrix.fromBlocks H 0 0 (1 : Matrix β β ℝ)) w) =
      dotProduct (fun i => w (Sum.inl i)) (Matrix.mulVec H fun i => w (Sum.inl i)) + ∑ i, w (Sum.inr i) ^ 2 := by
  rw [Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.one_mulVec, dotProduct,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_def, sq]
variable {L n k : ℕ}
noncomputable def blockHessian (a ρ : ℝ) (L n k : ℕ) (V : TorusField (2 * L ^ n)) :
    Matrix (ChainCoord L n k) (ChainCoord L n k) ℝ := open Classical in Matrix.blockDiagonal' fun j : Fin k =>
    Matrix.fromBlocks (chartHessianAtStep a ρ L n k j V) 0 0 (1 : Matrix _ _ ℝ)
theorem det_blockHessian (a ρ : ℝ) (L n k : ℕ) (V : TorusField (2 * L ^ n)) :
    open Classical in (blockHessian a ρ L n k V).det = ∏ j : Fin k, (chartHessianAtStep a ρ L n k j V).det := by
  classical
  unfold blockHessian
  refine Eq.trans (det_blockDiagonal'_eq_prod _) (Finset.prod_congr rfl fun j _ => ?_)
  have e := Matrix.det_fromBlocks_zero₂₁ (chartHessianAtStep a ρ L n k j V) 0
    (1 : Matrix (TreeCoord (frameAtStep L n k j)) (TreeCoord (frameAtStep L n k j)) ℝ)
  rw [Matrix.det_one, mul_one] at e
  convert e
end ChainLogWeightSteps
end YangMills.Construction.RunningCouplingSlope

namespace YangMills.Construction.RunningCouplingSlope.FibreHessianSteps
open Filter
noncomputable section
open scoped Classical
variable {L n k : ℕ}
open FrameEdges

def imagQuat (c : Fin 3 → ℝ) : ℍ[ℝ] := ⟨0, c 0, c 1, c 2⟩
theorem I_smul_eq_quaternionToMatrix {B : Matrices.ComplexMatrix2}
    (hB : B ∈ Matrices.ComplexMatrix2.hermitianTraceless) :
    Complex.I • B = SoftAverages.quaternionToMatrix (imagQuat (suTwoComponents B)) := by
  obtain ⟨h1, h2⟩ := hB
  have e00 : (B 0 0).im = 0 := by
    have := congrFun (congrFun h1 0) 0
    simp only [Matrix.conjTranspose_apply, RCLike.star_def] at this; exact Complex.conj_eq_iff_im.mp this.symm
  have e10 : B 1 0 = star (B 0 1) := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h1 1) 0
  have e11 : B 1 1 = -B 0 0 := by
    simp only [Matrices.ComplexMatrix2.fullTrace, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at h2
    linear_combination h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SoftAverages.quaternionToMatrix, imagQuat, suTwoComponents, e10, e11] <;>
    apply Complex.ext <;> simp [e00]
private theorem suTwoComponents_I_inv_smul (w : ℍ[ℝ]) :
    suTwoComponents (Complex.I⁻¹ • SoftAverages.quaternionToMatrix w) = imaginaryComponents w := funext fun i => by
  fin_cases i <;> simp [suTwoComponents, imaginaryComponents, SoftAverages.quaternionToMatrix]
theorem _root_.YangMills.DeltaSharedProofs.quaternionToMatrix_inv (g : BlockAverages.UnitQuaternion) :
    (SoftAverages.quaternionToMatrix (g : ℍ[ℝ]))⁻¹ =
      SoftAverages.quaternionToMatrix ((g⁻¹ : BlockAverages.UnitQuaternion) : ℍ[ℝ]) := Matrix.inv_eq_right_inv (by
  rw [← SoftAverages.quaternionToMatrix_mul]
  have : (g : ℍ[ℝ]) * ((g⁻¹ : BlockAverages.UnitQuaternion) : ℍ[ℝ]) = 1 := by rw [← Submonoid.coe_mul]; simp
  rw [this, SoftAverages.quaternionToMatrix_one])
private theorem suTwoComponents_conj_sub (w : BlockAverages.UnitQuaternion) {B₁ B₂ : Matrices.ComplexMatrix2}
    (h₁ : B₁ ∈ Matrices.ComplexMatrix2.hermitianTraceless) (h₂ : B₂ ∈ Matrices.ComplexMatrix2.hermitianTraceless) :
    suTwoComponents (Matrices.ComplexMatrix2.conjugateBy (SoftAverages.quaternionToMatrix (w : ℍ[ℝ])) B₁ - B₂) =
      imaginaryComponents ((w : ℍ[ℝ]) * imagQuat (suTwoComponents B₁) *
        ((w⁻¹ : BlockAverages.UnitQuaternion) : ℍ[ℝ]) - imagQuat (suTwoComponents B₂)) := by
  rw [← suTwoComponents_I_inv_smul]; congr 1
  have hsub (u v : ℍ[ℝ]) : SoftAverages.quaternionToMatrix (u - v) = SoftAverages.quaternionToMatrix u -
    SoftAverages.quaternionToMatrix v := map_sub SoftAverages.quaternionToMatrixRingHom u v
  rw [hsub, SoftAverages.quaternionToMatrix_mul, SoftAverages.quaternionToMatrix_mul,
    ← I_smul_eq_quaternionToMatrix h₁, ← I_smul_eq_quaternionToMatrix h₂,
    ← DeltaSharedProofs.quaternionToMatrix_inv, Matrices.ComplexMatrix2.conjugateBy, smul_sub, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, smul_smul, inv_mul_cancel₀ Complex.I_ne_zero, one_smul, one_smul]
open MinimizersFormOneGaugeOrbit (torusSideBelow_eq)
theorem _root_.YangMills.SharedProofs.period_depth (L n K j : ℕ) (hj : j < K) (i : Fin 4) :
    (frameAtStep L n K j).period (frameAtStep L n K j).depth i = 2 * L ^ (n + (K - j)) := by
  have e : K - j = (K - (j + 1)) + 1 := by omega
  simp only [BlockAverages.BlockFrame.period, frameAtStep, TorusFields.torusFrame, sideAtStep,
    BlockAverages.BlockFrame.top]
  rw [torusSideBelow_eq, e, Nat.add_sub_cancel_left, pow_one, ← add_assoc, pow_succ, pow_add]; ring
private theorem extent_pos {L n K j : ℕ} (hL : 0 < L) (i : Fin 4) : 0 < (frameAtStep L n K j).extent i := by
  simp only [frameAtStep, TorusFields.torusFrame, sideAtStep]
  exact lt_of_lt_of_eq (by positivity) (torusSideBelow_eq _ _ _).symm
section Coordinates
open BlockAverages ColdStepAtMirrorFrames Tower Conventions
theorem mem_innerBonds_all {F : BlockFrame} (hodd : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i)
    {j : ℕ} (b : F.Site j × Fin 4) : b ∈ innerBonds (finiteCells F) j := by
  have cov (x : F.Site j) : x ∈ sitesOfCells (finiteCells F) j :=
    mem_sitesOfCells_of_all_cells hodd (FrameTorusAction.mem_finiteCells F hs) x
  simp [innerBonds, cov]
private def coordPair (F : BlockFrame) : LevelCoord F → (F.Site F.depth × Fin 4) × Fin 3
  | .inl i => (i.1.1, i.2)
  | .inr i => (i.1.1, i.2)
private theorem coordPair_bijective {F : BlockFrame} (hodd : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) :
    Function.Bijective (coordPair F) := by
  refine ⟨?_, fun ⟨b, c⟩ => ?_⟩
  · rintro (a | a) (b | b) h
    · simp only [coordPair, Prod.mk.injEq] at h; exact congrArg Sum.inl (Prod.ext (Subtype.ext h.1) h.2)
    · simp only [coordPair, Prod.mk.injEq] at h
      exact absurd (h.1 ▸ ((Finset.mem_filter.mp b.1.2).2)) ((Finset.mem_filter.mp a.1.2).2)
    · simp only [coordPair, Prod.mk.injEq] at h
      exact absurd (h.1 ▸ ((Finset.mem_filter.mp a.1.2).2)) ((Finset.mem_filter.mp b.1.2).2)
    · simp only [coordPair, Prod.mk.injEq] at h; exact congrArg Sum.inr (Prod.ext (Subtype.ext h.1) h.2)
  · by_cases hb : IsAxialTreeBond b
    · exact ⟨.inr (⟨b, Finset.mem_filter.mpr ⟨mem_innerBonds_all hodd hs b, hb⟩⟩, c), rfl⟩
    · exact ⟨.inl (⟨b, Finset.mem_filter.mpr ⟨mem_innerBonds_all hodd hs b, hb⟩⟩, c), rfl⟩
def levelEquiv (hL : IsAdmissibleBlockingFactor L) (hn : 0 < n) {K : ℕ} (j : Fin K) :
    LevelCoord (frameAtStep L n K j) ≃ PositiveEdge L n K j × Fin 3 :=
  let e := FrameEdges.positiveEdgeEquiv hL hn j.2.le (SharedProofs.period_depth L n K j j.2)
  (Equiv.ofBijective _ (coordPair_bijective (F := frameAtStep L n K j) hL.1
    (fun i => extent_pos hL.pos i))).trans (e.prodCongr (Equiv.refl _))
theorem exists_levelCoord (hL : IsAdmissibleBlockingFactor L) (hn : 0 < n) {K : ℕ} (j : Fin K)
    (c : PositiveEdge L n K j) (d : Fin 3) : ∃ e : LevelCoord (frameAtStep L n K j), ∀ B : Edge L n K j →
    Matrices.ComplexMatrix2, levelCoords j B e = suTwoComponents (B c.1) d := by
  obtain ⟨e, he⟩ := (levelEquiv hL hn j).surjective (c, d); refine ⟨e, fun B => ?_⟩
  let v (b : PositiveEdge L n K j × Fin 3) := suTwoComponents (B b.1.1) b.2
  exact (show levelCoords j B e = v (levelEquiv hL hn j e) by cases e <;> rfl).trans (congrArg v he)
end Coordinates
def vertexValue {K j : ℕ} {F : BlockAverages.BlockFrame} {l : ℕ}
    (g : Tower.Vertex L n K j → Matrices.ComplexMatrix2) : F.Site l → BlockAverages.imaginaryQuaternions :=
  fun x => ColdStepAtMirrorFrames.toImaginary (WithLp.toLp 2
    (suTwoComponents (g (coordSite (PeriodicLattice.levelDepth K j) (BlockAverages.siteCoords x)))))
theorem covDiff_components (hL : 0 < L) {K j : ℕ} (hj : j < K) {U : Tower.Edge L n K j → Matrices.ComplexMatrix2}
    {g : Tower.Vertex L n K j → Matrices.ComplexMatrix2} (hg : g ∈ Tower.vertexFunctionSpace L n K j)
    {w : (frameAtStep L n K j).GaugeField (frameAtStep L n K j).depth} (hw : ∀ b, U (edgeOfCoords j b) =
      SoftAverages.quaternionToMatrix ((w b.1 b.2 : BlockAverages.UnitQuaternion) : ℍ[ℝ]))
    (b : (frameAtStep L n K j).Site (frameAtStep L n K j).depth × Fin 4) :
    suTwoComponents (Tower.covDiff U g (edgeOfCoords j b)) =
      imaginaryComponents (covariantDifference w (vertexValue g) b) := by
  obtain ⟨x, i⟩ := b; simp only [Tower.covDiff, Tower.extendOddly, if_pos (FrameEdges.positive L n K j (x,i))]
  have ht : (edgeOfCoords (L := L) (n := n) (k := K) j (x, i)).target =
      liftSite (L := L) (n := n) (K := K) j (x + BlockAverages.unitStep (frameAtStep L n K j).depth i) :=
    (liftSite_add (n := n) hL hj.le (SharedProofs.period_depth L n K j hj) x i).symm
  rw [hw, ht]; exact suTwoComponents_conj_sub _ (hg _ (Set.mem_univ _)) (hg _ (Set.mem_univ _))
theorem liftSite_centre (hL : 0 < L) {K j : ℕ} (hj : j < K) (z : (frameAtStep L n K j).Cell) :
    liftSite (L := L) (n := n) (K := K) j (BlockAverages.cellCentre (frameAtStep L n K j).depth z) =
      (liftSite (L := L) (n := n) (K := K) (j + 1) z).toSublattice (PeriodicLattice.levelDepth K j) := by
  have hd := PeriodicLattice.levelDepth_antitone K (Nat.le_succ j)
  have h := liftSite_siteOfCoords (L := L) (n := n) (K := K) hL hj.le
    (SharedProofs.period_depth L n K j hj) (scaledCoords L (BlockAverages.siteCoords z))
  have hc : BlockAverages.cellCentre (frameAtStep L n K j).depth z =
      BlockAverages.siteOfCoords (frameAtStep L n K j).depth (scaledCoords L (BlockAverages.siteCoords z)) := by
    simp [BlockAverages.cellCentre, frameAtStep, TorusFields.torusFrame, BlockAverages.BlockFrame.top, scaledCoords] <;> rfl
  rw [hc, h]; apply Subtype.ext; rw [SharedProofs.coe_toSublattice hL hd]
  exact (coe_coarse (n := n) (k := K) (j := j) hL (BlockAverages.siteCoords z)).symm
theorem vertexValue_cellCentre (hL : 0 < L) [NeZero L] {K j : ℕ} (hj : j < K)
    {g : Tower.Vertex L n K j → Matrices.ComplexMatrix2} (hg : Tower.restrictVertexFunction (j + 1) g = 0)
    (z : (frameAtStep L n K j).Cell) : vertexValue (F := frameAtStep L n K j)
    (l := (frameAtStep L n K j).depth) g (BlockAverages.cellCentre (frameAtStep L n K j).depth z) = 0 := by
  let y := liftSite (L := L) (n := n) (K := K) (j + 1) z
  have e₂ : g (y.toSublattice (PeriodicLattice.levelDepth K j)) = 0 := congrFun hg y
  change ColdStepAtMirrorFrames.toImaginary (WithLp.toLp 2
    (suTwoComponents (g (liftSite j (BlockAverages.cellCentre (frameAtStep L n K j).depth z))))) = 0
  rw [liftSite_centre hL hj, e₂]
  ext <;> simp [ColdStepAtMirrorFrames.toImaginary, suTwoComponents]
theorem imaginaryComponents_frameVelocity {F : BlockAverages.BlockFrame} {K j l : ℕ}
    (B : Tower.Edge L n K j → Matrices.ComplexMatrix2) (x : F.Site l) (i : Fin 4) :
    imaginaryComponents (frameVelocityOfForm j B x i : ℍ[ℝ]) = suTwoComponents (B (edgeOfCoords j (x, i))) := by
  funext d; fin_cases d <;> rfl
end
end YangMills.Construction.RunningCouplingSlope.FibreHessianSteps
