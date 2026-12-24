import YangMills.Expansion.Coupling.GaussianNumberInCoordinates
import YangMills.Expansion.Towers.LatticesIsometriesDilationsAndQuotientsOfATower
namespace YangMills.Construction.RunningCouplingSlope
open Tower Matrices
noncomputable section
open Set
variable {L m k j : ℕ}
def contourLeg (y : Vertex L m k (j + 1)) (x : Vertex L m k j) (σ : Equiv.Perm (Fin 4)) : List (Edge L m k j) :=
  PeriodicLattice.stepsThroughAxes (PeriodicLattice.blockOffset y x)
    (y.toSublattice (PeriodicLattice.levelDepth k j)) ((List.finRange 4).map σ)
def contourHolonomy (V : Edge L m k j → ComplexMatrix2) (e : Edge L m k (j + 1)) (x : Vertex L m k j)
    (σ : Equiv.Perm (Fin 4)) : ComplexMatrix2 := PeriodicLattice.pathHolonomy V
    (contourLeg e.source x σ) * PeriodicLattice.pathHolonomy V (PeriodicLattice.crossingPath e x) *
    (PeriodicLattice.pathHolonomy V (contourLeg e.target (PeriodicLattice.shiftAcross e x) σ))⁻¹
def contourMean (V : Edge L m k j → ComplexMatrix2) (e : Edge L m k (j + 1)) : ComplexMatrix2 :=
  ((1 / 24 : ℂ) * PeriodicLattice.inverseFourthPowerWeight L) • ∑ᶠ x ∈ PeriodicLattice.sitesInBlock
    (PeriodicLattice.levelDepth k j) e.source, ∑ σ : Equiv.Perm (Fin 4), contourHolonomy V e x σ
def meanRadius (V : Edge L m k j → ComplexMatrix2) (e : Edge L m k (j + 1)) : ℂ :=
  (Matrix.det (contourMean V e)) ^ (1 / 2 : ℂ)
def normalizedMean (V : Edge L m k j → ComplexMatrix2) : Edge L m k (j + 1) → ComplexMatrix2 :=
  fun e => (meanRadius V e)⁻¹ • contourMean V e
structure ChainPoint (L m k : ℕ) where
  fine : Edge L m k 0 → ComplexMatrix2
  noise : (i : Fin k) → PositiveEdge L m k (i + 1) → ComplexMatrix2
def levelField (X : ChainPoint L m k) : (j : ℕ) → Edge L m k j → ComplexMatrix2
  | 0 => X.fine
  | j + 1 =>
    if h : j < k then
      fieldOfPositiveValues fun e => X.noise ⟨j, h⟩ e * normalizedMean (levelField X j) e.1
    else normalizedMean (levelField X j)
def unitPoint (L m k : ℕ) : ChainPoint L m k := ⟨fun _ => 1, fun _ _ => 1⟩
def traceDefect (g : ComplexMatrix2) : ℝ := 1 - (ComplexMatrix2.halfTrace g).re
def chainAction (a : ℝ) (X : ChainPoint L m k) : ℝ := plaquetteAction L m k X.fine + a *
    ∑ i : Fin k, ∑ᶠ e : PositiveEdge L m k (i + 1), (meanRadius (levelField X i) e.1).re * traceDefect (X.noise i e)
def logRadiusSum (X : ChainPoint L m k) : ℝ :=
  ∑ i : Fin k, ∑ᶠ e : PositiveEdge L m k (i + 1), Real.log (meanRadius (levelField X i) e.1).re
abbrev LevelForms (L m k : ℕ) : Type := edgeFormSpace L m k 0 × ((i : Fin k) → edgeFormSpace L m k (i + 1))
abbrev LevelValues (L m k : ℕ) : Type :=
  (Edge L m k 0 → ComplexMatrix2) × ((i : Fin k) → Edge L m k (i + 1) → ComplexMatrix2)
def formValues (ξ : LevelForms L m k) : LevelValues L m k := (ξ.1, fun i => ξ.2 i)
def levelPairing (ξ η : LevelValues L m k) : ℝ :=
  (edgeFormPairing ξ.1 η.1).re + ∑ i : Fin k, (edgeFormPairing (ξ.2 i) (η.2 i)).re
def expMove (ξ : LevelForms L m k) (X : ChainPoint L m k) : ChainPoint L m k := ⟨PeriodicLattice.expTwist ξ.1 X.fine,
    fun i e => ComplexMatrix2.matExp (Complex.I • (ξ.2 i : Edge L m k (i + 1) → ComplexMatrix2) e) * X.noise i e⟩
def leftDeriv (F : ChainPoint L m k → ℝ) (X : ChainPoint L m k) (ξ : LevelForms L m k) : ℝ :=
  deriv (fun t : ℝ => F (expMove (t • ξ) X)) 0
def leftSecondDeriv (F : ChainPoint L m k → ℝ) (X : ChainPoint L m k) (ξ η : LevelForms L m k) : ℝ :=
  deriv (fun s : ℝ => deriv (fun t : ℝ => F (expMove (s • ξ + t • η) X)) 0) 0
def tangentTransport (X : ChainPoint L m k) (ξ : LevelForms L m k) : (j : ℕ) → Edge L m k j → ComplexMatrix2
  | 0 => ξ.1
  | j + 1 =>
    if h : j < k then
      extendOddly fun e =>
        (open Classical in
          if he : e.IsPositivelyOriented then
            ComplexMatrix2.conjugateBy (X.noise ⟨j, h⟩ ⟨e, he⟩)
              (holLeftDifferential normalizedMean (levelField X j) (tangentTransport X ξ j) e)
          else 0) + (ξ.2 ⟨j, h⟩ : Edge L m k (j + 1) → ComplexMatrix2) e
    else 0
def IsTopDeriv (X : ChainPoint L m k) (T : LevelForms L m k →ₗ[ℝ] edgeFormSpace L m k k) : Prop :=
  ∀ ξ, (T ξ : Edge L m k k → ComplexMatrix2) = tangentTransport X ξ k
def topDeriv (X : ChainPoint L m k) : LevelForms L m k →ₗ[ℝ] edgeFormSpace L m k k := Classical.epsilon (IsTopDeriv X)
def gaugeOrbitValues (X : ChainPoint L m k) (f : Vertex L m k 0 → ComplexMatrix2) : LevelValues L m k :=
  (covDiff X.fine f, fun i => extendOddly fun e =>
    open Classical in
      if he : e.IsPositivelyOriented then
        ComplexMatrix2.conjugateBy (X.noise i ⟨e, he⟩) (restrictVertexFunction (i + 1) f e.source) -
          restrictVertexFunction (i + 1) f e.source
      else 0)
def IsGaugeOrbitMap (X : ChainPoint L m k) (T : vertexFunctionSpace L m k 0 →ₗ[ℝ] LevelForms L m k) : Prop :=
  ∀ f, formValues (T f) = gaugeOrbitValues X f
def gaugeOrbitMap (X : ChainPoint L m k) : vertexFunctionSpace L m k 0 →ₗ[ℝ] LevelForms L m k :=
  Classical.epsilon (IsGaugeOrbitMap X)
def composedCubeAverage (X : ChainPoint L m k) :
    (j : ℕ) → (Vertex L m k 0 → ComplexMatrix2) → Vertex L m k j → ComplexMatrix2
  | 0, f => f
  | j + 1, f => adjointCubeAverage (levelField X j) (composedCubeAverage X j f)
def chainDrift (X : ChainPoint L m k) (ξ : LevelForms L m k) : (j : ℕ) → Vertex L m k j → ComplexMatrix2
  | 0 => 0
  | j + 1 =>
    adjointCubeAverage (levelField X j) (chainDrift X ξ j) + contourLogDrift (levelField X j) (tangentTransport X ξ j)
def shiftedGaugeValues (X : ChainPoint L m k) (ξ : LevelForms L m k) : Edge L m k k → ComplexMatrix2 :=
  tangentTransport X ξ k + covDiff (levelField X k) (chainDrift X ξ k)
def IsShiftedGaugeMap (X : ChainPoint L m k) (T : LevelForms L m k →ₗ[ℝ] edgeFormSpace L m k k) : Prop :=
  ∀ ξ, (T ξ : Edge L m k k → ComplexMatrix2) = shiftedGaugeValues X ξ
def IsChainDriftMap (X : ChainPoint L m k) (T : LevelForms L m k →ₗ[ℝ] Tower.vertexFunctionSpace L m k k) : Prop :=
  ∀ ξ, (T ξ : Tower.Vertex L m k k → Matrices.ComplexMatrix2) = chainDrift X ξ k
def chainDriftMap (X : ChainPoint L m k) : LevelForms L m k →ₗ[ℝ] Tower.vertexFunctionSpace L m k k :=
  Classical.epsilon (IsChainDriftMap X)
def shiftedGaugeMap (X : ChainPoint L m k) : LevelForms L m k →ₗ[ℝ] edgeFormSpace L m k k :=
  topDeriv X + Tower.covDiffAt (levelField X k) ∘ₗ chainDriftMap X
/-- Gauge the curve at the same time as moving the point. In a shifted
horizontal direction the resulting top field is stationary to first order.
Its second derivative therefore accounts for the full constraint correction. -/
def topRelativeField (X : ChainPoint L m k) (ξ : LevelForms L m k) (e : PositiveEdge L m k k) : ComplexMatrix2 :=
  Complex.I⁻¹ • (PeriodicLattice.gaugeTransform (fun y => ComplexMatrix2.matExp (Complex.I • (-chainDrift X ξ k y)))
    (levelField (expMove ξ X) k) e.1 * (levelField X k e.1)⁻¹)
def topSecondVariation (X : ChainPoint L m k) (ξ η : LevelForms L m k) : PositiveEdge L m k k → ComplexMatrix2 :=
  fun e => deriv (fun s : ℝ => deriv (fun t : ℝ => topRelativeField X (s • ξ + t • η) e) 0) 0
end

def ContourMeanGaugeCovariant : Prop := ∀ L : ℕ, Conventions.IsAdmissibleBlockingFactor L → ∀ n k j : ℕ, 0 < n → j < k →
    ∀ V : Edge L n k j → Matrices.ComplexMatrix2,
    ∀ v : Vertex L n k j → Matrices.ComplexMatrix2, (∀ x, v x ∈ PeriodicLattice.complexGaugeGroup) →
    ∀ c : Edge L n k (j + 1), c.IsPositivelyOriented →
      meanRadius (PeriodicLattice.gaugeTransform v V) c = meanRadius V c ∧
      normalizedMean (PeriodicLattice.gaugeTransform v V) c =
        v (c.source.toSublattice (PeriodicLattice.levelDepth k j)) * normalizedMean V c *
          (v (c.target.toSublattice (PeriodicLattice.levelDepth k j)))⁻¹

noncomputable section
section
open scoped Matrix.Norms.L2Operator
variable {L n m k : ℕ}
def lastNoiseTangent (B : Tower.edgeFormSpace L n (m + 1) (m + 1)) : LevelForms L n (m + 1) :=
  (0, Pi.single (Fin.last m) B)
theorem tangentTransport_succ_of_zero (X : ChainPoint L n k) (ξ : LevelForms L n k)
    {j : ℕ} (hj : j < k) (hzero : tangentTransport X ξ j = 0) :
    tangentTransport X ξ (j + 1) = (ξ.2 ⟨j, hj⟩ : Edge L n k (j + 1) → ComplexMatrix2) := by
  classical
  have hd (b : Edge L n k (j + 1)) (hb : b.IsPositivelyOriented) :
      holLeftDifferential normalizedMean (levelField X j) 0 b = 0 := by
    simp [holLeftDifferential, extendOddly, hb, logDirectionalDeriv]
  funext b; rw [tangentTransport, dif_pos hj, hzero]
  by_cases hb : b.IsPositivelyOriented
  · simp [extendOddly, hb, hd b hb, ComplexMatrix2.conjugateBy]
  · have hp := PeriodicLattice.Bond.opposite_isPositivelyOriented hb
    simp [extendOddly, hb, hp, hd b.opposite hp, ComplexMatrix2.conjugateBy, (ξ.2 ⟨j, hj⟩).2.2 b]
def singleNoiseTangent (i : Fin k) (B : edgeFormSpace L n k ((i : ℕ) + 1)) : LevelForms L n k := (0, Pi.single i B)
variable (X : ChainPoint L n k) (i : Fin k) (B : edgeFormSpace L n k ((i : ℕ) + 1))
theorem tangentTransport_singleNoise_before : ∀ j, j ≤ (i : ℕ) →
      tangentTransport X (singleNoiseTangent i B) j = 0 := fun j => by
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro hj; have h : j < k := (Nat.lt_of_succ_le hj).trans i.isLt
    have hne : (⟨j, h⟩ : Fin k) ≠ i := fun e => by
      have : j = (i : ℕ) := congrArg Fin.val e; omega
    rw [tangentTransport_succ_of_zero X _ h (ih (by omega))]
    simp [singleNoiseTangent, Pi.single_eq_of_ne hne]
theorem tangentTransport_singleNoise_at :
    tangentTransport X (singleNoiseTangent i B) ((i : ℕ) + 1) = (B : Edge L n k ((i : ℕ) + 1) → ComplexMatrix2) := by
  simpa only [singleNoiseTangent, Pi.single_eq_same] using (tangentTransport_succ_of_zero X
    (singleNoiseTangent i B) i.isLt (tangentTransport_singleNoise_before X i B i le_rfl))
end

section
open Set
variable {L m k : ℕ}

/-- Cancel the change in the top field by left translation of the final noise. -/
def fibreMove (X : ChainPoint L m k) (ξ : LevelForms L m k) : ChainPoint L m k :=
  let Y := expMove ξ X
  ⟨Y.fine, fun i e =>
    (if i.val + 1 = k then
       (levelField Y (i + 1) e.1 * (levelField X (i + 1) e.1)⁻¹)⁻¹
     else 1) * Y.noise i e⟩
def IsFibreHessian (a : ℝ) (X : ChainPoint L m k) (T : QuadraticForm ℝ (LinearMap.ker (topDeriv X))) : Prop :=
  ∀ ξ : LinearMap.ker (topDeriv X),
    T ξ = deriv (deriv fun r : ℝ => chainAction a (fibreMove X (r • (ξ : LevelForms L m k)))) 0
def fibreHessian (a : ℝ) (X : ChainPoint L m k) : QuadraticForm ℝ (LinearMap.ker (topDeriv X)) :=
  Classical.epsilon (IsFibreHessian a X)
def IsLevelCore (c : InnerProductSpace.Core ℝ (LevelForms L m k)) : Prop :=
  ∀ ξ ξ' : LevelForms L m k, c.inner ξ ξ' = levelPairing (formValues ξ) (formValues ξ')
def LevelFormsEuclidean (L m k : ℕ) : Prop :=
  FiniteDimensional ℝ (LevelForms L m k) ∧ ∃ c : InnerProductSpace.Core ℝ (LevelForms L m k), IsLevelCore c
def levelGaussianNumber (M : LevelForms L m k →ₗ[ℝ] edgeFormSpace L m k k)
    (T : QuadraticForm ℝ (LinearMap.ker M)) : ℝ :=
  open Classical in
  if h : LevelFormsEuclidean L m k ∧ EdgeFormsEuclidean L m k k then
    haveI := h.1.1
    haveI := h.2.1
    GaussianConstraint.saddleWeightOfCores h.1.2.choose h.2.2.choose M T
  else 0
def levelSaddleDet (X : LevelForms L m k →ₗ[ℝ] LevelForms L m k)
    (M : LevelForms L m k →ₗ[ℝ] edgeFormSpace L m k k) : ℝ :=
  open Classical in
  if h : LevelFormsEuclidean L m k ∧ EdgeFormsEuclidean L m k k then
    haveI := h.1.1
    haveI := h.2.1
    GaussianConstraint.saddleDetOfCores h.1.2.choose h.2.2.choose X M
  else 0
def restrictToTopLinear (L m k : ℕ) :
    vertexFunctionSpace L m k 0 →ₗ[ℝ] vertexFunctionSpace L m k k where
  toFun l := ⟨restrictVertexFunction k l.val, fun _ _ => l.2 _ (Set.mem_univ _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def topVanishingGauges (L m k : ℕ) : Submodule ℝ (vertexFunctionSpace L m k 0) :=
  LinearMap.ker (restrictToTopLinear L m k)

theorem vanishing_at_top (w : topVanishingGauges L m k) (y : Vertex L m k k) :
    restrictVertexFunction k w.val.val y = 0 :=
  congrArg (fun f : vertexFunctionSpace L m k k => f.val y) (show restrictToTopLinear L m k w.val = 0 from w.property)
def sliceOrbitVolume {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] (X : ChainPoint L m k) (l : LevelForms L m k →ₗ[ℝ] Y) : ℝ :=
  open Classical in
  if h : VertexFunctionsEuclidean L m k 0 then
    haveI := h.1
    letI := h.2.choose.toNormedAddCommGroup
    letI := InnerProductSpace.ofCore h.2.choose.toCore
    LinearConstraint.absDetOfMap (l ∘ₗ gaugeOrbitMap X ∘ₗ (topVanishingGauges L m k).subtype)
  else 0
def gaugedFormValue (a : ℝ) (X : ChainPoint L m k) (μ : edgeFormSpace L m k k) (ξ : LevelForms L m k) : ℝ :=
  leftSecondDeriv (chainAction a) X ξ ξ -
    (traceFinsumPairing (restrictToPositiveEdges (μ : Edge L m k k → ComplexMatrix2)) (topSecondVariation X ξ ξ)).re
theorem gaugedFormValue_zero (a : ℝ) (X : ChainPoint L m k) (ξ : LevelForms L m k) :
    gaugedFormValue a X 0 ξ = RunningCouplingSlope.leftSecondDeriv (chainAction a) X ξ ξ := by
  simp [gaugedFormValue, traceFinsumPairing, restrictToPositiveEdges,
    ComplexMatrix2.halfTrace, ComplexMatrix2.fullTrace]
/-- The action of the average on gauge generators is restriction plus
the drift induced by the orbit. Its value on compact fields is proved below. -/
def composedCubeAverageLinear (X : ChainPoint L m k) : vertexFunctionSpace L m k 0 →ₗ[ℝ] vertexFunctionSpace L m k k :=
  restrictToTopLinear L m k + chainDriftMap X ∘ₗ gaugeOrbitMap X

def composedTranspose (X : ChainPoint L m k) : vertexFunctionSpace L m k k →ₗ[ℝ] vertexFunctionSpace L m k 0 :=
  PairedFunctionSpace.realTransposeMap (S := pairedFunctions (Vertex L m k 0))
    (S' := pairedFunctions (Vertex L m k k)) (composedCubeAverageLinear X)

/-- Use the actual chain average for the gauge slice. The two off-diagonal
blocks of the ghost operator are then transposes of one another. -/
def chainGaugeResidual (X : ChainPoint L m k) (B : edgeFormSpace L m k 0) : vertexFunctionSpace L m k 0 :=
  covDiffRealTranspose L m k X.fine B -
    ((L : ℝ) ^ (4 * k)) • composedTranspose X (composedCubeAverageLinear X (covDiffRealTranspose L m k X.fine B))
def gaugedRightValue (a : ℝ) (X : ChainPoint L m k) (μ : edgeFormSpace L m k k) (ξ : LevelForms L m k) : ℝ :=
  gaugedFormValue a X μ ξ + traceFinsumNorm (chainGaugeResidual X ξ.1 : Vertex L m k 0 → ComplexMatrix2) ^ 2
def IsGaugedOperator (a : ℝ) (X : ChainPoint L m k) (μ : edgeFormSpace L m k k)
    (T : LevelForms L m k →ₗ[ℝ] LevelForms L m k) : Prop := (∀ ξ ξ' : LevelForms L m k,
    levelPairing (formValues ξ) (formValues (T ξ')) = levelPairing (formValues (T ξ)) (formValues ξ')) ∧
    ∀ ξ : LevelForms L m k, levelPairing (formValues ξ) (formValues (T ξ)) = gaugedRightValue a X μ ξ
def gaugedOperator (a : ℝ) (X : ChainPoint L m k) (μ : edgeFormSpace L m k k) :
    LevelForms L m k →ₗ[ℝ] LevelForms L m k := Classical.epsilon (IsGaugedOperator a X μ)

def ghostBlockOperator (X : ChainPoint L m k) : (vertexFunctionSpace L m k 0 × vertexFunctionSpace L m k k) →ₗ[ℝ]
      vertexFunctionSpace L m k 0 × vertexFunctionSpace L m k k :=
  ((covDiffRealTranspose L m k X.fine ∘ₗ covDiffLinear L m k X.fine).coprod (composedTranspose X)).prod
    (composedCubeAverageLinear X ∘ₗ LinearMap.fst ℝ _ _)
def chainFreeEnergy (a : ℝ) (X : ChainPoint L m k) (μ : edgeFormSpace L m k k) : ℝ :=
  -(1 / 2) * Real.log |levelSaddleDet (gaugedOperator a X μ) (shiftedGaugeMap X)| +
    3 / 2 * logRadiusSum X + Real.log |LinearMap.det (ghostBlockOperator X)|
def IsCompactValued (X : ChainPoint L m k) : Prop :=
  (∀ i e, X.noise i e ∈ PeriodicLattice.compactGaugeGroup) ∧ ∀ j ≤ k, levelField X j ∈ fieldSpace L m k j
structure IsMinimizerOver (a : ℝ) (W : Edge L m k k → ComplexMatrix2) (X : ChainPoint L m k) :
    Prop where
  compact : IsCompactValued X
  top_eq : levelField X k = W
  le : ∀ X' : ChainPoint L m k, IsCompactValued X' → levelField X' k = W → chainAction a X ≤ chainAction a X'
def IsTopMultiplier (a : ℝ) (X : ChainPoint L m k) (μ : edgeFormSpace L m k k) : Prop :=
  ∀ ξ, leftDeriv (chainAction a) X ξ =
    (edgeFormPairing (μ : Edge L m k k → ComplexMatrix2) (topDeriv X ξ : Edge L m k k → ComplexMatrix2)).re
def chainLogWeight {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] (a : ℝ)
    (X : ChainPoint L m k) (l : LevelForms L m k →ₗ[ℝ] Y) : ℝ := Real.log (levelGaussianNumber (topDeriv X)
    (fibreHessian a X + (LinearConstraint.normSqForm l).comp (LinearMap.ker (topDeriv X)).subtype) *
    sliceOrbitVolume X l) + 3 / 2 * logRadiusSum X
def IsTransversalSlice {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (X : ChainPoint L m k) (l : LevelForms L m k →ₗ[ℝ] Y) : Prop :=
  Function.Bijective (l ∘ₗ gaugeOrbitMap X ∘ₗ (topVanishingGauges L m k).subtype)
end

variable {L n k : ℕ}

def extendFromTopLinear (L n k : ℕ) : Tower.vertexFunctionSpace L n k k →ₗ[ℝ] Tower.vertexFunctionSpace L n k 0 :=
  Tower.vertexExtendByZeroLinear
def fineSlotTranspose (U : Tower.Edge L n k 0 → Matrices.ComplexMatrix2) :
    LevelForms L n k →ₗ[ℝ] Tower.vertexFunctionSpace L n k 0 :=
  Tower.covDiffRealTranspose L n k U ∘ₗ LinearMap.fst ℝ _ _
structure ChainLinearMapsAt (X : ChainPoint L n k) : Prop where
  topDeriv_spec : IsTopDeriv X (topDeriv X)
  orbit_spec : IsGaugeOrbitMap X (gaugeOrbitMap X)
  shifted_spec : IsShiftedGaugeMap X (shiftedGaugeMap X)
  drift_spec : IsChainDriftMap X (chainDriftMap X)
  extend_pairing : ∀ (g : Tower.vertexFunctionSpace L n k k) (l : Tower.vertexFunctionSpace L n k 0),
    Tower.traceFinsumPairing (extendFromTopLinear L n k g : Tower.Vertex L n k 0 → Matrices.ComplexMatrix2)
        (l : Tower.Vertex L n k 0 → Matrices.ComplexMatrix2) =
      Tower.traceFinsumPairing (g : Tower.Vertex L n k k → Matrices.ComplexMatrix2)
        (restrictToTopLinear L n k l : Tower.Vertex L n k k → Matrices.ComplexMatrix2)
  restrict_extend : ∀ g, restrictToTopLinear L n k (extendFromTopLinear L n k g) = g
  orbit_levels : ∀ ξ : Tower.vertexFunctionSpace L n k 0, ∀ j, j ≤ k → tangentTransport X (gaugeOrbitMap X ξ) j =
      Tower.covDiff (levelField X j) (Tower.restrictVertexFunction j ξ.val)
  topDeriv_surjective : Function.Surjective (topDeriv X)
  topDeriv_orbit : ∀ l, topDeriv X (gaugeOrbitMap X l) = Tower.covDiffAt (levelField X k) (restrictToTopLinear L n k l)
  mean_apply : ∀ l : Tower.vertexFunctionSpace L n k 0,
    (composedCubeAverageLinear X l).val = composedCubeAverage X k l.val
  fine_apply : ∀ l : Tower.vertexFunctionSpace L n k 0,
    (Tower.covDiffLinear L n k X.fine l).val = Tower.covDiff X.fine l.val
  orbit_fst : ∀ l, (gaugeOrbitMap X l).1 = Tower.covDiffLinear L n k X.fine l
  iterTranspose_pairing : ∀ (g : Tower.vertexFunctionSpace L n k k) (l : Tower.vertexFunctionSpace L n k 0),
    Tower.traceFinsumPairing (composedTranspose X g : Tower.Vertex L n k 0 → Matrices.ComplexMatrix2)
        (l : Tower.Vertex L n k 0 → Matrices.ComplexMatrix2) =
      Tower.traceFinsumPairing (g : Tower.Vertex L n k k → Matrices.ComplexMatrix2)
        (composedCubeAverageLinear X l : Tower.Vertex L n k k → Matrices.ComplexMatrix2)
  iterAverage_transpose : ∀ g, composedCubeAverageLinear X (composedTranspose X g) = ((L : ℝ) ^ (4 * k))⁻¹ • g
def gaugeTransformPoint (v : Vertex L n k 0 → Matrices.ComplexMatrix2) (X : ChainPoint L n k) : ChainPoint L n k :=
  ⟨fun b => v b.source * X.fine b * (v b.target)⁻¹, fun i c =>
    restrictVertexFunction (i + 1) v c.1.source * X.noise i c * (restrictVertexFunction (i + 1) v c.1.source)⁻¹⟩
def IsConjugatedCurrent (v : Tower.Vertex L n k 0 → Matrices.ComplexMatrix2) (J J' : LevelForms L n k) : Prop :=
  formValues J' = (Tower.adjointForm v (J.1 : Tower.Edge L n k 0 → Matrices.ComplexMatrix2),
    fun i : Fin k => Tower.adjointForm (Tower.restrictVertexFunction ((i : ℕ) + 1) v)
      (J.2 i : Tower.Edge L n k (i + 1) → Matrices.ComplexMatrix2))

end
open Conventions
def NormalizedMeanAtOne : Prop := ∀ L : ℕ, IsAdmissibleBlockingFactor L → ∀ m k j : ℕ, 0 < m → j < k →
    ∀ e : Edge L m k (j + 1), e.IsPositivelyOriented → contourMean (fun _ : Edge L m k j => (1 : ComplexMatrix2)) e =
    1 ∧ meanRadius (fun _ : Edge L m k j => (1 : ComplexMatrix2)) e = 1 ∧
    normalizedMean (fun _ : Edge L m k j => (1 : ComplexMatrix2)) e = 1 ∧ ∀ B ∈ complexEdgeForms L m k j,
    holLeftDifferential normalizedMean (fun _ => 1) B e = linearSmoothing L m k j B e

theorem NormalizedMeanAtOne.level {L n k : ℕ} (hD : NormalizedMeanAtOne)
    (hL : IsAdmissibleBlockingFactor L) (hn : 0 < n) : ∀ j, j ≤ k → levelField (unitPoint L n k) j = fun _ => 1 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [levelField, dif_pos (show j < k from hj), ih (Nat.le_of_succ_le hj)]; funext b
      have he (c : Edge L n k (j + 1)) (hc : c.IsPositivelyOriented) := (hD L hL n k j hn hj c hc).2.2.1
      by_cases hb : b.IsPositivelyOriented
      · simp [fieldOfPositiveValues, hb, unitPoint, he b hb]
      · have h := PeriodicLattice.Bond.opposite_isPositivelyOriented hb
        simp [fieldOfPositiveValues, hb, h, unitPoint, he b.opposite h]

open scoped Matrix.Norms.L2Operator
namespace QuaternionicContourMeans

noncomputable def quaternionMatrices : Submodule ℝ ComplexMatrix2 where
  carrier := {M | M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1)}
  add_mem' := by
    rintro A B ⟨hA₁, hA₂⟩ ⟨hB₁, hB₂⟩; refine ⟨by simp [Matrix.add_apply, hA₁, hB₁], ?_⟩
    · simp only [Matrix.add_apply, hA₂, hB₂, star_add]; ring
  zero_mem' := by simp
  smul_mem' := by
    rintro c A ⟨hA₁, hA₂⟩; exact ⟨by simp [Matrix.smul_apply, hA₁], by simp [Matrix.smul_apply, hA₂]⟩
variable {L n k j : ℕ}

theorem pathHolonomy_mem_compact {V : Edge L n k j → ComplexMatrix2}
    (hV : ∀ b, V b ∈ PeriodicLattice.compactGaugeGroup) (γ : List (Edge L n k j)) :
    PeriodicLattice.pathHolonomy V γ ∈ PeriodicLattice.compactGaugeGroup := by
  induction γ with
  | nil => exact ComplexMatrix2.specialUnitary.one_mem
  | cons b γ ih =>
    simp only [PeriodicLattice.pathHolonomy, List.map_cons, List.prod_cons] at ih ⊢
    exact ComplexMatrix2.specialUnitary.mul_mem (hV b) ih

theorem contourMean_mem_quaternionMatrices [Finite (Vertex L n k j)] {V : Edge L n k j → ComplexMatrix2} (hV : ∀ b,
    V b ∈ PeriodicLattice.compactGaugeGroup) (c : Edge L n k (j + 1)) : contourMean V c ∈ quaternionMatrices := by
  have hfin : (PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) c.source :
      Set (Vertex L n k j)).Finite := Set.toFinite _
  have hw : ((1 / 24 : ℂ) * PeriodicLattice.inverseFourthPowerWeight L) =
      (((1 / 24 : ℝ) * ((L : ℝ) ^ (-4 : ℤ)) : ℝ) : ℂ) := by
    simp [PeriodicLattice.inverseFourthPowerWeight]
  rw [contourMean, finsum_mem_eq_finite_toFinset_sum _ hfin, hw, Complex.coe_smul]
  refine quaternionMatrices.smul_mem _ (quaternionMatrices.sum_mem fun x _ => quaternionMatrices.sum_mem fun π _ => ?_)
  exact ComplexMatrix2.quaternion_entries_of_mem_specialUnitary (ComplexMatrix2.specialUnitary.mul_mem
    (ComplexMatrix2.specialUnitary.mul_mem (pathHolonomy_mem_compact hV _) (pathHolonomy_mem_compact hV _))
    (PeriodicLattice.OrientedLinks.inv_mem_compact (pathHolonomy_mem_compact hV _)))
end QuaternionicContourMeans

namespace NoiseRadiusLocal

theorem det_normalizedMean {L n k j : ℕ} (U : Edge L n k j → ComplexMatrix2) (c : Edge L n k (j + 1))
    (h : meanRadius U c ≠ 0) : Matrix.det (normalizedMean U c) = 1 := by
  have hsq : meanRadius U c ^ 2 = Matrix.det (contourMean U c) := by
    simpa [meanRadius] using Complex.cpow_nat_inv_pow (Matrix.det (contourMean U c)) (n := 2) (by norm_num)
  rw [normalizedMean, Matrix.det_smul, Fintype.card_fin, inv_pow, hsq.symm, inv_mul_cancel₀]
  exact pow_ne_zero 2 h
end NoiseRadiusLocal
end YangMills.Construction.RunningCouplingSlope
