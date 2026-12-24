import YangMills.Minimizers.ActionsNearTheFlatField
import YangMills.Expansion.Coupling.SoftChainOnATower
import YangMills.Lattice.Kernel.QuaternionsAsMatrices
import YangMills.Response.Coupling.BlockMaps
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace YangMills.Construction.RunningCouplingSlope
noncomputable section
open scoped Topology Quaternion
open Filter BlockAverages ColdStepAtMirrorFrames
open Tower (fieldSpace Edge Vertex PositiveEdge)
open TorusFields (TorusSite torusFrame TorusField trivialField readAtLevel)

namespace MinimizersFormOneGaugeOrbit
theorem torusSideBelow_eq (L : ℕ) : ∀ s N, torusSideBelow L s N = N * L ^ s
  | 0, N => by simp [torusSideBelow]
  | s + 1, N => by rw [torusSideBelow, torusSideBelow_eq L s]; ring
theorem minimizerBelow_succ (a ρ : ℝ) (L : ℕ) : ∀ (s k N : ℕ) (V : TorusField N),
    (⟨torusSideBelow L (s + 1) N, minimizerBelow a ρ L k (s + 1) N V⟩ : Σ m, TorusField m) =
      ⟨torusSideBelow L s N * L, SlopeCoefficient.minimizerOnFinerTorus a ρ L (k - 1 - s) (torusSideBelow L s N)
        (minimizerBelow a ρ L k s N V)⟩
  | 0, k, N, V => rfl
  | s + 1, k, N, V => by
    have h := minimizerBelow_succ a ρ L s (k - 1) (N * L) (SlopeCoefficient.minimizerOnFinerTorus a ρ L (k - 1) N V)
    rwa [show k - 1 - (s + 1) = k - 1 - 1 - s by omega]
end MinimizersFormOneGaugeOrbit

section
variable {L n k : ℕ}
def levelVertexOfTorusSite (j : ℕ) {m : ℕ} (z : TorusSite m) : Vertex L n k j :=
  PeriodicLattice.offsetSite 0 fun μ => ((z μ).cast : ℤ)
def RepresentsAtLevel (j : ℕ) {m : ℕ} (W : Edge L n k j → Matrices.ComplexMatrix2) (V : TorusField m) :
    Prop := W ∈ fieldSpace L n k j ∧ ∀ (z : TorusSite m) (μ : Fin 4), W (PeriodicLattice.Bond.forwardFrom
    (levelVertexOfTorusSite j z) μ) = SoftAverages.quaternionToMatrix ((V z μ : BlockAverages.UnitQuaternion) : ℍ[ℝ])
abbrev topVertexOf (x : TorusSite (2 * L ^ n)) : Vertex L n k k := levelVertexOfTorusSite k x
abbrev RepresentsTorusField (W : Edge L n k k → Matrices.ComplexMatrix2) (V : TorusField (2 * L ^ n)) :=
  RepresentsAtLevel k W V
def RepresentsMinimizerChain (a ρ : ℝ) (V : TorusField (2 * L ^ n)) (X : ChainPoint L n k) : Prop :=
  ∀ j, j ≤ k → RepresentsAtLevel j (levelField X j) (minimizerBelow a ρ L k (k - j) (2 * L ^ n) V)
end

def ChainMapsAtCompactPoints : Prop := ∀ L : ℕ, Conventions.IsAdmissibleBlockingFactor L → ∀ k n : ℕ, 1 ≤ k → 0 < n →
    ∀ X : ChainPoint L n k, IsCompactValued X → ChainLinearMapsAt X

def ContourMeanMatchesFrame : Prop := ∀ L : ℕ, Conventions.IsAdmissibleBlockingFactor L → ∀ n k j : ℕ, 0 < n → j < k →
    ∀ F : BlockAverages.BlockFrame, F.blockSide = L → j < F.top →
      ∀ (Y : F.GaugeField j) (U : Tower.Edge L n k j → Matrices.ComplexMatrix2), U ∈ Tower.fieldSpace L n k j →
        (∀ z μ, U (PeriodicLattice.Bond.forwardFrom (PeriodicLattice.offsetSite 0 z) μ) =
          SoftAverages.quaternionToMatrix ((Y (BlockAverages.siteOfCoords j z) μ : BlockAverages.UnitQuaternion) : ℍ[ℝ])) →
        ∀ (z : Fin 4 → ℤ) (μ : Fin 4),
          contourMean U (PeriodicLattice.Bond.forwardFrom (PeriodicLattice.offsetSite 0 z) μ) =
            SoftAverages.quaternionToMatrix (BlockAverages.contourAverage Y (BlockAverages.siteOfCoords (j + 1) z, μ))

section

def sideAtStep (L n k j : ℕ) : ℕ := torusSideBelow L (k - (j + 1)) (2 * L ^ n)
def frameAtStep (L n k j : ℕ) : BlockAverages.BlockFrame := TorusFields.torusFrame L j (sideAtStep L n k j)
def topFieldAtStep (a ρ : ℝ) (L n k j : ℕ) (V : TorusFields.TorusField (2 * L ^ n)) :
    (frameAtStep L n k j).GaugeField (frameAtStep L n k j).top := TorusFields.readAtLevel
    (frameAtStep L n k j) (frameAtStep L n k j).top (minimizerBelow a ρ L k (k - (j + 1)) (2 * L ^ n) V)
def chartHessianAtStep (a ρ : ℝ) (L n k j : ℕ) (V : TorusFields.TorusField (2 * L ^ n)) : Matrix
    (ReferenceDensity.ChartCoord (frameAtStep L n k j)) (ReferenceDensity.ChartCoord (frameAtStep L n k j)) ℝ :=
  ReferenceDensity.chartedHessian a ρ (topFieldAtStep a ρ L n k j V) 0
def minimizerCoordAtStep (a ρ : ℝ) (L n k j : ℕ) (V : TorusFields.TorusField (2 * L ^ n))
    (b : ↥(BlockAverages.chordBonds (ColdStepAtMirrorFrames.finiteCells (frameAtStep L n k j)))) :
    BlockAverages.imaginaryQuaternions :=
  ColdStepAtMirrorFrames.coordsAboveFrame true a ρ 0 (topFieldAtStep a ρ L n k j V) 0 b.1.1 b.1.2
open Classical in
def treeEdges (F : BlockAverages.BlockFrame) : Finset (F.Site F.depth × Fin 4) :=
  (BlockAverages.innerBonds (ColdStepAtMirrorFrames.finiteCells F) F.depth).filter BlockAverages.IsAxialTreeBond
abbrev TreeCoord (F : BlockAverages.BlockFrame) : Type := ↥(treeEdges F) × Fin 3
abbrev LevelCoord (F : BlockAverages.BlockFrame) : Type := ReferenceDensity.ChartCoord F ⊕ TreeCoord F
abbrev ChainCoord (L n k : ℕ) : Type := Σ j : Fin k, LevelCoord (frameAtStep L n k j)
abbrev TreeChainCoord (L n k : ℕ) : Type := Σ j : Fin k, TreeCoord (frameAtStep L n k j)
def coordLevel {L n k : ℕ} (e : ChainCoord L n k) : ℕ := e.1
def suTwoComponents (B : Matrices.ComplexMatrix2) : Fin 3 → ℝ := ![(B 0 0).re, -(B 0 1).im, (B 0 1).re]
def imaginaryComponents (w : ℍ[ℝ]) : Fin 3 → ℝ := ![w.imI, w.imJ, w.imK]
variable {L n k : ℕ}
def edgeOfCoords (j : ℕ) {F : BlockAverages.BlockFrame} {l : ℕ} (b : F.Site l × Fin 4) : Tower.Edge L n k j :=
  PeriodicLattice.Bond.forwardFrom (PeriodicLattice.offsetSite 0 (BlockAverages.siteCoords b.1)) b.2
def levelCoords (j : Fin k) (B : Tower.Edge L n k j → Matrices.ComplexMatrix2) : LevelCoord (frameAtStep L n k j) → ℝ
  | .inl i => suTwoComponents (B (edgeOfCoords j i.1.1)) i.2
  | .inr i => suTwoComponents (B (edgeOfCoords j i.1.1)) i.2
def transportCoords (X : ChainPoint L n k) (ξ : LevelForms L n k) : ChainCoord L n k → ℝ :=
  fun e => levelCoords e.1 (tangentTransport X ξ e.1) e.2
def slotOfLevel : (j : Fin k) → LevelForms L n k →ₗ[ℝ] Tower.edgeFormSpace L n k j
  | ⟨0, _⟩ => LinearMap.fst ℝ _ _
  | ⟨m+1, h⟩ =>
    (LinearMap.proj (⟨m, Nat.lt_of_succ_lt h⟩ : Fin k) :
      ((i : Fin k) → Tower.edgeFormSpace L n k (i + 1)) →ₗ[ℝ] _) ∘ₗ LinearMap.snd ℝ _ _
def slotCoords (ξ : LevelForms L n k) : ChainCoord L n k → ℝ := fun e => levelCoords e.1 (slotOfLevel e.1 ξ).val e.2
def expLeftDeriv (w : ℍ[ℝ]) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
  LinearMap.mulRight ℝ (NormedSpace.exp (-w)) ∘ₗ (fderiv ℝ NormedSpace.exp w).toLinearMap
theorem expLeftDeriv_apply (w x : ℍ[ℝ]) : expLeftDeriv w x = fderiv ℝ NormedSpace.exp w x * NormedSpace.exp (-w) := rfl
def chartDirection (a ρ : ℝ) (L n k : ℕ) (V : TorusFields.TorusField (2 * L ^ n)) (j : Fin k)
    (x : ReferenceDensity.ChartCoord (frameAtStep L n k j) → ℝ) : LevelCoord (frameAtStep L n k j) → ℝ
  | .inl i => imaginaryComponents (expLeftDeriv (minimizerCoordAtStep a ρ L n k j V i.1 : ℍ[ℝ])
      (ColdStepAtMirrorFrames.toImaginary (WithLp.toLp 2 fun c => x (i.1, c)) : ℍ[ℝ])) i.2
  | .inr _ => 0
def IsChartPlusGauge (a ρ : ℝ) (V : TorusFields.TorusField (2 * L ^ n)) (X : ChainPoint L n k)
    (x : (j : Fin k) → ReferenceDensity.ChartCoord (frameAtStep L n k j) → ℝ) (v : ChainCoord L n k → ℝ) : Prop :=
  ∀ j : Fin k, ∃ g : Tower.Vertex L n k j → Matrices.ComplexMatrix2,
    g ∈ Tower.vertexFunctionSpace L n k j ∧ Tower.restrictVertexFunction (j + 1) g = 0 ∧
    ∀ e, v ⟨j, e⟩ = chartDirection a ρ L n k V j (x j) e + levelCoords j (Tower.covDiff (levelField X j) g) e
end

section
variable {F : BlockFrame}

def excessEnergy (a : ℝ) (W : F.GaugeField F.depth) (V : F.GaugeField F.top) : ℝ :=
  blockEnergy a (finiteCells F) F.depth W V - minimalAction a (finiteCells F) F.top V
def excessHessian (a : ℝ) (W : F.GaugeField F.depth) (V : F.GaugeField F.top)
    (A : F.Site F.depth → Fin 4 → imaginaryQuaternions) (v : F.Site F.top → Fin 4 → imaginaryQuaternions) : ℝ :=
  -- The gradient vanishes at the minimum, so a normalized affine line suffices.
  deriv (deriv fun r : ℝ => excessEnergy a
    (fieldOfQuaternions (quaternionsOfField W + r • fun x i => (A x i : ℍ[ℝ]) * (W x i : ℍ[ℝ])))
    (fieldOfQuaternions (quaternionsOfField V + r • fun x i => (v x i : ℍ[ℝ]) * (V x i : ℍ[ℝ])))) 0
abbrev stepMinimizer (a ρ : ℝ) (V : F.GaugeField F.top) : F.GaugeField F.depth := fieldAboveFrame true a ρ 0 V 0
abbrev TopCoord (F : BlockFrame) : Type := ↥(innerBonds (finiteCells F) F.top) × Fin 3
def topCoords (v : F.Site F.top → Fin 4 → imaginaryQuaternions) : TopCoord F → ℝ :=
  fun e => imaginaryComponents (v e.1.1.1 e.1.1.2 : ℍ[ℝ]) e.2
def covariantDifference (W : F.GaugeField F.depth) (γ : F.Site F.depth → imaginaryQuaternions)
    (b : F.Site F.depth × Fin 4) : ℍ[ℝ] := (W b.1 b.2 : ℍ[ℝ]) * (γ (b.1 + unitStep F.depth b.2) : ℍ[ℝ]) *
    (((W b.1 b.2)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - (γ b.1 : ℍ[ℝ])
def chartTangentCoords (a ρ : ℝ) (V : F.GaugeField F.top) (x : ReferenceDensity.ChartCoord F → ℝ) :
    ReferenceDensity.ChartCoord F → ℝ :=
  fun i => imaginaryComponents (expLeftDeriv (coordsAboveFrame true a ρ 0 V 0 i.1.1.1 i.1.1.2 : ℍ[ℝ])
    (toImaginary (WithLp.toLp 2 fun c => x (i.1, c)) : ℍ[ℝ])) i.2
def frameVelocityOfForm {L n k : ℕ} (j : ℕ) {l : ℕ} (B : Tower.Edge L n k j → Matrices.ComplexMatrix2) :
    F.Site l → Fin 4 → imaginaryQuaternions :=
  fun x i => toImaginary (WithLp.toLp 2 (suTwoComponents (B (edgeOfCoords j (x, i)))))
end

section
open Conventions

def SmoothExcessAt (a ρ : ℝ) {F : BlockFrame} (V : F.GaugeField F.top) : Prop :=
  ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (y₀ : Y)
    (Z : Y → F.GaugeField F.depth) (Z' : Y → F.GaugeField F.top), Z y₀ = stepMinimizer a ρ V → Z' y₀ = V →
    (∀ x i, ContDiffAt ℝ 2 (fun y => ((Z y x i : UnitQuaternion) : ℍ[ℝ])) y₀) → (∀ x i, ContDiffAt ℝ 2
    (fun y => ((Z' y x i : UnitQuaternion) : ℍ[ℝ])) y₀) → ContDiffAt ℝ 2 (fun y => excessEnergy a (Z y) (Z' y)) y₀
def SecondDerivExcessEnergyEqExcessHessianAt (a ρ : ℝ) (B : BlockFrame) (U : B.GaugeField B.top) : Prop :=
  ∀ (F : ℝ → B.GaugeField B.depth) (G : ℝ → B.GaugeField B.top) (A : B.Site B.depth → Fin 4 → imaginaryQuaternions)
    (v : B.Site B.top → Fin 4 → imaginaryQuaternions),
    F 0 = stepMinimizer a ρ U → G 0 = U → (∀ x μ, ContDiffAt ℝ 2 (fun r => ((F r x μ : UnitQuaternion) : ℍ[ℝ])) 0) →
    (∀ x μ, ContDiffAt ℝ 2 (fun r => ((G r x μ : UnitQuaternion) : ℍ[ℝ])) 0) →
    (∀ x μ, HasDerivAt (fun r => ((F r x μ : UnitQuaternion) : ℍ[ℝ]))
      ((A x μ : ℍ[ℝ]) * ((F 0 x μ : UnitQuaternion) : ℍ[ℝ])) 0) →
    (∀ x μ, HasDerivAt (fun r => ((G r x μ : UnitQuaternion) : ℍ[ℝ]))
      ((v x μ : ℍ[ℝ]) * ((G 0 x μ : UnitQuaternion) : ℍ[ℝ])) 0) →
    ContDiffAt ℝ 2 (fun r => excessEnergy a (F r) (G r)) 0 ∧ deriv (deriv fun r => excessEnergy a (F r) (G r)) 0 =
        excessHessian a (F 0) (G 0) A v

/-- Near the trivial field the same minimizing chart computes the excess Hessian
on every moving pair of fields. -/
def MinimizerNearTrivialField : Prop := ∀ a : ℝ, 0 < a → ∀ L : ℕ, Conventions.IsAdmissibleBlockingFactor L →
    ∀ [HasColdData a L] (t n : ℕ) (ρ : ℝ), 2 * L ≤ n → 0 < ρ → ρ ≤ 1 →
    Tendsto (SlopeCoefficient.minimizerOnFinerTorus a ρ L t n) (𝓝 (trivialField n)) (𝓝 (trivialField (n * L))) ∧
    ∀ᶠ U in 𝓝 (trivialField n),
      let F := torusFrame L t n; let V := readAtLevel F F.top U
      (∀ᶠ W in 𝓝 V, ∃ w, IsMinimizingChart a (finiteCells F) W ρ w) ∧
      minimizingCoordinates a (finiteCells F) V ρ = minimizingCoordinates a (finiteCells F) V 1 ∧
      (ReferenceDensity.chartedHessian a ρ V 0).PosDef ∧
      (∀ b ∈ chordBonds (finiteCells F), IsBondAnalyticAt (minimizingBondCoordinate a ρ (finiteCells F) b) V) ∧
      SmoothExcessAt a ρ V ∧ SecondDerivExcessEnergyEqExcessHessianAt a ρ F V
private theorem le_torusSideBelow {L : ℕ} (hL : 1 ≤ L) : ∀ s N : ℕ, N ≤ torusSideBelow L s N
  | 0, _ => le_rfl
  | s + 1, N => (Nat.le_mul_of_pos_right N hL).trans (le_torusSideBelow hL s (N * L))

theorem MinimizerNearTrivialField.tendsto_minimizerBelow (hN : MinimizerNearTrivialField)
    {a ρ : ℝ} (ha : 0 < a) {L : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) [HasColdData a L]
    (h0 : 0 < ρ) (h1 : ρ ≤ 1) : ∀ (s k N : ℕ), 2 * L ≤ N →
    Tendsto (minimizerBelow a ρ L k s N) (𝓝 (trivialField N)) (𝓝 (trivialField (torusSideBelow L s N)))
  | 0, _, _, _ => tendsto_id
  | s + 1, k, N, hm =>
    (hN.tendsto_minimizerBelow ha hL h0 h1 s (k - 1) (N * L) (hm.trans (Nat.le_mul_of_pos_right N hL.pos))).comp
        (hN a ha L hL (k - 1) N ρ hm h0 h1).1

/-- A near-trivial hypothesis at each step holds along the entire finite minimizing chain. -/
theorem MinimizerNearTrivialField.eventually_at_chain_steps (hN : MinimizerNearTrivialField)
    {a ρ : ℝ} (ha : 0 < a) {L : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) [HasColdData a L]
    (h0 : 0 < ρ) (h1 : ρ ≤ 1) (k n : ℕ) (hn : 0 < n) {P : (j m : ℕ) → TorusField m → Prop}
    (hP : ∀ j m, 2 * L ≤ m → ∀ᶠ U in 𝓝 (trivialField m), P j m U) : ∀ᶠ V in 𝓝 (trivialField (2 * L ^ n)), ∀ j <
    k, P j (torusSideBelow L (k - (j + 1)) (2 * L ^ n)) (minimizerBelow a ρ L k (k - (j + 1)) (2 * L ^ n) V) := by
  have hbase := Nat.mul_le_mul_left 2 (Nat.le_self_pow hn.ne' L)
  have hstep := (Filter.eventually_all_finset (Finset.range k)).2 fun j _ =>
    (hN.tendsto_minimizerBelow ha hL h0 h1 (k - (j + 1)) k _ hbase).eventually
      (hP j _ (hbase.trans (le_torusSideBelow hL.pos _ _)))
  exact hstep.mono fun V h j hj => h j (Finset.mem_range.2 hj)

def ChainLogRadiiAreStepLogRadii : Prop := ∀ (a ρ : ℝ) (L : ℕ), IsAdmissibleBlockingFactor L → ∀ k n : ℕ, 0 < n →
    ∀ (V : TorusField (2 * L ^ n)) (X : ChainPoint L n k), RepresentsMinimizerChain a ρ V X →
      logRadiusSum X = ∑ j : Fin k, ∑ c ∈ innerBonds (finiteCells (frameAtStep L n k j)) (frameAtStep L n k j).top,
          Real.log ‖contourAverage (fieldAboveFrame true a ρ 0 (topFieldAtStep a ρ L n k j V) 0) c‖

open ReferenceDensity

def ExcessHessianEqChartHessianAt (a ρ : ℝ) (F : BlockFrame) (V₀ : F.GaugeField F.top) : Prop :=
  ∃ M : (TopCoord F → ℝ) →ₗ[ℝ] (ChartCoord F → ℝ), ∀ (A : F.Site F.depth → Fin 4 → imaginaryQuaternions)
      (v : F.Site F.top → Fin 4 → imaginaryQuaternions) (x : ChartCoord F → ℝ)
      (γ : F.Site F.depth → imaginaryQuaternions),
      (∀ z : F.Cell, γ (cellCentre F.depth z) = 0) →
      (∀ i : ChartCoord F, imaginaryComponents (A i.1.1.1 i.1.1.2 : ℍ[ℝ]) i.2 = chartTangentCoords a ρ V₀ x i +
          imaginaryComponents (covariantDifference (stepMinimizer a ρ V₀) γ i.1.1) i.2 +
          M (topCoords v) i) →
      (∀ (i : TreeCoord F), imaginaryComponents (A i.1.1.1 i.1.1.2 : ℍ[ℝ]) i.2 =
        imaginaryComponents (covariantDifference (stepMinimizer a ρ V₀) γ i.1.1) i.2) →
      excessHessian a (stepMinimizer a ρ V₀)
          V₀ A v =
        dotProduct x (Matrix.mulVec (chartedHessian a ρ V₀ 0) x)

def ExcessHessianEqChartHessian : Prop := ∀ a : ℝ, 0 < a → ∀ L : ℕ, IsAdmissibleBlockingFactor L →
    ∀ [HasColdData a L] (t m : ℕ) (ρ : ℝ), 2 * L ≤ m → 0 < ρ → ρ ≤ 1 → ∀ᶠ V₀ in 𝓝 (trivialField m),
      let F := torusFrame L t m; let V := readAtLevel F F.top V₀
      SecondDerivExcessEnergyEqExcessHessianAt a ρ F V ∧
        (chartedHessian a ρ V 0).PosDef ∧ ExcessHessianEqChartHessianAt a ρ F V
end

def MinimizerRepresentsChainNearTrivial : Prop := ∀ a : ℝ, 0 < a → ∀ L : ℕ,
    Conventions.IsAdmissibleBlockingFactor L → ∀ [HasColdData a L] (k n : ℕ), 1 ≤ k → 0 < n → ∀ ρ : ℝ, 0 <
    ρ → ρ ≤ 1 → ∀ᶠ V in 𝓝 (TorusFields.trivialField (2 * L ^ n)), ∀ W : Edge L n k k → Matrices.ComplexMatrix2,
    RepresentsTorusField W V → ∃ X : ChainPoint L n k, IsMinimizerOver a W X ∧ RepresentsMinimizerChain a ρ V X

def FibreHessianSumOverSteps : Prop := ∀ a : ℝ, 0 < a → ∀ L : ℕ, Conventions.IsAdmissibleBlockingFactor L →
    ∀ [HasColdData a L] (k n : ℕ), 0 < n → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ᶠ V in 𝓝 (TorusFields.trivialField (2 * L ^ n)),
        (∀ j : Fin (k + 1), (chartHessianAtStep a ρ L n (k + 1) j V).PosDef) ∧
        ∀ W : Tower.Edge L n (k + 1) (k + 1) → Matrices.ComplexMatrix2, RepresentsTorusField W V →
        ∀ P : ChainPoint L n (k + 1), IsMinimizerOver a W P → RepresentsMinimizerChain a ρ V P →
          ∃ N : Matrix (ChainCoord L n (k + 1)) (ChainCoord L n (k + 1)) ℝ,
            (∀ e e', coordLevel e' ≤ coordLevel e → N e e' = 0) ∧
            (∀ (m : Fin (k + 1)) (i : TreeCoord (frameAtStep L n (k + 1) m)) e', N ⟨m, .inr i⟩ e' = 0) ∧
            ∀ (ξ : LinearMap.ker (topDeriv P))
              (x : (m : Fin (k + 1)) → ReferenceDensity.ChartCoord (frameAtStep L n (k + 1) m) → ℝ),
              IsChartPlusGauge a ρ V P x (transportCoords P (ξ : LevelForms L n (k + 1)) -
                Matrix.mulVec N (transportCoords P (ξ : LevelForms L n (k + 1)))) →
              fibreHessian a P ξ = ∑ m : Fin (k + 1), dotProduct (x m)
                (Matrix.mulVec (chartHessianAtStep a ρ L n (k + 1) m V) (x m))

def FibreHessianAfterGaugeChange : Prop := ∀ (a : ℝ) (L : ℕ), Conventions.IsAdmissibleBlockingFactor L →
    ∀ k n : ℕ, 1 ≤ k → 0 < n → ∀ X : ChainPoint L n k, IsCompactValued X → ChainLinearMapsAt X →
    ∀ μ : Tower.edgeFormSpace L n k k, IsTopMultiplier a X μ → ∀ ξ ℓ, restrictToTopLinear L n k ℓ =
    chainDriftMap X ξ → ∀ h : ξ + gaugeOrbitMap X ℓ ∈ LinearMap.ker (topDeriv X),
    fibreHessian a X ⟨_, h⟩ = gaugedFormValue a X μ ξ

theorem RepresentsAtLevel.value_at_coords {L n k j m l : ℕ}
    {W : Tower.Edge L n k j → Matrices.ComplexMatrix2} {V : TorusField m}
    (h : RepresentsAtLevel j W V) {F : BlockFrame} (hp : ∀ i, F.period l i = m) (x : F.Site l) (μ : Fin 4) :
    W (edgeOfCoords j (x, μ)) = SoftAverages.quaternionToMatrix ((readAtLevel F l V x μ : UnitQuaternion) : ℍ[ℝ]) := by
  have hv : levelVertexOfTorusSite (L := L) (n := n) (k := k) j
      (fun i => (siteCoords x i : ZMod m)) = PeriodicLattice.offsetSite 0 (siteCoords x) := by
    unfold levelVertexOfTorusSite; congr 1
    exact funext fun i => FrameTorusAction.cast_intCast_cast (hp i) (x i)
  simpa only [hv] using! h.2 (fun i => (siteCoords x i : ZMod m)) μ
theorem RepresentsMinimizerChain.level {a ρ : ℝ} {L n k j : ℕ} {V : TorusField (2 * L ^ n)} {X : ChainPoint L n k}
    (hR : RepresentsMinimizerChain a ρ V X) (hj : j < k) (b : (frameAtStep L n k j).Site
    (frameAtStep L n k j).depth × Fin 4) : levelField X j (edgeOfCoords j b) = SoftAverages.quaternionToMatrix
    ((fieldAboveFrame true a ρ 0 (topFieldAtStep a ρ L n k j V) 0 b.1 b.2 : UnitQuaternion) : ℍ[ℝ]) := by
  have hread := hR j hj.le
  have hs : k - j = (k - (j + 1)) + 1 := by omega
  rw [hs] at hread
  have step := MinimizersFormOneGaugeOrbit.minimizerBelow_succ a ρ L (k - (j + 1)) k (2 * L ^ n) V
  rw [show k - 1 - (k - (j + 1)) = j by omega] at step
  have hper (i) : (frameAtStep L n k j).period (frameAtStep L n k j).depth i =
      torusSideBelow L (k - (j + 1)) (2 * L ^ n) * L := by
    simp [BlockFrame.period, frameAtStep, torusFrame, sideAtStep]
  have hm : torusSideBelow L (k - (j + 1) + 1) (2 * L ^ n) = torusSideBelow L (k - (j + 1)) (2 * L ^ n) * L :=
    congrArg Sigma.fst step
  obtain ⟨x, μ⟩ := b
  refine (hread.value_at_coords (F := frameAtStep L n k j) (l := (frameAtStep L n k j).depth)
    (fun i => (hper i).trans hm.symm) x μ).trans ?_
  unfold readAtLevel; congr 2
  have eval := congrArg (fun W : Σ m, TorusField m => W.2 (fun i => (siteCoords x i : ZMod W.1)) μ) step
  refine eval.trans ?_
  show fieldAboveFrame true a ρ 0 (topFieldAtStep a ρ L n k j V) 0 _ μ = _; congr 1
  exact funext fun i => (congrArg (fun c : ℤ => (c : ZMod ((frameAtStep L n k j).period (frameAtStep L n k j).depth i)))
    (FrameTorusAction.cast_intCast_cast (hper i) (x i))).trans (ZMod.intCast_zmod_cast (x i))

open PeriodicLattice in
def Helix.axisIndex {L n k j : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) (hj : j ≤ k) :
    Fin 4 × Vertex L n k j ≃ PositiveEdge L n k j := by
  refine Equiv.ofBijective (fun x => ⟨Bond.forwardFrom x.2 x.1, ⟨x.1,by simp [Bond.forwardFrom]⟩⟩) ⟨?_,?_⟩
  · rintro ⟨μ,x⟩ ⟨ν,y⟩ h; have h' : Bond.forwardFrom x μ = Bond.forwardFrom y ν := congrArg Subtype.val h
    obtain rfl : x = y := congrArg Bond.source h'
    have ht := congrArg Bond.target h'; simp only [Bond.forwardFrom,add_right_inj] at ht
    exact Prod.ext (unitStep_injective_of_level hL.pos (by unfold levelDepth;omega) ht) rfl
  · refine fun ⟨b,μ,hμ⟩ => ⟨(μ,b.source),Subtype.ext ?_⟩; change Bond.forwardFrom b.source μ = b
    exact (show b = Bond.forwardFrom b.source μ from Bond.ext rfl (sub_eq_iff_eq_add'.mp hμ)).symm

namespace FrameEdges
variable {L n : ℕ}

def coordSite (d : ℤ) (z : Fin 4 → ℤ) : PeriodicLattice.Site L n d := PeriodicLattice.offsetSite 0 z
theorem coe_coordSite (d : ℤ) (z : Fin 4 → ℤ) (ν : Fin 4) :
    ((coordSite (L := L) (n := n) d z : PeriodicLattice.Site L n d) : PeriodicLattice.FourTorus L n) ν =
      (((z ν : ℝ) * PeriodicLattice.meshSize L d : ℝ) : AddCircle (PeriodicLattice.torusSide L n)) := by
  simpa [coordSite] using PeriodicLattice.offsetSite_coordinate (0 : PeriodicLattice.Site L n d) z ν
theorem coordSite_eq_iff {d : ℤ} {P : ℕ} (hs : PeriodicLattice.meshSize L d ≠ 0)
    (hP : (P : ℝ) * PeriodicLattice.meshSize L d = PeriodicLattice.torusSide L n) (z z' : Fin 4 → ℤ) :
    coordSite (L := L) (n := n) d z = coordSite d z' ↔ ∀ ν, (z ν : ZMod P) = (z' ν : ZMod P) := by
  rw [Subtype.ext_iff, funext_iff]; refine forall_congr' fun ν => ?_
  rw [coe_coordSite, coe_coordSite, TorusMetric.gridCast_eq_iff_modEq hs
    (by simpa using hP.symm : PeriodicLattice.torusSide L n = (((P : ℕ) : ℤ) : ℝ) * PeriodicLattice.meshSize L d),
    ZMod.intCast_eq_intCast_iff]
theorem exists_coordSite_eq (d : ℤ) (x : PeriodicLattice.Site L n d) : ∃ z : Fin 4 → ℤ, x = coordSite d z := by
  obtain ⟨z, hz⟩ := x.2; exact ⟨z, Subtype.ext (funext fun ν => by rw [coe_coordSite, hz ν])⟩
theorem unitStep_eq_coordSite (d : ℤ) (μ : Fin 4) : PeriodicLattice.unitStep L n d μ = coordSite d (Pi.single μ 1) := by
  simp [coordSite, PeriodicLattice.offsetSite,Pi.single_apply,ite_smul]
theorem coordSite_add (d : ℤ) (z z' : Fin 4 → ℤ) :
    coordSite (L := L) (n := n) d z + coordSite d z' = coordSite d (z + z') := by
  simp only [coordSite, PeriodicLattice.offsetSite, zero_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
variable {K : ℕ}
theorem meshSize_and_period (hL0 : 0 < L) {j : ℕ} (hj : j ≤ K) : PeriodicLattice.meshSize L
    (PeriodicLattice.levelDepth K j) ≠ 0 ∧ ((2 * L ^ (n + (K - j)) : ℕ) : ℝ) *
    PeriodicLattice.meshSize L (PeriodicLattice.levelDepth K j) = PeriodicLattice.torusSide L n := by
  refine ⟨by rw [Tower.meshSize_levelDepth]; exact (Tower.meshAt_pos_of_pos hL0 _ _).ne', ?_⟩
  rw [PeriodicLattice.AxialReversal.torusSide_eq_mul_meshSize hL0]
  have e : PeriodicLattice.levelDepth K j = ((K - j : ℕ) : ℤ) := by
    simp [PeriodicLattice.levelDepth, Nat.cast_sub hj]
  rw [e, ← Nat.cast_add,zpow_natCast]
  push_cast <;> rfl
theorem coordSite_frame_iff (hL0 : 0 < L) {j : ℕ} (hj : j ≤ K) {F : BlockFrame} {l : ℕ} (hper : ∀ ν, F.period l ν =
    2 * L ^ (n + (K - j))) (z w : Fin 4 → ℤ) : coordSite (L := L) (n := n) (PeriodicLattice.levelDepth K j) z =
    coordSite (PeriodicLattice.levelDepth K j) w ↔ (siteOfCoords l z : F.Site l) = siteOfCoords l w := by
  obtain ⟨hs, hP⟩ := meshSize_and_period (n := n) hL0 hj; rw [coordSite_eq_iff hs hP, funext_iff]
  refine forall_congr' fun ν => ?_
  change _ ↔ (z ν : ZMod (F.period l ν)) = (w ν : ZMod (F.period l ν)); rw [hper ν]
theorem siteOfCoords_coords {F : BlockFrame} {l : ℕ} (x : F.Site l) :
    siteOfCoords l (siteCoords x) = x := funext fun _ => ZMod.intCast_zmod_cast _
def liftSite (j : ℕ) {F : BlockFrame} {l : ℕ} (x : F.Site l) : Vertex L n K j :=
  coordSite (PeriodicLattice.levelDepth K j) (siteCoords x)
theorem liftSite_siteOfCoords (hL0 : 0 < L) {j : ℕ} (hj : j ≤ K) {F : BlockFrame} {l : ℕ} (hper : ∀ ν, F.period l ν =
    2 * L ^ (n + (K - j))) (z : Fin 4 → ℤ) : (liftSite (L := L) (n := n) (K := K) j (siteOfCoords l z : F.Site l)) =
    coordSite (PeriodicLattice.levelDepth K j) z := (coordSite_frame_iff hL0 hj hper _ _).mpr (siteOfCoords_coords _)
theorem liftSite_injective (hL0 : 0 < L) {j : ℕ} (hj : j ≤ K) {F : BlockFrame} {l : ℕ}
    (hper : ∀ ν, F.period l ν = 2 * L ^ (n + (K - j))) :
    Function.Injective (liftSite (L := L) (n := n) (K := K) j : F.Site l → Vertex L n K j) := fun ⦃x⦄ ⦃x'⦄ h => by
  simpa only [siteOfCoords_coords] using! (coordSite_frame_iff hL0 hj hper (siteCoords x) (siteCoords x')).mp h
theorem liftSite_surjective (hL0 : 0 < L) {j : ℕ} (hj : j ≤ K) {F : BlockFrame} {l : ℕ}
    (hper : ∀ ν, F.period l ν = 2 * L ^ (n + (K - j))) :
    Function.Surjective (liftSite (L := L) (n := n) (K := K) j : F.Site l → Vertex L n K j) := fun y => by
  obtain ⟨z, rfl⟩ := exists_coordSite_eq _ y; exact ⟨siteOfCoords l z, liftSite_siteOfCoords hL0 hj hper z⟩
theorem liftSite_add (hL0 : 0 < L) {j : ℕ} (hj : j ≤ K) {F : BlockFrame} {l : ℕ} (hper : ∀ ν,
    F.period l ν = 2 * L ^ (n + (K - j))) (x : F.Site l) (i : Fin 4) : liftSite (L := L) (n := n) (K := K) j
    (x + unitStep l i) = liftSite j x + PeriodicLattice.unitStep L n (PeriodicLattice.levelDepth K j) i := by
  rw [unitStep_eq_coordSite]; unfold liftSite
  rw [coordSite_add, coordSite_frame_iff hL0 hj hper, siteOfCoords_coords]; funext ν
  simp only [Pi.add_apply, Int.cast_add, siteCoords, ZMod.intCast_zmod_cast, unitStep, siteOfCoords]
variable {k j : ℕ}
def scaledCoords (L : ℕ) (w : Fin 4 → ℤ) : Fin 4 → ℤ := fun ν => (L : ℤ) * w ν
theorem meshSize_succ (hL : 0 < L) : PeriodicLattice.meshSize L (PeriodicLattice.levelDepth k (j + 1)) =
      L * PeriodicLattice.meshSize L (PeriodicLattice.levelDepth k j) := by
  rw [Tower.meshSize_levelDepth,Tower.meshSize_levelDepth,Tower.meshAt_eq_pow_mul_of_le hL (Nat.le_succ j),
    show j.succ - j = 1 by omega,pow_one]
theorem coe_coarse (hL : 0 < L) (w : Fin 4 → ℤ) :
    ((coordSite (L := L) (n := n) (PeriodicLattice.levelDepth k (j + 1)) w :
        PeriodicLattice.Site L n (PeriodicLattice.levelDepth k (j + 1))) : PeriodicLattice.FourTorus L n) =
      (coordSite (L := L) (n := n) (PeriodicLattice.levelDepth k j) (scaledCoords L w) :
        PeriodicLattice.Site L n (PeriodicLattice.levelDepth k j)) := funext fun ν => by
  rw [coe_coordSite, coe_coordSite, meshSize_succ hL]
  suffices (w ν : ℝ) * ((L : ℝ) * PeriodicLattice.meshSize L (PeriodicLattice.levelDepth k j)) =
      ((scaledCoords L w ν : ℤ) : ℝ) * PeriodicLattice.meshSize L (PeriodicLattice.levelDepth k j) by rw [this]
  · simp [scaledCoords]; ring
theorem positive (L n k j : ℕ) {F : BlockFrame} {l : ℕ} (b : F.Site l × Fin 4) :
    (edgeOfCoords (L := L) (n := n) (k := k) j b).IsPositivelyOriented :=
  ⟨b.2, by simp [edgeOfCoords, PeriodicLattice.Bond.forwardFrom]⟩

def positiveEdgeEquiv (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    {j : ℕ} (hj : j ≤ K) {F : BlockFrame} {l : ℕ} (hper : ∀ i, F.period l i = 2 * L ^ (n + (K - j))) :
    F.Site l × Fin 4 ≃ PositiveEdge L n K j :=
  let e : F.Site l ≃ Vertex L n K j := Equiv.ofBijective (liftSite j)
    ⟨liftSite_injective hL.pos hj hper,liftSite_surjective hL.pos hj hper⟩
  (Equiv.prodComm _ _).trans ((Equiv.prodCongr (Equiv.refl _) e).trans (Helix.axisIndex hL hj))
end FrameEdges

open PeriodicLattice

theorem forward_of_positive {L n k j : ℕ} (b : PositiveEdge L n k j) :
    ∃ z μ, b.1 = Bond.forwardFrom (FrameEdges.coordSite (levelDepth k j) z) μ := by
  rcases b with ⟨b, μ, hμ⟩
  obtain ⟨z, hz⟩ := FrameEdges.exists_coordSite_eq _ b.source
  exact ⟨z, μ, Bond.ext hz ((sub_eq_iff_eq_add'.mp hμ).trans (congrArg (· + _) hz))⟩

theorem positiveEdge_representation {L n k j : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) (hj : j ≤ k)
    (b : PositiveEdge L n k j) : ∃ z : TorusSite (torusSideBelow L (k - j) (2 * L ^ n)), ∃ μ : Fin 4,
      b.1 = Bond.forwardFrom (levelVertexOfTorusSite j z) μ := by
  obtain ⟨w, μ, hw⟩ := forward_of_positive b
  let m := torusSideBelow L (k - j) (2 * L ^ n)
  have hm : m = 2 * L ^ (n + (k - j)) := by
    unfold m; rw [MinimizersFormOneGaugeOrbit.torusSideBelow_eq, pow_add, mul_assoc]
  obtain ⟨hs, hp⟩ := FrameEdges.meshSize_and_period (n := n) hL.pos hj; rw [← hm] at hp
  refine ⟨(fun i => (w i : ZMod m)), μ, hw.trans (congrArg (fun x => Bond.forwardFrom x μ) ?_)⟩
  exact (FrameEdges.coordSite_eq_iff hs hp w (fun i => ((w i : ZMod m).cast : ℤ))).mpr
    fun i => (ZMod.intCast_zmod_cast _).symm
end
end YangMills.Construction.RunningCouplingSlope
