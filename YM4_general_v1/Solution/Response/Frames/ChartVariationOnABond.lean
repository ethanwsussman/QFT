import Solution.Minimizers.Chains.BoundedDifferences  import Solution.Polymers.Contours.CutOnTheQuaternionsProof  set_option autoImplicit false
namespace YangMills.Construction.Estimates  open MeasureTheory ColdStepAtMirrorFrames
def cutoffDerivBoundsStatement : Prop := ∀ (ρ : ℝ) (p : ℝ → ℝ), 0 < ρ → IsCutoff ρ p → (∀ u, 0 < u → u < ρ → 0 ≤ deriv p u) ∧ (∀ u, 0 < u → u < 5 * ρ / 8 → ∀ j : ℕ, 1 ≤ j → iteratedDeriv j p u = 0) ∧ ∀ j : ℕ, 1 ≤ j → ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ u, 0 < u → u < ρ → |iteratedDeriv j p u| ≤ C * (1 + (ρ - u)⁻¹) ^ k
end YangMills.Construction.Estimates  noncomputable section  section  open scoped Quaternion  open YangMills.Construction.BlockAverages MeasureTheory  namespace YangMills.Construction.ColdStepAtMirrorFrames  variable {F : BlockFrame}
def stepFrame (star : Bool) (a ρA : ℝ) (m : ℕ) (b : F.Site F.depth × Fin 4) (V : F.GaugeField F.top) : imaginaryQuaternions := if star then minimizingBondCoordinate a ρA (finiteCells F) b V else bondFrameCoord a ρA m b V
def chartedEnergy (a : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) : ℝ := blockEnergy a (finiteCells F) F.depth (chartedField w V) V
def ancestorSite (l : ℕ) {j : ℕ} (x : F.Site j) : F.Site l := siteOfCoords l fun i => (siteCoords x i + ((F.blockSide : ℤ) ^ (l - j) - 1) / 2) / (F.blockSide : ℤ) ^ (l - j)
def chainActionBelow (a : ℝ) (S : Finset F.Cell) (X : F.FieldChain) : ℝ := wilsonAction S (X 0) + a * ∑ j ∈ Finset.range F.depth, ∑ c ∈ innerBonds S (j + 1), blockFit (X j) (X (j + 1)) c
def IsMinimizingChainBelow (a : ℝ) (S : Finset F.Cell) (W : F.GaugeField F.depth) (X : F.FieldChain) : Prop := X F.depth = W ∧ ∀ X' : F.FieldChain, X' F.depth = W → chainActionBelow a S X ≤ chainActionBelow a S X'
open Classical in
def chainSiteShare (a : ℝ) (S : Finset F.Cell) (y : F.Site F.depth) (X : F.FieldChain) : ℝ := ∑ p ∈ innerPlaquettes S 0, (∑ x ∈ plaquetteCorners p, if ancestorSite F.depth x = y then (1 / 4 : ℝ) else 0) * (1 - ((plaquetteHolonomy (X 0) p : UnitQuaternion) : ℍ[ℝ]).re) + a * ∑ j ∈ Finset.range F.depth, ∑ c ∈ innerBonds S (j + 1), ((if ancestorSite F.depth c.1 = y then (1 / 2 : ℝ) else 0) + (if ancestorSite F.depth (c.1 + unitStep (j + 1) c.2) = y then (1 / 2 : ℝ) else 0)) * blockFit (X j) (X (j + 1)) c
open Classical in
def minimalSiteShare (a : ℝ) (y : F.Site F.depth) (W : F.GaugeField F.depth) : ℝ := if h : ∃ X, IsMinimizingChainBelow a (finiteCells F) W X then
    chainSiteShare a (finiteCells F) y h.choose else 0
open Classical in
def cellEnergyShare (a : ℝ) (Y : F.Cell) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) : ℝ := (∑ y ∈ (sitesOfCells (finiteCells F) F.depth).filter fun y => enclosingCell y = Y, minimalSiteShare a y (chartedField w V)) + a / 2 * ∑ c ∈ (innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y ∨ c.1 + unitStep F.top c.2 = Y), blockFit (chartedField w V) V c
def coordsAboveFrame (star : Bool) (a ρA : ℝ) (m : ℕ) (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) : F.Site F.depth → Fin 4 → imaginaryQuaternions := fun x i => stepFrame star a ρA m (x, i) V + stepCoordinates η x i
def fieldAboveFrame (star : Bool) (a ρA : ℝ) (m : ℕ) (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) : F.GaugeField F.depth := chartedField (coordsAboveFrame star a ρA m V η) V
def haarRadialDensity (u : ℝ) : ℝ := if u < Real.pi then (Real.sinc u) ^ 2 / (2 * Real.pi ^ 2) else 0
def haarLogRatio (w : imaginaryQuaternions) : ℝ := Real.log (haarRadialDensity ‖w‖ / haarRadialDensity 0)
def chartedSlope (a : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) (b : F.Site F.depth × Fin 4) (e : imaginaryQuaternions) : ℝ := deriv (fun u : ℝ => chartedEnergy a (Function.update w b.1 (Function.update (w b.1) b.2 (w b.1 b.2 + u • e))) V) 0
def frameDensity (star : Bool) (a ρA x : ℝ) (m : ℕ) (Y : F.Cell) (V : F.GaugeField F.top) : ℝ := - x * (cellEnergyShare a Y (fun z i => stepFrame star a ρA m (z, i) V) V - minimalCellShare a (finiteCells F) Y V)
end YangMills.Construction.ColdStepAtMirrorFrames  end  namespace YangMills.Construction  open BlockAverages  namespace ColdStepAtMirrorFrames  variable {F : BlockFrame}
def chordBondDist (F : BlockFrame) (b b' : FrameChordBond F) : ℝ := cellSupDist (enclosingCell b.1.1) (enclosingCell b'.1.1)
theorem frameChord_pseudoMetric : IsPseudoMetricOnBonds (chordBondDist F) where
  self b := by simp [chordBondDist, BlockLines.cellSupDist_self]
  symm b b' := by simp only [chordBondDist]; rw [BlockLines.cellSupDist_comm]
  triangle b b' b'' := by unfold chordBondDist; exact_mod_cast BlockLines.cellSupDist_le_add _ _ _
def thirdDerivAlong {ι : Type} [Fintype ι] (Ψ : BondField ι → ℝ) (η u v z : BondField ι) : ℝ := fderiv ℝ (fun ζ => secondDerivAlong Ψ ζ u v) η z
def chartedEnergyAt (a : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) : ℝ := chartedEnergy a (fun x i => w x i + stepCoordinates η x i) V
end ColdStepAtMirrorFrames  end YangMills.Construction  end  section  noncomputable section  namespace YangMills.Construction.ConvexObservables  end YangMills.Construction.ConvexObservables  namespace YangMills.Construction.Cumulants  open BlockAverages ColdStepAtMirrorFrames
def sizeConstantSum (Cq : ℕ → ℝ) (M : ℕ) : ℝ := 1 + ∑ q ∈ Finset.range (2 * M + 1), Cq q
theorem le_sizeConstantSum {C : ℕ → ℝ} (hC : ∀ q, 0 ≤ C q) {q M : ℕ} (h : q ≤ 2 * M) : C q ≤ sizeConstantSum C M := (Finset.single_le_sum (f := C) (fun q _ => hC q) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).trans (le_add_of_nonneg_left zero_le_one)
end YangMills.Construction.Cumulants  namespace YangMills.Construction.ResponseInTheExpansion.SecondOrderSlotMean  open BlockAverages ColdStepAtMirrorFrames Cumulants ConvexObservables  variable {F : BlockFrame} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem one_le_sizeConstantSum {C : ℕ → ℝ} (hC : ∀ q, 0 ≤ C q) (M : ℕ) : 1 ≤ sizeConstantSum C M := le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => hC q)
end YangMills.Construction.ResponseInTheExpansion.SecondOrderSlotMean  namespace YangMills.Construction  namespace IteratedDerivative.MixedDerivAlong
-- Smooth
end IteratedDerivative.MixedDerivAlong  end YangMills.Construction  end  open MeasureTheory YangMills.Construction.ColdStepAtMirrorFrames  namespace YangMills.Construction.ConvexObservables
theorem aestronglyMeasurable_of_continuousOn_ae_open {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E} {O : Set E} (hO : IsOpen O) (hae : ∀ᵐ x ∂ν, x ∈ O) {f : E → ℝ} (hf : ContinuousOn f O) : AEStronglyMeasurable f ν := by have h := hf.aestronglyMeasurable (μ := ν) hO.measurableSet; rwa [Measure.restrict_eq_self_of_ae_mem hae] at h
end YangMills.Construction.ConvexObservables  end  noncomputable section  section  open scoped Topology  open YangMills.Construction.BlockAverages  open scoped Quaternion  open Set Filter Topology  namespace YangMills.Construction.ColdStepAtMirrorFrames  variable {F : BlockFrame}
def IsBlockTorus (L : ℕ) (F : BlockFrame) : Prop := F.blockSide = L ∧ IsLargeCubicTorus F
def torusCoordinate (a ρ : ℝ) (b : F.Site F.depth × Fin 4) (V : F.GaugeField F.top) : imaginaryQuaternions := minimizingBondCoordinate a ρ (finiteCells F) b V
def torusMinimizingField (a ρ : ℝ) (V : F.GaugeField F.top) : F.GaugeField F.depth := chartedField (minimizingCoordinates a (finiteCells F) V ρ) V
def contourHolonomyDefect (W : F.GaugeField F.depth) (V : F.GaugeField F.top) (c : F.Site F.top × Fin 4) (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) : ℍ[ℝ] := ((pathHolonomy W (refineSite c.1) (bondContour F.blockSide h π c.2) * (V c.1 c.2)⁻¹ : UnitQuaternion) : ℍ[ℝ])
def IsFineBondWithinRadius (Y : F.Cell) (r : ℕ) (h o : Fin 4 → ℤ) (i : Fin 4) : Prop := o ∈ centredCube F.blockSide ∧ fineBondAt Y h o i ∈ chordBonds (finiteCells F) ∧ WithinRadius r h ∧ cellSupDist Y (enclosingCell (fineBondAt Y h o i).1) ≤ r ∧ cellSupDist Y (enclosingCell ((fineBondAt Y h o i).1 + unitStep F.depth i)) ≤ r
def HasSmallCoordinatesAndContours (a ρ C s : ℝ) (V : F.GaugeField F.top) : Prop := (∀ b ∈ chordBonds (finiteCells F), ‖torusCoordinate a ρ b V‖ ≤ C * s) ∧ ∀ (c : F.Site F.top × Fin 4) (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)), h ∈ centredCube F.blockSide → ‖contourHolonomyDefect (torusMinimizingField a ρ V) V c h π - 1‖ ≤ C * s ∧ 1 - C * s ≤ ‖contourAverage (torusMinimizingField a ρ V) c‖
def HasCoordinateDerivativeDecay (a ρ κ₂ : ℝ) (Kk : ℕ → ℝ) (V : F.GaugeField F.top) : Prop := ∀ b ∈ chordBonds (finiteCells F), ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k → AreUnitVectors X → ‖bondDeriv (torusCoordinate a ρ b) V c X‖ ≤ Kk k * Real.exp (-(κ₂ * bondListDistance (enclosingCell b.1) c))
structure ComparesMinimizers (a ρ δ₂ K s : ℝ) (Kk : ℕ → ℝ) {F' : BlockFrame} (V : F.GaugeField F.top)
    (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ) : Prop where
  coordinates : ∀ (h o : Fin 4 → ℤ) (i : Fin 4), IsFineBondWithinRadius Y r h o i → ‖(torusCoordinate a ρ (fineBondAt Y h o i) V : ℍ[ℝ]) - torusCoordinate a ρ (fineBondAt Y' h o i) V'‖ ≤ K * s * Real.exp (-(δ₂ * ((r : ℝ) - cellSupDist Y (enclosingCell (fineBondAt Y h o i).1))))
  firstDerivative : ∀ (i : Fin 4) (X : Fin 1 → imaginaryQuaternions), AreUnitVectors X → |bondDeriv (minimalAction a (finiteCells F) F.top) V (fun _ => (Y, i)) X - bondDeriv (minimalAction a (finiteCells F') F'.top) V' (fun _ => (Y', i)) X| ≤ K * s * Real.exp (-(δ₂ * r))
  coordinateDerivatives : ∀ (h o : Fin 4 → ℤ) (i : Fin 4) (k : ℕ) (e : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions), IsFineBondWithinRadius Y r h o i → 1 ≤ k → k ≤ 3 → (∀ l, BondWithinRadius r (e l)) → AreUnitVectors X → ‖bondDeriv (torusCoordinate a ρ (fineBondAt Y h o i)) V (bondsAt Y e) X - bondDeriv (torusCoordinate a ρ (fineBondAt Y' h o i)) V' (bondsAt Y' e) X‖ ≤ Kk 3 * Real.exp (-(δ₂ / 2 * ((r : ℝ) - cellSupDist Y (enclosingCell (fineBondAt Y h o i).1))))
def ClassicalEstimatesHold (a : ℝ) (L : ℕ) (ρ s₀ δ₂ κ₂ K C : ℝ) (Kk : ℕ → ℝ) : Prop := (0 < ρ ∧ ρ ≤ 1 ∧ 0 < s₀ ∧ 0 < δ₂ ∧ 2 ^ 6 * δ₂ ≤ κ₂ ∧ 0 < K ∧ 1 ≤ C ∧ ∀ k, 0 < Kk k) ∧ ∀ (F : BlockFrame) (s : ℝ) (V : F.GaugeField F.top), IsBlockTorus L F → 0 < s → s ≤ s₀ → IsSmallCurvature s V → IsMinimizingChart a (finiteCells F) V ρ (minimizingCoordinates a (finiteCells F) V ρ) ∧ HasSmallCoordinatesAndContours a ρ C s V ∧ HasCoordinateDerivativeDecay a ρ κ₂ Kk V ∧ ∀ (F' : BlockFrame) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ), IsBlockTorus L F' → F'.depth = F.depth → IsSmallCurvature s V' → AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r → ComparesMinimizers a ρ δ₂ K s Kk V V' Y Y' r
structure ColdChainParameters where
  δ₁ : ℝ
  δ' : ℝ
  lam : ℝ
  ρA : ℝ
  σA : ℝ
  cg : ℝ
  s₀ : ℝ
  δ₂ : ℝ
  κ₂ : ℝ
  K : ℝ
  C : ℝ
  N : ℕ → ℝ
  N' : ℕ → ℝ
  Kk : ℕ → ℝ
structure ColdChainParameters.EstimatesAt (c : ColdChainParameters) (a s : ℝ) (V : F.GaugeField F.top) : Prop where
  minimizer : HasColdMinimizer a c.ρA (c.N 0) s (finiteCells F) V
  hessian : HasCoerciveHessian a c.lam c.ρA c.σA (finiteCells F) V
  cellShares : HasRegularCellShares a c.δ₁ s c.N (finiteCells F) V
  coordinates : HasRegularCoordinates a c.δ₁ c.ρA c.N (finiteCells F) V
  locality : ∀ (F' : BlockFrame) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ), F'.blockSide = F.blockSide → F'.depth = F.depth → IsLargeCubicTorus F' → IsSmallCurvature s V' → AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r → HasComparableCellShares a c.δ₁ s c.N (finiteCells F) V (finiteCells F') V' Y Y' r ∧ HasComparableCoordinates a c.δ₁ c.ρA s c.N (finiteCells F) V (finiteCells F') V' Y Y' r
structure ColdChainParameters.Admissible (c : ColdChainParameters) (a : ℝ) (L : ℕ) : Prop where
  positivity : 0 < c.δ₁ ∧ 0 < c.δ' ∧ 0 < c.lam ∧ 0 < c.σA ∧ 0 < c.cg ∧ (∀ k, 0 < c.N k) ∧ ∀ k, 0 < c.N' k
  inequalities : c.δ₁ ≤ 1 / 8 ∧ 2 ^ 6 * c.δ₂ ≤ c.δ₁ ∧ 16 * c.s₀ ≤ c.σA ∧ 2 * c.C * c.s₀ ≤ c.ρA ∧ 2 * c.C * c.s₀ ≤ 1 / 16 ∧ 64 * (L : ℝ) * c.C * c.s₀ ≤ 1
  estimates : ∀ (F : BlockFrame) (s : ℝ) (V : F.GaugeField F.top), IsBlockTorus L F → 0 < s → s ≤ c.σA → IsSmallCurvature s V → c.EstimatesAt a s V
  classical : ClassicalEstimatesHold a L c.ρA c.s₀ c.δ₂ c.κ₂ c.K c.C c.Kk
end YangMills.Construction.ColdStepAtMirrorFrames  namespace YangMills.Construction.ColdStepAtMirrorFrames
structure StepParameters where
  a : ℝ
  L : ℕ
  chainParams : ColdChainParameters
  Ct : ℝ
  κ : ℝ
  η₃ : ℝ
  blockIndex : ℕ
  σ : ℝ
  p : ℝ → ℝ
  Cs : ℝ
  E : ℝ
  n₀ : ℕ
  CE : ℝ
  coupling : ℝ
def StepParameters.decayRate (T : StepParameters) : ℝ := T.κ / 2 ^ 10
def StepParameters.ballRadius (T : StepParameters) : ℝ := T.σ / 64
structure StepParameters.IsOrdered (T : StepParameters) : Prop where
  one_le_a : 1 ≤ T.a
  odd_L : Odd T.L
  chain_admissible : T.chainParams.Admissible T.a T.L
  κ_pos : 0 < T.κ
  η₃_pos : 0 < T.η₃
  η₃_le_one : T.η₃ ≤ 1
  σ_pos : 0 < T.σ
  cutoff : IsCutoff (T.σ / 64) T.p
  one_le_E : 1 ≤ T.E
def EventuallyInParameters (P : StepParameters → Prop) : Prop := ∀ a : ℝ, 1 ≤ a → ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∀ c : ColdChainParameters, c.Admissible a L → ∃ Ct₀ : ℝ, ∀ Ct : ℝ, Ct₀ ≤ Ct → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η₃ : ℝ, 0 < η₃ → η₃ ≤ 1 → η₃ ≤ η₀ → ∃ N₀ : ℕ, ∀ blockIndex : ℕ, N₀ ≤ blockIndex → ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∀ p : ℝ → ℝ, IsCutoff (σ / 64) p → ∃ C₀ : ℝ, ∀ Cs : ℝ, C₀ ≤ Cs → ∀ E : ℝ, 1 ≤ E → ∃ m₀ : ℕ, ∀ n₀ : ℕ, m₀ ≤ n₀ → ∃ C₁ : ℝ, ∀ CE : ℝ, C₁ ≤ CE → ∃ g₀ : ℝ, ∀ coupling : ℝ, g₀ ≤ coupling → P ⟨a, L, c, Ct, κ, η₃, blockIndex, σ, p, Cs, E, n₀, CE, coupling⟩
theorem EventuallyInParameters.of_floors {P : StepParameters → Prop} (Cs : ℝ → ℝ) (n : ℕ) (g : ℝ) (h : ∀ T, T.IsOrdered → Cs T.Ct ≤ T.Cs → n ≤ T.n₀ → g ≤ T.coupling → P T) : EventuallyInParameters P := fun a ha => by exact ⟨0, fun L hL _ c hc => ⟨0, fun Ct _ => ⟨1, one_pos, fun κ hκ _ => ⟨1, one_pos, fun η hη hη1 _ => ⟨0, fun _ _ => ⟨1, one_pos, fun σ hσ _ p hp => ⟨Cs Ct, fun _ hCs E hE => ⟨n, fun _ hn => ⟨0, fun _ _ => ⟨g, fun _ hg => h _ ⟨ha, hL, hc, hκ, hη, hη1, hσ, hp, hE⟩ hCs hn hg⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem EventuallyInParameters.size_floor (n : ℕ) : EventuallyInParameters fun T => n ≤ T.n₀ := .of_floors (fun _ => 0) n 0 fun _ _ _ hn _ => hn
/-- The order of the filter binds is the order in which the scale parameters are chosen. -/ noncomputable def stepParameterFilter : Filter StepParameters := (𝓟 (Ici (1 : ℝ))).bind fun a => (atTop ⊓ 𝓟 {L : ℕ | Odd L}).bind fun L => (𝓟 {c : ColdChainParameters | c.Admissible a L}).bind fun c => atTop.bind fun Ct => (𝓝[>] (0 : ℝ)).bind fun κ => (𝓝[>] (0 : ℝ) ⊓ 𝓟 (Iic 1)).bind fun η => atTop.bind fun n => (𝓝[>] (0 : ℝ)).bind fun σ => (𝓟 {p | IsCutoff (σ / 64) p}).bind fun p => atTop.bind fun Cs =>
  (𝓟 (Ici (1 : ℝ))).bind fun E =>
  atTop.bind fun n₀ =>
  atTop.bind fun CE =>
  atTop.map fun g => ⟨a, L, c, Ct, κ, η, n, σ, p, Cs, E, n₀, CE, g⟩
private theorem eventually_large_odd (P : ℕ → Prop) : (∀ᶠ L in atTop ⊓ 𝓟 {L : ℕ | Odd L}, P L) ↔ ∃ b, ∀ L, Odd L → b ≤ L → P L := by rw [eventually_inf_principal, eventually_atTop]; exact exists_congr fun b => forall_congr' fun L => forall_comm
private theorem eventually_small (P : ℝ → Prop) : (∀ᶠ x in 𝓝[>] (0 : ℝ), P x) ↔ ∃ b, 0 < b ∧ ∀ x, 0 < x → x ≤ b → P x := by rw [(nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff]; simp only [mem_Ioc, and_imp]
private theorem eventually_small_le_one (P : ℝ → Prop) : (∀ᶠ x in 𝓝[>] (0 : ℝ) ⊓ 𝓟 (Iic 1), P x) ↔ ∃ b, 0 < b ∧ ∀ x, 0 < x → x ≤ 1 → x ≤ b → P x := by rw [eventually_inf_principal, eventually_small]; exact exists_congr fun b => and_congr_right fun _ => forall_congr' fun x => forall_congr' fun _ => forall_comm
theorem eventuallyInParameters_iff {P : StepParameters → Prop} : EventuallyInParameters P ↔ ∀ᶠ T in stepParameterFilter, P T := by simp only [stepParameterFilter, eventually_bind, eventually_map, eventually_large_odd, eventually_small_le_one, eventually_small, eventually_principal, eventually_atTop, Set.mem_ofPred_eq, mem_Ici, EventuallyInParameters]
end YangMills.Construction.ColdStepAtMirrorFrames  end  namespace YangMills.Construction  open YangMills.Construction.BlockAverages  namespace ColdStepAtMirrorFrames  variable {F : BlockFrame}
abbrev ChartDirection (F : BlockFrame) : Type := (F.Site F.depth × Fin 4 × imaginaryQuaternions) ⊕ (F.Site F.top × Fin 4 × imaginaryQuaternions)
def directionCell : ChartDirection F → F.Cell
  | .inl p => enclosingCell p.1
  | .inr p => p.1
def directionVector : ChartDirection F → imaginaryQuaternions
  | .inl p => p.2.2
  | .inr p => p.2.2
def directionCoordinate (q : ChartDirection F) (x : F.Site F.depth) (i : Fin 4) : imaginaryQuaternions := match q with
  | .inl p => if p.1 = x ∧ p.2.1 = i then p.2.2 else 0
  | .inr _ => 0
def directionMove (q : ChartDirection F) (y : F.Site F.top) (i : Fin 4) : imaginaryQuaternions := match q with
  | .inl _ => 0
  | .inr p => if p.1 = y ∧ p.2.1 = i then p.2.2 else 0
def chartRestriction (a : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) {k : ℕ} (q : Fin k → ChartDirection F) (σ : Fin k → ℝ) : ℝ := chartedEnergy a (fun x i => w x i + ∑ l, σ l • directionCoordinate (q l) x i) (leftTranslate (fun y i => ∑ l, σ l • directionMove (q l) y i) V)
def chartMixedDeriv (a : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) {k : ℕ} (q : Fin k → ChartDirection F) : ℝ := iteratedFDeriv ℝ k (chartRestriction a w V q) 0 fun l => Pi.single l 1
def directionDiameter {k : ℕ} (q : Fin k → ChartDirection F) : ℕ := Finset.univ.sup fun l : Fin k => Finset.univ.sup fun l' : Fin k => cellSupDist (directionCell (q l)) (directionCell (q l'))
structure IsAdmissibleChartPoint (L : ℕ) (σ : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) : Prop where
  coord_small : ∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2‖ ≤ 1 / (64 * (L : ℝ))
  small_curvature : IsSmallCurvature σ (chartedField w V)
def ChartEnergyKernelBound : Prop := ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a → Odd L → 2 ^ 40 ≤ L → c.Admissible a L → ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧ ∀ (F : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top), IsBlockTorus L F → IsAdmissibleChartPoint L c.σA w V → ∀ (k : ℕ) (q : Fin k → ChartDirection F), AnalyticAt ℝ (chartRestriction a w V q) 0 ∧ (2 ≤ k → (∀ l, ‖directionVector (q l)‖ = 1) → |chartMixedDeriv a w V q| ≤ C k * Real.exp (-(c.δ₁ * directionDiameter q)))
end ColdStepAtMirrorFrames  end YangMills.Construction  end  namespace YangMills.Construction  open BlockAverages  namespace ColdStepAtMirrorFrames.ExponentConvexity  open scoped Classical
noncomputable def imaginaryCLM : BondVector →L[ℝ] imaginaryQuaternions := _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondImaginaryIsometry.toLinearIsometry.toContinuousLinearMap
theorem imaginaryCLM_apply (v : BondVector) : imaginaryCLM v = toImaginary v := rfl
theorem norm_imaginaryCLM (v : BondVector) : ‖imaginaryCLM v‖ = ‖v‖ := _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondImaginaryIsometry.norm_map v
variable {F : BlockFrame}
abbrev ChordBond (F : BlockFrame) : Type := ↥(chordBonds (finiteCells F))
theorem stepCoordinates_smul_bondVariation (b : ChordBond F) (e : BondVector) (u : ℝ) (x : F.Site F.depth) (i : Fin 4) : stepCoordinates (u • (bondVariation b e : StepVariable (finiteCells F))) x i = if (x, i) = b.1 then u • imaginaryCLM e else 0 := by
  unfold stepCoordinates; split
  · simp only [Pi.smul_apply, bondVariation, Pi.single_apply, Subtype.ext_iff]
    split <;> simp [← imaginaryCLM_apply]
  · rename_i h; exact (if_neg (show (x, i) ≠ b.1 from fun h' => h (h'.symm ▸ b.2))).symm
theorem stepCoordinates_bondDirection (b : ChordBond F) (e : BondVector) (x : F.Site F.depth) (i : Fin 4) : stepCoordinates (bondVariation b e : StepVariable (finiteCells F)) x i = directionCoordinate (.inl (b.1.1, b.1.2, toImaginary e) : ChartDirection F) x i := by simpa only [one_smul, directionCoordinate, imaginaryCLM_apply, Prod.ext_iff, eq_comm] using stepCoordinates_smul_bondVariation b e 1 x i
theorem add_stepCoordinates_eq_update (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (b : ChordBond F) (e : BondVector) (u : ℝ) : (fun x i => w x i + stepCoordinates (u • (bondVariation b e : StepVariable (finiteCells F))) x i) = Function.update w b.1.1 (Function.update (w b.1.1) b.1.2 (w b.1.1 b.1.2 + u • imaginaryCLM e)) := by
  obtain ⟨⟨y, j⟩, hy⟩ := b; funext x i
  by_cases hx : x = y <;> by_cases hi : i = j <;> simp [stepCoordinates_smul_bondVariation,hx,hi]
theorem bondPartialDeriv_eq_chartedSlope {a : ℝ} {w : F.Site F.depth → Fin 4 → imaginaryQuaternions} {V : F.GaugeField F.top} (hA : DifferentiableAt ℝ (chartedEnergyAt a w V) 0) (b : ChordBond F) (e : BondVector) : bondPartialDeriv (chartedEnergyAt a w V) b 0 e = chartedSlope a w V b.1 (imaginaryCLM e) := by rw [bondPartialDeriv, ← hA.lineDeriv_eq_fderiv]; simp only [lineDeriv, zero_add, chartedEnergyAt, add_stepCoordinates_eq_update, chartedSlope]
end ColdStepAtMirrorFrames.ExponentConvexity  namespace ColdStepAtMirrorFrames.ChartEnergyRows  open ExponentConvexity (ChordBond imaginaryCLM)  variable {F : BlockFrame}
noncomputable def bondDirection (b : ChordBond F) (e : BondVector) : ChartDirection F := .inl (b.1.1, b.1.2, imaginaryCLM e)
theorem chartRestriction_bondDirection {k : ℕ} (a : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) (b : Fin k → ChordBond F) (e : Fin k → BondVector) (σ : Fin k → ℝ) : chartRestriction a w V (fun l => bondDirection (b l) (e l)) σ = chartedEnergyAt a w V (∑ l, σ l • (bondVariation (b l) (e l) : StepVariable (finiteCells F))) := by
  simp only [chartRestriction, chartedEnergyAt, (show leftTranslate (fun y i => ∑ l, σ l • directionMove (bondDirection (b l) (e l)) y i) V = V from
    funext fun y => funext fun i => by simp [leftTranslate, bondDirection, directionMove, BlockAverages.expUnit_at_zero])]; congr 1; funext x i
  change _ = w x i + stepCoordinateMap (finiteCells F) x i (∑ l, σ l • bondVariation (b l) (e l)); rw [map_sum]; congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul]; exact congrArg (σ l • ·) (ExponentConvexity.stepCoordinates_bondDirection (b l) (e l) x i).symm
theorem contDiffAt_chartedEnergyAt {a : ℝ} {w : F.Site F.depth → Fin 4 → imaginaryQuaternions} {V : F.GaugeField F.top} (h : ∀ (k : ℕ) (q : Fin k → ChartDirection F), AnalyticAt ℝ (chartRestriction a w V q) 0) : ContDiffAt ℝ 3 (chartedEnergyAt a w V) 0 := by
  set en := Fintype.equivFin (ChordBond F × Fin 3) with hen; set N := Fintype.card (ChordBond F × Fin 3) with hN; set b : Fin N → ChordBond F := fun l => (en.symm l).1 with hb; set e : Fin N → BondVector := fun l => EuclideanSpace.single (en.symm l).2 1 with he; have h1 := (h N fun l => bondDirection (b l) (e l)).contDiffAt (n := 3)
  set tau : StepVariable (finiteCells F) →L[ℝ] (Fin N → ℝ) := ContinuousLinearMap.pi fun l => (EuclideanSpace.proj (𝕜 := ℝ) (en.symm l).2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ChordBond F => BondVector) (en.symm l).1)
    with htau
  have h2 : ContDiffAt ℝ 3 (chartRestriction a w V (fun l => bondDirection (b l) (e l))) (tau 0) := (by simpa using h1); refine (ContDiffAt.comp (0 : StepVariable (finiteCells F)) h2 tau.contDiff.contDiffAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => ?_); simp only [Function.comp]; rw [chartRestriction_bondDirection]; congr 1
  conv_lhs => rw [eq_sum_bondBasisVector η]
  refine Fintype.sum_equiv en _ _ fun p => ?_; simp [htau, hb, he, bondBasisVector]
end ColdStepAtMirrorFrames.ChartEnergyRows  namespace ColdStepAtMirrorFrames.ChartedEnergyLocal  variable {F : BlockFrame}  open ChartEnergyRows (bondDirection)
theorem chartMixedDeriv_eq_iteratedFDeriv (a : ℝ) (p : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) {k : ℕ} (bs : Fin k → ↥(chordBonds (finiteCells F))) (es : Fin k → BondVector) (hf : ContDiffAt ℝ k (chartedEnergyAt a p V) 0) : chartMixedDeriv a p V (fun l => bondDirection (bs l) (es l)) = iteratedFDeriv ℝ k (chartedEnergyAt a p V) 0 (fun l => bondVariation (bs l) (es l)) := by let L := (Fintype.linearCombination ℝ (fun l => (bondVariation (bs l) (es l) : StepVariable (finiteCells F)))).toContinuousLinearMap; have e : chartRestriction a p V (fun l => bondDirection (bs l) (es l)) = chartedEnergyAt a p V ∘ L := funext fun σ => ChartEnergyRows.chartRestriction_bondDirection a p V bs es σ; have h : ContDiffAt ℝ k (chartedEnergyAt a p V) (L 0) := (by simpa using hf); have hs (l) : L (Pi.single l 1) = bondVariation (bs l) (es l) := (by simp [L]); unfold chartMixedDeriv; rw [e, IteratedDerivative.iteratedFDeriv_comp_linearAt L h, map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]; simp only [hs]
/-- A bound on unit directions extends to arbitrary bond vectors. The diameter dominates the distance between each ordered pair of bonds, regardless of the vectors. -/ theorem chartDerivative_le {a δ K C : ℝ} {w : F.Site F.depth → Fin 4 → imaginaryQuaternions} {V : F.GaugeField F.top} {k : ℕ} (hf : ContDiffAt ℝ k (chartedEnergyAt a w V) 0) (hkernel : ∀ q : Fin k → ChartDirection F, (∀ i, ‖directionVector (q i)‖ = 1) → |chartMixedDeriv a w V q| ≤ K * Real.exp (-(δ * directionDiameter q))) (bs : Fin k → FrameChordBond F) (es : Fin k → BondVector) (hb : ∀ d : ℕ, (∀ i j, chordBondDist F (bs i) (bs j) ≤ d) → K * Real.exp (-(δ * d)) ≤ C) : |iteratedFDeriv ℝ k (chartedEnergyAt a w V) 0 (fun i => bondVariation (bs i) (es i))| ≤ (∏ i, ‖es i‖) * C := by
  let M := iteratedFDeriv ℝ k (chartedEnergyAt a w V) 0; apply UnitSphereBounds.norm_le_prod_of_unit_slots (g := fun u => M fun i => bondVariation (bs i) (u i)) (UnitSphereBounds.exists_unit_smul_of_unit (EuclideanSpace.single 0 1 : BondVector) (by simp))
  · { intro s u; rw [(show (fun i => (bondVariation (bs i) (s i • u i) : StepVariable (finiteCells F))) = fun i => s i • bondVariation (bs i) (u i) from funext fun i => Pi.single_smul' (bs i) (s i) (u i)), M.map_smul_univ] }; · { intro u hu; let q := fun i => bondDirection (bs i) (u i); have h := hkernel (fun i => bondDirection (bs i) (u i)) fun i => (ExponentConvexity.norm_imaginaryCLM (u i)).trans (hu i); rw [chartMixedDeriv_eq_iteratedFDeriv a w V bs u hf] at h; exact h.trans (hb (directionDiameter q) fun i j => Nat.cast_le.mpr (show cellSupDist (directionCell (q i)) (directionCell (q j)) ≤ directionDiameter q from Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup (f := fun k => cellSupDist (directionCell (q i)) (directionCell (q k))) (Finset.mem_univ j)))) }
