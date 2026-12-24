import YangMills.Polymers.Frames.FaaDiBrunoAtAPointProof
import YangMills.Polymers.Frames.SumOfTheSharesProof
import YangMills.Minimizers.IntegerSegmentPrimitives
import YangMills.Polymers.Frames.ChartPointsNearABox
import YangMills.Polymers.Frames.KernelsOfTheChartEnergy
import YangMills.Polymers.Frames.StepDensityAndItsFrame
import YangMills.Polymers.Frames.LogarithmOfAMovedExponentialProof
import YangMills.Minimizers.ExponentialOfTheLieAlgebraProof
open scoped Classical
noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages
variable {F : BlockFrame}
theorem CentredExpansionNearUniformTopProof.isCubicTorusAbove_of_isCubicTopTorus {L t n₀ : ℕ}
    (hL : 0 < L) (h : IsCubicTopTorus L t n₀ F) : IsCubicTorusAbove L t n₀ F :=
  match h with | ⟨h1, h2, n, h3, h4⟩ => ⟨h1, h2, n, h3, h4.trans (Nat.le_mul_of_pos_right n hL)⟩
def siteOffset {j : ℕ} (y x : F.Site j) : Fin 4 → ℤ := fun i => ((x - y) i).valMinAbs

namespace FlatResponseSums
theorem siteOffset_add_siteOfCoords {j : ℕ} (y : F.Site j) (h : Fin 4 → ℤ) (hh : ∀ i, 2 * |h i| < (F.period j i : ℤ)) :
    siteOffset y (y + siteOfCoords j h) = h := funext fun i => by
  unfold siteOffset
  rw [add_sub_cancel_left]; exact valMinAbs_intCast_of_small (Or.inr (hh i))
theorem add_siteOfCoords_siteOffset {j : ℕ} (y x : F.Site j) : y + siteOfCoords j (siteOffset y x) = x := funext fun i => by
  simp [siteOfCoords, siteOffset, ZMod.coe_valMinAbs]
end FlatResponseSums

theorem NearUniformTop.withinRadius_add_single {r : ℕ} (o : Fin 4 → ℤ) (μ : Fin 4) (ho : WithinRadius r o) :
    WithinRadius (r + 1) (o + Pi.single μ 1) := fun l => by
  rw [Pi.add_apply, Nat.cast_add, Nat.cast_one]; refine (abs_add_le _ _).trans (add_le_add (ho l) ?_)
  by_cases e : l = μ <;> simp [e, Pi.single_apply]
theorem bondDeriv_subtractTrivial_pos {f : LocalFamily} {y : F.Site F.depth} {W : F.GaugeField F.depth}
    {k : ℕ} (hk : k ≠ 0) (c : Fin k → F.Site F.depth × Fin 4) (X : Fin k → imaginaryQuaternions) : bondDeriv
    (subtractTrivial f F y) W c X = bondDeriv (f F y) W c X := bondDeriv_sub_const_of_ne_zero hk (f F y) _ W c X
theorem FrameDensity.torusDecayFactor_le_exp (δ₂ : ℝ) (hδ₂ : 0 < δ₂) (L : ℕ) (hL : 1 ≤ L) : ∃ Cw : ℝ, 1 ≤ Cw ∧ ∀ δ : ℝ, δ ≤ δ₂ / 64 → ∀ n : ℕ,
    torusDecayFactor L δ n ≤ Cw * Real.exp (δ₂ / 32 * n) := by
  refine ⟨max 1 ((16000 : ℕ).factorial / (δ₂ / 64) ^ 16000), le_max_left _ _, fun δ hδ n => ?_⟩
  refine (torusDecayFactor_le_exp_growth hL (by positivity : 0 < δ₂ / 64) (Nat.cast_nonneg n)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (le_max_left _ _))
  apply Real.exp_le_exp.mpr; linarith [mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) n)]
def smoothCutoff (R : ℝ) (y z : F.Site F.depth) : ℝ := min 1 (max 0 (2 - (siteSupDist z y : ℝ) / R))
def axialPrimitive (y : F.Site F.depth) (W : LevelForm F F.depth) (z : F.Site F.depth) : ℝ :=
  AxialIntegration.latticePathSum (fun v i => W (y + siteOfCoords F.depth v) i) (siteOffset y z)
def localAxialGauge (R : ℝ) (y : F.Site F.depth) (W : LevelForm F F.depth) : LevelForm F F.depth :=
  addGradient W fun z => smoothCutoff R y z * (- axialPrimitive y W z)
def fineBonds (F : BlockFrame) : Finset (F.Site F.depth × Fin 4) := sitesOfCells (finiteCells F) F.depth ×ˢ Finset.univ
theorem chordBonds_subset_fineBonds : chordBonds (finiteCells F) ⊆ fineBonds F := fun {b} hb => by
  unfold chordBonds innerBonds at hb; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
def blockFineSites (Y : F.Cell) : Finset (F.Site F.depth) :=
  (sitesOfCells (finiteCells F) F.depth).filter fun y => enclosingCell y = Y
theorem exists_offset_mem_centredCube (hodd : Odd F.blockSide) (x : F.Site F.depth) :
    ∃ o ∈ centredCube F.blockSide, x = cellCentre F.depth (enclosingCell x) + siteOfCoords F.depth o := by
  simpa [BlockFrame.top] using exists_offset_from_enclosingCell hodd x
theorem card_blockFineSites_le_of_odd (hodd : Odd F.blockSide) (Y : F.Cell) :
    (blockFineSites Y).card ≤ F.blockSide ^ 4 := by
  have hsub : blockFineSites Y ⊆
      (centredCube F.blockSide).image fun o => cellCentre F.depth Y + siteOfCoords F.depth o := by
    intro y hy; unfold blockFineSites at hy
    obtain ⟨o, ho, he⟩ := exists_offset_mem_centredCube hodd y
    rw [(Finset.mem_filter.1 hy).2] at he; exact Finset.mem_image.2 ⟨o, ho, he.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (centredCube_card_of_odd hodd).le)
structure IsAxialResponse (c : F.Site F.top × Fin 4) (B : FormChain F) (W : LevelForm F F.depth) : Prop where
  vanishes_on_tree : ∀ b : F.Site F.depth × Fin 4, IsAxialTreeBond b → W b.1 b.2 = 0
  curl_eq : ∀ (x : F.Site F.depth) (e : Fin 4 × Fin 4), e ∈ orientedPlanes →
    plaquetteCurl W x e.1 e.2 = plaquetteCurl (B F.depth) x e.1 e.2
  contour_mean : ∀ (y : F.Cell) (i : Fin 4),
    (1 / (24 * (F.blockSide : ℝ) ^ 4)) * ∑ h ∈ centredCube F.blockSide, ∑ π : Equiv.Perm (Fin 4),
      pathSum W (refineSite y) (bondContour F.blockSide h π i) = topBondIndicator c y i + chainMisfit B F.depth y i

def CubicTorusCellGeometry : Prop := (∀ F : BlockFrame, Odd F.blockSide → IsLargeCubicTorus F →
    (∀ (j : ℕ) (x y : F.Site j), siteSupDist x y = siteSupDist y x) ∧
    (∀ (j : ℕ) (x y z : F.Site j), siteSupDist x z ≤ siteSupDist x y + siteSupDist y z) ∧
    (∀ x y : F.Cell, cellSupDist x y = cellSupDist y x) ∧
    (∀ x y z : F.Cell, cellSupDist x z ≤ cellSupDist x y + cellSupDist y z) ∧ ∀ x y : F.Site F.depth,
      F.blockSide * cellSupDist (enclosingCell x) (enclosingCell y) ≤ siteSupDist x y + F.blockSide) ∧
  ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ F : BlockFrame, Odd F.blockSide → IsLargeCubicTorus F → ∀ z : F.Cell,
    ∑ b ∈ fineBonds F, Real.exp (-(r * cellSupDist (enclosingCell b.1) z)) ≤ C * (F.blockSide : ℝ) ^ 4
theorem CubicTorusCellGeometry.exists_chordBondDecayBound (hgeo : CubicTorusCellGeometry) (r : ℝ)
    (hr : 0 < r) : ∃ C : ℝ, 0 < C ∧ ∀ F : BlockFrame, Odd F.blockSide → IsLargeCubicTorus F → ∀ z : F.Cell,
    ∑ b : FrameChordBond F, Real.exp (-(r * cellSupDist (enclosingCell b.1.1) z)) ≤ C * (F.blockSide : ℝ) ^ 4 := by
  obtain ⟨C, hC, hsum⟩ := hgeo.2 r hr; refine ⟨C, hC, fun F hodd hcub z => ?_⟩
  rw [Finset.sum_coe_sort (chordBonds (finiteCells F)) (fun b => Real.exp (-(r * cellSupDist (enclosingCell b.1) z)))]
  refine (Finset.sum_le_sum_of_subset_of_nonneg chordBonds_subset_fineBonds ?_).trans (hsum F hodd hcub z)
  exact fun _ _ _ => (Real.exp_pos _).le
open Classical in
def minimizerResponse (a ρ : ℝ) (c : F.Site F.top × Fin 4) (X : imaginaryQuaternions) : LevelForm F F.depth :=
  fun x i =>
  - (((bondDeriv (torusCoordinate a ρ (x, i)) (uniformField F F.top) ![c] ![X] : imaginaryQuaternions) :
      Quaternion ℝ) * (X : Quaternion ℝ)).re +
    (if IsCrossingBond (x, i) ∧ enclosingCell x = c.1 ∧ i = c.2 then 1 else 0)
def AxialResponseOfMinimizers : Prop := ∀ a : ℝ, 1 ≤ a → ∀ L : ℕ, Odd L → ∀ c : ColdChainParameters, c.Admissible a L →
    ∀ (F : BlockFrame) (b : F.Site F.top × Fin 4) (X : imaginaryQuaternions), F.blockSide = L →
      IsLargeCubicTorus F → ‖X‖ = 1 →
      ∃ B : FormChain F, IsFlatChain a b B ∧ IsAxialResponse b B (minimizerResponse a c.ρA b X)

def axialGaugePotential (y : F.Site F.depth) (Fm : Fin 4 → Fin 4 → ℝ) : LevelForm F F.depth :=
  fun x i => ∑ l : Fin 4, if i < l then (siteOffset y x l : ℝ) * Fm l i else 0
def bondPairing (q : F.Site F.depth × Fin 4 → F.Site F.depth × Fin 4 → ℝ) (A A' : LevelForm F F.depth) : ℝ :=
  ∑ b ∈ fineBonds F, ∑ b' ∈ fineBonds F, q b b' * A b.1 b.2 * A' b'.1 b'.2

/-- Test the constant-curvature part at the same radius as the curl strips.
The estimates are uniform over this whole range of radii. -/
def SmallAxialTest (y : F.Site F.depth) (q : F.Site F.depth × Fin 4 → F.Site F.depth × Fin 4 → ℝ) (E : ℝ) : Prop :=
  ∀ (R : ℕ), 1 ≤ R → (R : ℝ) ^ 2 ≤ F.blockSide → (F.blockSide : ℝ) ≤ ((R : ℝ) + 1) ^ 128 →
    ∀ (Fm Fm' : Fin 4 → Fin 4 → ℝ), (∀ μ ν, Fm μ ν = - Fm ν μ) → (∀ μ ν, Fm' μ ν = - Fm' ν μ) →
    ∀ D D' : ℝ, 0 ≤ D → 0 ≤ D' → (∀ μ ν, μ < ν → |Fm μ ν| ≤ D) → (∀ μ ν, μ < ν → |Fm' μ ν| ≤ D') →
    |∑ b ∈ (fineBonds F).filter (fun b => siteSupDist b.1 y ≤ R),
      ∑ b' ∈ (fineBonds F).filter (fun b => siteSupDist b.1 y ≤ R),
        q b b' * axialGaugePotential y Fm b.1 b.2 * axialGaugePotential y Fm' b'.1 b'.2| ≤
      ((F.blockSide : ℝ) ^ 13)⁻¹ * E * (4 * D * (4 * D'))

open scoped Quaternion
namespace LocalCalculus
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
theorem pushforward_jet (j : κ → ι) {f : BondField ι → ℝ} {ξ : BondField κ}
    (hf : ContDiffAt ℝ 3 f (pushforwardField j ξ)) : ContDiffAt ℝ 3 (fun z => f (pushforwardField j z)) ξ ∧ ∀ u,
    fderiv ℝ (fun z => f (pushforwardField j z)) ξ u = fderiv ℝ f (pushforwardField j ξ) (pushforwardField j u) := by
  refine ⟨ContDiffAt.comp ξ hf (pushforwardFieldCLM j).contDiff.contDiffAt, fun u => ?_⟩
  exact DFunLike.congr_fun ((hf.differentiableAt (by norm_num)).hasFDerivAt.comp ξ
    (pushforwardFieldCLM j).hasFDerivAt).fderiv u
end LocalCalculus

variable {F' : BlockFrame} in
def AreOffsetPaired {ι : Type} (Y : F.Cell) (Y' : F'.Cell) (q : ℕ) (j : ι → (FrameChordBond F))
    (j' : ι → (FrameChordBond F')) : Prop := ∀ i, ∃ (g u : Fin 4 → ℤ) (k : Fin 4), u ∈
    centredCube F.blockSide ∧ WithinRadius q g ∧ (j i).1 = fineBondAt Y g u k ∧ (j' i).1 = fineBondAt Y' g u k

def FrozenPotentialExpectationFactorizes : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (S : Finset ι) (e : κ ≃ {b // b ∈ S}) (ρ μ : ℝ) (p : ℝ → ℝ) (Φ H : BondField ι → ℝ),
    0 < ρ → IsCutoff ρ p → Continuous Φ → 0 ≤ μ → ballExpectation (cutoffFactor ρ p) (frozenPotential S μ Φ)
    (fun η => H (restrictToBonds S η)) = ballExpectation (cutoffFactor ρ p) (fun ξ : BondField κ =>
    Φ (pushforwardField (fun k => (e k).1) ξ)) (fun ξ => H (pushforwardField (fun k => (e k).1) ξ))

def PairedEnergyBoundsAt (a : ℝ) (L : ℕ) (c : ColdChainParameters) (C : ℝ) : Prop :=
  ∀ (F F' : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (w' : F'.Site F'.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (q r₂ : ℕ) (hh ρ : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (j : ι → (FrameChordBond F)) (j' : ι → (FrameChordBond F')),
    IsBlockTorus L F → IsBlockTorus L F' → F'.depth = F.depth →
    0 < hh → 0 < ρ → 1 ≤ r₂ → r₂ ≤ q → (∀ i, 2 * q + 2 < F.extent i) → (∀ i, 2 * q + 2 < F'.extent i) →
    Function.Injective j → Function.Injective j' → AreOffsetPaired Y Y' q j j' →
    let ρ₂ := ρ + hh; let θ := hh * hh
    Real.exp (-(c.δ₂ * ((L : ℝ) * ((r₂ : ℝ) / 2) - 2 * L - 1))) ≤ θ →
    (∀ ξ ∈ openPolyball ι ρ₂, ∀ Δ : StepVariable (finiteCells F), (∀ b, ‖Δ b‖ ≤ θ) →
      IsAdmissibleChartPoint L c.s₀ (shiftCoordinates (shiftCoordinates w (pushforwardField j ξ)) Δ) V) →
    (∀ ξ ∈ openPolyball ι ρ₂, IsAdmissibleChartPoint L c.s₀ (shiftCoordinates w' (pushforwardField j' ξ)) V') →
    AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r₂ → CoordinatesCloseOnBall L Y Y' r₂ θ w w' →
    let g := fun ξ => chartedEnergyAt a w V (pushforwardField j ξ)
    let g' := fun ξ => chartedEnergyAt a w' V' (pushforwardField j' ξ)
    ContDiffOn ℝ 2 g (openPolyball ι ρ) ∧ ContDiffOn ℝ 2 g' (openPolyball ι ρ) ∧ (∀ ξ ∈ openPolyball ι ρ, ∀ k u,
      chartedSlope a (shiftCoordinates w (pushforwardField j ξ)) V (j k).1 (toImaginary u) = bondPartialDeriv g k ξ u ∧
      chartedSlope a (shiftCoordinates w' (pushforwardField j' ξ)) V' (j' k).1 (toImaginary u) =
        bondPartialDeriv g' k ξ u) ∧
    ∀ k (h o : Fin 4 → ℤ) (i : Fin 4), IsFineBondWithinRadius Y (r₂ / 2) h o i →
      (j k).1 = fineBondAt Y h o i → (j' k).1 = fineBondAt Y' h o i →
      (∀ u, ‖u‖ = 1 → |bondPartialDeriv g' k 0 u - bondPartialDeriv g k 0 u| ≤ 2 * C * θ) ∧
      ∀ ξ ∈ openPolyball ι ρ, ∀ l u v,
        |secondDerivAlong g' ξ (bondVariation k u) (bondVariation l v) -
          secondDerivAlong g ξ (bondVariation k u) (bondVariation l v)| ≤ 6 * C * hh * ‖u‖ * ‖v‖
def PairedEnergiesCompare : Prop := ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤
    a → Odd L → 2 ^ 40 ≤ L → c.Admissible a L → ∃ C : ℝ, 0 < C ∧ PairedEnergyBoundsAt a L c C

def ChartEnergyDerivBounds : Prop :=
  ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a → Odd L → 2 ^ 40 ≤ L → c.Admissible a L →
    ∃ C : ℝ, 0 < C ∧ ∀ (F : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
      (η : StepVariable (finiteCells F)) (V : F.GaugeField F.top),
      IsBlockTorus L F → IsAdmissibleChartPoint L c.σA (shiftCoordinates w η) V →
      ContDiffAt ℝ 3 (chartedEnergyAt a w V) η ∧ (∀ (b : FrameChordBond F) (e : BondVector),
        chartedSlope a (shiftCoordinates w η) V b.1 (toImaginary e) =
          fderiv ℝ (chartedEnergyAt a w V) η (bondVariation b e)) ∧
      (∀ (b b' : FrameChordBond F) (e e' : BondVector),
        |secondDerivAlong (chartedEnergyAt a w V) η (bondVariation b e) (bondVariation b' e')| ≤
          C * Real.exp (-(c.δ₁ * chordBondDist F b b')) * ‖e‖ * ‖e'‖) ∧
      ∀ (b b' b'' : FrameChordBond F) (e e' e'' : BondVector),
        |thirdDerivAlong (chartedEnergyAt a w V) η (bondVariation b e) (bondVariation b' e')
          (bondVariation b'' e'')| ≤ C * ‖e‖ * ‖e'‖ * ‖e''‖

def cellEnergyAlong (a : ℝ) (Y : F.Cell) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    {k : ℕ} (q : Fin k → ChartDirection F) (σ : Fin k → ℝ) : ℝ := cellEnergyShare a Y (fun x i => w x i + ∑ l,
    σ l • directionCoordinate (q l) x i) (leftTranslate (fun y i => ∑ l, σ l • directionMove (q l) y i) V)
def cellEnergyKernel (a : ℝ) (Y : F.Cell) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) {k : ℕ} (q : Fin k → ChartDirection F) : ℝ :=
  iteratedFDeriv ℝ k (cellEnergyAlong a Y w V q) 0 fun l => Pi.single l 1
def directionReach {k : ℕ} (Y : F.Cell) (q : Fin k → ChartDirection F) : ℕ :=
  Finset.univ.sup fun l : Fin k => cellSupDist Y (directionCell (q l))
def CellEnergyKernelBoundAt (rate : ℝ → ℝ) : Prop :=
  ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a → Odd L → 2 ^ 40 ≤ L → c.Admissible a L →
    ∃ Ck : ℕ → ℝ, (∀ k, 0 < Ck k) ∧
      ∀ (F : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top),
        IsBlockTorus L F → IsAdmissibleChartPoint L c.σA w V → ∀ (Y : F.Cell) (k : ℕ) (q : Fin k → ChartDirection F),
          AnalyticAt ℝ (cellEnergyAlong a Y w V q) 0 ∧ (1 ≤ k → (∀ l, ‖directionVector (q l)‖ = 1) →
            |cellEnergyKernel a Y w V q| ≤ Ck k * Real.exp (-(rate c.δ₁ * directionReach Y q)))
abbrev CellEnergyKernelBound := CellEnergyKernelBoundAt (fun t => t)
def ChartSlopeBoundNearBall : Prop :=
  ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a → Odd L → 2 ^ 40 ≤ L → c.Admissible a L → ∃ C : ℝ, 0 < C ∧
      ∀ (F F' : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
        (w' : F'.Site F'.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
        (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ) (θ : ℝ), 1 ≤ r →
        IsBlockTorus L F → IsBlockTorus L F' → F'.depth = F.depth → 0 ≤ θ →
        (∀ Δ : StepVariable (finiteCells F), (∀ b, ‖Δ b‖ ≤ θ) →
          IsAdmissibleChartPoint L c.s₀ (shiftCoordinates w Δ) V) →
        IsAdmissibleChartPoint L c.s₀ w' V' →
        AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r → CoordinatesCloseOnBall L Y Y' r θ w w' →
        ∀ (h o : Fin 4 → ℤ) (i : Fin 4) (e : imaginaryQuaternions), IsFineBondWithinRadius Y (r / 2) h o i → ‖e‖ = 1 →
          |chartedSlope a w V (fineBondAt Y h o i) e - chartedSlope a w' V' (fineBondAt Y' h o i) e| ≤
            C * (θ + Real.exp (-(c.δ₂ * ((L : ℝ) * ((r : ℝ) / 2) - 2 * L - 1))))

def CellEnergyShareInvariant : Prop :=
  ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a → Odd L → 2 ^ 40 ≤ L → c.Admissible a L →
    ∀ (F : BlockFrame) (w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top),
      IsBlockTorus L F → IsAdmissibleChartPoint L c.σA w V → ∀ Y : F.Cell,
      (∀ γ : F.Cell → UnitQuaternion, (∀ b ∈ chordBonds (finiteCells F), (w' b.1 b.2 : ℍ[ℝ]) =
          (γ (enclosingCell b.1) : ℍ[ℝ]) * (w b.1 b.2 : ℍ[ℝ]) * ((γ (enclosingCell b.1))⁻¹ : UnitQuaternion)) →
        cellEnergyShare a Y w' (gaugeTransform γ V) = cellEnergyShare a Y w V) ∧
      ∀ h : F.Cell, (∀ b ∈ chordBonds (finiteCells F), w' (b.1 + cellCentre F.depth h) b.2 = w b.1 b.2) →
        cellEnergyShare a (Y + h) w' (translateField h V) = cellEnergyShare a Y w V

def ChartShiftLipschitz : Prop :=
  ∀ (F : BlockFrame) (V : F.GaugeField F.top) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (η : StepVariable (finiteCells F)) (r : ℝ), Odd F.blockSide → (∀ b, ‖η b‖ ≤ r) → 0 ≤ r →
    (∀ x i, ‖stepCoordinates η x i‖ ≤ r) ∧ (∀ p : F.Site F.depth × Fin 4 × Fin 4,
      plaquetteDefect (chartedField (fun x i => w x i + stepCoordinates η x i) V) p ≤
        plaquetteDefect (chartedField w V) p + 4 * r) ∧
    ∀ (c : F.Site F.top × Fin 4) (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)), h ∈ centredCube F.blockSide →
      ‖contourHolonomyDefect (chartedField (fun x i => w x i + stepCoordinates η x i) V) V c h π - 1‖ ≤
        ‖contourHolonomyDefect (chartedField w V) V c h π - 1‖ + 5 * (F.blockSide : ℝ) * r
def imaginaryUnit (α : Fin 3) : imaginaryQuaternions :=
  ⟨![(⟨0, 1, 0, 0⟩ : ℍ[ℝ]), ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩] α, by fin_cases α <;> rfl⟩
def imaginaryCoord (α : Fin 3) : imaginaryQuaternions →ₗ[ℝ] ℝ where
  toFun u := ![(u : ℍ[ℝ]).imI, (u : ℍ[ℝ]).imJ, (u : ℍ[ℝ]).imK] α
  map_add' u v := by fin_cases α <;> simp
  map_smul' c v := by fin_cases α <;> simp
abbrev ChartCoordinateIndex (F : BlockFrame) : Type :=
  ((FrameChordBond F) × Fin 3) ⊕ (↥(innerBonds (finiteCells F) F.top) × Fin 3)
def chartDimension (F : BlockFrame) : ℕ := Fintype.card (ChartCoordinateIndex F)
def chartCoordinateEquiv (F : BlockFrame) : ChartCoordinateIndex F ≃ Fin (chartDimension F) := Fintype.equivFin _
def directionOfIndex : ChartCoordinateIndex F → ChartDirection F
  | .inl p => .inl (p.1.1.1, p.1.1.2, imaginaryUnit p.2)
  | .inr p => .inr (p.1.1.1, p.1.1.2, imaginaryUnit p.2)
def chartDirections (F : BlockFrame) : Fin (chartDimension F) → ChartDirection F :=
  fun k => directionOfIndex ((chartCoordinateEquiv F).symm k)
def coordinateOfIndex (dw : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (dv : F.Site F.top → Fin 4 → imaginaryQuaternions) : ChartCoordinateIndex F → ℝ
  | .inl p => imaginaryCoord p.2 (dw p.1.1.1 p.1.1.2)
  | .inr p => imaginaryCoord p.2 (dv p.1.1.1 p.1.1.2)
def chartCoordinates (dw : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (dv : F.Site F.top → Fin 4 → imaginaryQuaternions) : Fin (chartDimension F) → ℝ :=
  fun k => coordinateOfIndex dw dv ((chartCoordinateEquiv F).symm k)

open scoped Topology
def mixedPartial {r : ℕ} (p : (Fin 2 → ℝ) → imaginaryQuaternions) (e : Fin r → Fin 2) : imaginaryQuaternions :=
  iteratedFDeriv ℝ r p 0 fun i => Pi.single (e i) 1
def ChartEnergyHessianRows (a lam κ s M : ℝ) (L : ℕ) (V : F.GaugeField F.top) : Prop :=
  ∃ K : (FrameChordBond F) → (FrameChordBond F) → ℝ, (∀ b b', K b b' = K b' b) ∧
    (∀ w, IsAdmissibleChartPoint L s w V → ContDiffAt ℝ 3 (chartedEnergyAt a w V) 0 ∧
      ∀ (b b' : FrameChordBond F) (e e' : BondVector),
        |secondDerivAlong (chartedEnergyAt a w V) 0 (bondVariation b e) (bondVariation b' e')| ≤ K b b' * ‖e‖ * ‖e'‖) ∧
    (∀ b, ∑ b', K b b' * (Real.exp (2 * κ * chordBondDist F b b') - 1) ≤ lam / 16) ∧ ∀ b, ∑ b', K b b' ≤ M
def ChartEnergyHessianRowsForParameters (T : StepParameters) : Prop := ∀ (F : BlockFrame) (V : F.GaugeField F.top),
    IsBlockTorus T.L F → ChartEnergyHessianRows T.a T.chainParams.lam T.κ T.chainParams.σA T.Ct T.L V
def ChartEnergyHessianRowsEventually : Prop := EventuallyInParameters ChartEnergyHessianRowsForParameters
def frameBoundConstant (c : ColdChainParameters) : ℝ := 2 * c.K + c.Kk 3 + (16 ^ 3 + 1) * (c.Kk 1 + c.Kk 2 + c.Kk 3)
structure ReflectedFrameBounds (a σ : ℝ) (c : ColdChainParameters) (m : ℕ) (V : F.GaugeField F.top) :
    Prop where
  near_minimizer : FrameNearMinimizer a c.ρA c.δ₂ (frameBoundConstant c) σ m V
  deviation_le : ∀ b ∈ chordBonds (finiteCells F), ‖frameDeviation a c.ρA m b V‖ ≤ 2 * c.K * σ * Real.exp (-(c.δ₂ * m))
  analytic : ∀ b ∈ chordBonds (finiteCells F), IsBondAnalyticAt (bondFrameCoord a c.ρA m b) V
  deriv_bound : ∀ b ∈ chordBonds (finiteCells F), ∀ (k : ℕ) (e : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions), 1 ≤ k → AreUnitVectors X → ‖bondDeriv (bondFrameCoord a c.ρA m b) V e X‖ ≤
        16 ^ k * c.Kk k * Real.exp (-(c.κ₂ * bondListDistance (enclosingCell b.1) e))
def ReflectedFrameChainBounds : Prop := ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a → Odd L → c.Admissible a L →
    ∀ (F : BlockFrame) (m : ℕ) (σ : ℝ) (V : F.GaugeField F.top), IsBlockTorus L F → 16 ≤ m → 0 < σ →
      5 / 4 * σ ≤ c.s₀ → (∀ i, 4 * m + 5 < F.extent i) → IsSmallCurvature (5 / 4 * σ) V → ReflectedFrameBounds a σ c m V
def framesSmallStatement : Prop := ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a → Odd L → c.Admissible a L →
    ∃ C σ₁ : ℝ, 1 ≤ C ∧ 0 < σ₁ ∧ ∀ (σ : ℝ) (m : ℕ) (F : BlockFrame) (V : F.GaugeField F.top), 0 < σ →
    σ ≤ σ₁ → 16 ≤ m → frameDecayBound (frameBoundConstant c) c.δ₂ m ≤ 2⁻¹ ^ 10 * σ → IsBlockTorus L F →
    IsSmallCurvature (5 / 4 * σ) V → ∀ C' ≥ C, ∀ star, FrameSmallness star a c.ρA c.δ₂ c.κ₂ C' σ c.Kk m V

open Interpolation
def interpolatedSlopeBounds : Prop :=
  ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a → Odd L → 2 ^ 40 ≤ L → c.Admissible a L → ∃ C σ₁ : ℝ, 1 ≤ C ∧ 0 < σ₁ ∧
    ∀ (σ : ℝ) (m : ℕ) (F : BlockFrame) (V : F.GaugeField F.top), 0 < σ → σ ≤ σ₁ → 16 ≤ m →
      frameDecayBound (frameBoundConstant c) c.δ₂ m ≤ 2⁻¹ ^ 10 * σ → IsBlockTorus L F → IsSmallCurvature (5 / 4 * σ) V →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ chordBonds (finiteCells F), ∀ e : imaginaryQuaternions,
        ‖e‖ = 1 → ∀ (k : ℕ) (e' : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ 3 →
          AreUnitVectors X → |bondDeriv (interpolatedSlope s a c.ρA m b e) V e' X| ≤
            C * frameDecayBound (frameBoundConstant c) c.δ₂ m *
              Real.exp (-(c.δ₂ / 8 * bondListDistance (enclosingCell b.1) e'))

theorem frameGap_norm_bounds {a ρ δ₂ κ₂ Cf C σ : ℝ} {m : ℕ} {V : F.GaugeField F.top} {Kk : ℕ → ℝ}
    (hN : (∀ i, 4 * m + 5 < F.extent i) → FrameNearMinimizer a ρ δ₂ Cf σ m V)
    (hsm : ∀ star, FrameSmallness star a ρ δ₂ κ₂ C σ Kk m V) (hCf : 0 < Cf) (hδ : 0 ≤ δ₂) (hσ : 0 ≤ σ)
    (b : F.Site F.depth × Fin 4) (hb : b ∈ chordBonds (finiteCells F)) :
    ‖frameGap a ρ m b V‖ ≤ frameDecayBound Cf δ₂ m * σ ∧
    ∀ (k : ℕ) (e : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 3 → AreUnitVectors X →
      ‖bondDeriv (frameGap a ρ m b) V e X‖ ≤
        frameDecayBound Cf δ₂ m * Real.exp (-(δ₂ / 4 * bondListDistance (enclosingCell b.1) e)) := by
  by_cases hbig : ∀ i, 4 * m + 5 < F.extent i
  · have h := hN hbig b hb; refine ⟨h.1, fun k e X hk hk3 hX => ?_⟩
    unfold bondDeriv frameGap
    erw [iteratedFDeriv_sub_apply (((hsm false).analytic b hb k e X).contDiffAt (n := k))
      (((hsm true).analytic b hb k e X).contDiffAt (n := k))]
    refine (h.2 k e X hk hk3 hX).trans ?_
    unfold frameDecayBound; rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCf.le; rw [Nat.cast_max]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_right (m : ℝ) (bondListDistance (enclosingCell b.1) e : ℝ)) hδ]
  · have hz : frameGap a ρ m b = fun _ => 0 := funext fun V' => by
      simp [frameGap, stepFrame, bondFrameCoord, if_neg hbig]
    rw [hz]
    refine ⟨by rw [norm_zero]; unfold frameDecayBound; positivity, fun k e X hk _ _ => ?_⟩
    simp only [bondDeriv, iteratedFDeriv_fun_zero, ContinuousMultilinearMap.zero_apply, norm_zero]
    unfold frameDecayBound; positivity

def lpMomentConstant (lam W₀ W : ℝ) (q : ℕ) : ℝ :=
  (1 + (∏ k ∈ Finset.range q, (4 * (k : ℝ) + 8 * W)) * (4 / lam) ^ q) * (1 + W₀)
theorem lpMomentConstant_nonneg {lam W₀ W : ℝ} (hl : 0 < lam) (hW₀ : 0 ≤ W₀) (hW : 0 ≤ W) (q : ℕ) :
    0 ≤ lpMomentConstant lam W₀ W q := by
  have : 0 ≤ ∏ k ∈ Finset.range q, (4 * (k : ℝ) + 8 * W) := Finset.prod_nonneg fun k _ => by positivity
  unfold lpMomentConstant; positivity
/-- Absorb the amplitude into both the constant term and the bond weights.
Envelopes then add without renormalizing the weights. -/
def QuadraticEnvelope {ι : Type} [Fintype ι] (ρ x W₀ A : ℝ) (H : BondField ι → ℝ) : Prop :=
  ∃ w : ι → ℝ, (∀ b, 0 ≤ w b) ∧ ∑ b, w b ≤ W₀ * A ∧
    ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → |H η| ≤ A + ∑ b, w b * (x * ‖η b‖ ^ 2)

def HasQuadraticMoments {ι : Type} [Fintype ι] [DecidableEq ι] (ρ x W₀ : ℝ)
    (r : ℝ → ℝ) (Ψ : BondField ι → ℝ) (Cq : ℕ → ℝ) : Prop :=
  ∀ (H : BondField ι → ℝ) (A : ℝ) (q : ℕ), 1 ≤ q → 0 ≤ A →
    ContinuousOn H {η | ∀ b, ‖η b‖ < ρ} → QuadraticEnvelope ρ x W₀ A H → MomentBound r Ψ H q (Cq q * A)

def momentBoundOfQuadraticBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ x lam κ W W₀ : ℝ) (d : ι → ι → ℝ)
    (Ψ : BondField ι → ℝ) (K : ι → ι → ℝ) (p : ℝ → ℝ),
    0 < ρ → 0 < x → 0 < lam → 0 ≤ κ → 0 ≤ W → 0 ≤ W₀ → IsCutoff ρ p → IsPseudoMetricOnBonds d →
    IsUniformlyConvexDecaying ρ (x * lam / 4) κ d Ψ K → (∀ b₀, ∑ b, Real.exp (-(2 * κ * d b b₀)) ≤ W) →
    (∀ (b : ι) (e : BondVector), |bondPartialDeriv Ψ b 0 e| ≤ Real.sqrt (x * lam / 4) * ‖e‖) →
    HasQuadraticMoments ρ x W₀ (cutoffFactor ρ p) Ψ (lpMomentConstant lam W₀ W)
structure FramesNearAtTop (L : ℕ) (a σ C ω : ℝ) (c : ColdChainParameters) (m : ℕ) (V : F.GaugeField F.top) :
    Prop where
  small : ∀ star, FrameSmallness star a c.ρA c.δ₂ c.κ₂ C σ c.Kk m V
  gap : ∀ b ∈ chordBonds (finiteCells F), ‖frameGap a c.ρA m b V‖ ≤ ω
  gap_decay : ∀ b ∈ chordBonds (finiteCells F), ∀ (k : ℕ) (e : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions),
    1 ≤ k → k ≤ 3 → AreUnitVectors X → ‖bondDeriv (frameGap a c.ρA m b) V e X‖ ≤
      ω * Real.exp (-(c.δ₂ / 4 * bondListDistance (enclosingCell b.1) e))
  between : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    IsAdmissibleChartPoint L c.σA (fun z i => interpolatedFrame θ a c.ρA m (z, i) V) V
def FrameDensityOnTorus : Prop :=
  ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a → Odd L → 2 ^ 40 ≤ L → c.Admissible a L → ∀ C : ℝ, 1 ≤ C →
    ∃ B : ℝ, 0 < B ∧
      ∀ (x σ ω s : ℝ) (m : ℕ) (F : BlockFrame) (V : F.GaugeField F.top), 0 ≤ x → 0 < s → s ≤ c.s₀ → 0 ≤ ω →
        ω ≤ 1 → IsBlockTorus L F → IsSmallCurvature s V → FramesNearAtTop L a σ C ω c m V → ∀ Y : F.Cell,
        IsBondAnalyticAt (frameDensity false a c.ρA x m Y) V ∧
        ∀ (k : ℕ) (e : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ 3 → AreUnitVectors X →
          |bondDeriv (frameDensity false a c.ρA x m Y) V e X| ≤
            x * B * ω * Real.exp (-(c.δ₂ / 4 * bondListDistance Y e))

variable {ι : Type} [Fintype ι] [DecidableEq ι] in
def radialSlopeIntegral (S : Finset ι) (F : BondField ι → ℝ) (x : BondField ι) : ℝ :=
  ∑ b ∈ S, ∫ t in (0 : ℝ)..1, bondPartialDeriv F b (t • x) (x b)

def LandauKolmogorovMultivariateAtZero : Prop :=
  ∀ (k p : ℕ), k < p → ∃ C : ℝ, 0 < C ∧ ∀ (u : (Fin k → ℝ) → ℝ) (τ₀ M₀ Mp : ℝ), 0 < τ₀ → 0 < M₀ → 0 ≤ Mp →
    (∀ τ, ‖τ‖ ≤ τ₀ → ContDiffAt ℝ p u τ) → (∀ τ, ‖τ‖ ≤ τ₀ → |u τ| ≤ M₀) → (∀ τ, ‖τ‖ ≤ τ₀ → ‖iteratedFDeriv ℝ p u τ‖ ≤ Mp) →
    (∀ (σ : Equiv.Perm (Fin k)) (m : Fin k → (Fin k → ℝ)), iteratedFDeriv ℝ k u 0 (m ∘ σ) = iteratedFDeriv ℝ k u 0 m) →
    |iteratedFDeriv ℝ k u 0 (fun l => Pi.single l 1)| ≤ C * (M₀ / τ₀ ^ k + M₀ ^ (1 - (k : ℝ) / p) * Mp ^ ((k : ℝ) / p))

namespace LandauKolmogorov
open Set
/-- Take one forward difference at a time. The mean value theorem realizes the
last difference as a derivative somewhere inside the sampling interval. -/
private theorem sample (d : ℝ) (hd : 0 < d) (j : ℕ) (g : ℕ → ℝ → ℝ) (M : ℝ)
    (hg : ∀ i < j, ∀ s ∈ Icc (0 : ℝ) (j * d), HasDerivAt (g i) (g (i + 1) s) s)
    (hb : ∀ s ∈ Icc (0 : ℝ) (j * d), |g 0 s| ≤ M) : ∃ y ∈ Icc (0 : ℝ) (j * d), |g j y| * d ^ j ≤ 2 ^ j * M := by
  induction j generalizing g M with
  | zero => exact ⟨0, by simp, by simpa using hb 0 (by simp)⟩
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hg hb ⊢
    have step {s} (hs : s ∈ Icc (0 : ℝ) (j * d)) : s ∈ Icc 0 (j * d + d) ∧ s + d ∈ Icc 0 (j * d + d) :=
      ⟨⟨hs.1, hs.2.trans (le_add_of_nonneg_right hd.le)⟩, add_nonneg hs.1 hd.le, add_le_add hs.2 le_rfl⟩
    obtain ⟨x, hx, hdiff⟩ := ih (fun i s => g i (s + d) - g i s) (2 * M)
      (fun i hi s hs => ((hg i (by omega) _ (step hs).2).comp_add_const s d).sub (hg i (by omega) s (step hs).1))
      (fun s hs => (abs_sub _ _).trans (by linarith only [hb _ (step hs).1, hb _ (step hs).2]))
    have sub := Icc_subset_Icc (step hx).1.1 (step hx).2.2
    have der s (hs : s ∈ Icc x (x + d)) := hg j (Nat.lt_succ_self _) s (sub hs)
    obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope (g j) (g (j + 1)) (lt_add_of_pos_right x hd)
      (fun s hs => (der s hs).continuousAt.continuousWithinAt) (fun s hs => der s (Ioo_subset_Icc_self hs))
    refine ⟨y, sub (Ioo_subset_Icc_self hy), ?_⟩; rw [add_sub_cancel_left, eq_div_iff hd.ne'] at he
    have habs := congrArg abs he; rw [abs_mul, abs_of_pos hd] at habs
    rwa [pow_succ' d, ← mul_assoc, habs, pow_succ (2 : ℝ), mul_assoc]

/-- Starting at the top derivative, propagate each sample to the whole interval
using the bound already obtained for the next derivative. -/
private theorem interval_bound {p j : ℕ} (hp : 0 < p) (hj : j ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℕ → ℝ → ℝ) (h M : ℝ), 0 < h → 0 < M →
      (∀ i < p, ∀ s ∈ Icc (0 : ℝ) h, HasDerivAt (g i) (g (i + 1) s) s) →
      (∀ s ∈ Icc (0 : ℝ) h, |g 0 s| ≤ M) → (∀ s ∈ Icc (0 : ℝ) h, |g p s| * h ^ p ≤ M) →
      ∀ s ∈ Icc (0 : ℝ) h, |g j s| * h ^ j ≤ C * M := by
  induction hj using Nat.decreasingInduction with
  | self => exact ⟨1, one_pos, fun _ _ _ _ _ _ _ hb s hs => by simpa using hb s hs⟩
  | of_succ j hj ih =>
    obtain ⟨C, hC, bound⟩ := ih
    refine ⟨C + 2 ^ j * (p : ℝ) ^ j, by positivity, fun g h M hh hM hg h0 hb s hs => ?_⟩
    have hr : (j : ℝ) * (h / p) ≤ h := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm h]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hh.le
    have sub : Icc (0 : ℝ) (j * (h / p)) ⊆ Icc 0 h := Icc_subset_Icc le_rfl hr
    obtain ⟨y, hy, hyb⟩ := sample (h / p) (by positivity) j g M
      (fun i hi x hx => hg i (by omega) x (sub hx)) (fun x hx => h0 x (sub hx))
    have hy' : |g j y| * h ^ j ≤ 2 ^ j * (p : ℝ) ^ j * M := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hyb; linarith only [hyb]
    have hdiff := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Icc (0 : ℝ) h) (f := g j) (f' := g (j + 1)) (C := C * M / h ^ (j + 1))
      (fun x hx => (hg j hj x hx).hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs, le_div_iff₀ (by positivity)]; exact bound g h M hh hM hg h0 hb x hx)
      (convex_Icc _ _) (sub hy) hs
    have hsy : ‖s - y‖ ≤ h := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith only [hs.1, hs.2, (sub hy).1, (sub hy).2]
    rw [Real.norm_eq_abs] at hdiff
    calc
      _ ≤ (C * M / h ^ (j + 1) * h + |g j y|) * h ^ j :=
        mul_le_mul_of_nonneg_right (by
          linarith only [abs_sub_abs_le_abs_sub (g j s) (g j y),
            hdiff.trans (mul_le_mul_of_nonneg_left hsy (by positivity))]) (by positivity)
      _ = C * M + |g j y| * h ^ j := by rw [add_mul, mul_assoc, pow_succ' h j, div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := by rw [add_mul]; exact add_le_add le_rfl hy'
theorem balance (j : ℕ) {p : ℕ} {M₀ Mp h : ℝ} (hp : 0 < p) (hM : 0 < M₀)
    (hMp0 : 0 < Mp) (hh : 0 < h) (he : Mp * h ^ p = M₀) : M₀ / h ^ j = M₀ ^ (1 - (j : ℝ) / p) * Mp ^ ((j : ℝ) / p) := by
  have heq : M₀ ^ ((j : ℝ) / p) = Mp ^ ((j : ℝ) / p) * h ^ j := by
    rw [← he, Real.mul_rpow hMp0.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hh.le,
      mul_div_cancel₀ _ (by positivity), Real.rpow_natCast]
  rw [Real.rpow_sub hM, Real.rpow_one, heq]; field_simp
theorem exists_step_size (p j : ℕ) (hj : j < p) (τ₀ M₀ Mp : ℝ) (hτ : 0 < τ₀) (hM : 0 < M₀) (hMp : 0 ≤ Mp) : ∃ h : ℝ,
    0 < h ∧ h ≤ τ₀ ∧ Mp * h ^ p ≤ M₀ ∧ M₀ / h ^ j ≤ M₀ / τ₀ ^ j + M₀ ^ (1 - (j : ℝ) / p) * Mp ^ ((j : ℝ) / p) := by
  have hp : 0 < p := by omega
  by_cases hc : Mp * τ₀ ^ p ≤ M₀
  · exact ⟨τ₀, hτ, le_rfl, hc, by linarith [(show 0 ≤ M₀ ^ (1 - (j : ℝ) / p) * Mp ^ ((j : ℝ) / p) by positivity)]⟩
  obtain ⟨h, ⟨hh, hlt⟩, he⟩ := intermediate_value_Ioo hτ.le
    (f := fun t => Mp * t ^ p) (by fun_prop) (show M₀ ∈ Set.Ioo _ _ from
      ⟨by simpa [zero_pow hp.ne'] using hM, lt_of_not_ge hc⟩)
  refine ⟨h, hh, hlt.le, he.le, le_add_of_nonneg_of_le (by positivity) (le_of_eq ?_)⟩
  exact balance j hp hM (pos_of_mul_pos_left (hM.trans_eq he.symm) (by positivity)) hh he
end LandauKolmogorov

open LandauKolmogorov in
theorem landauKolmogorovAtZero_holds :
  ∀ p j : ℕ, j < p → ∃ C : ℝ, 0 < C ∧ ∀ (g : ℕ → ℝ → ℝ) (τ₀ M₀ Mp : ℝ), 0 < τ₀ → 0 < M₀ → 0 ≤ Mp →
    (∀ i, i < p → ∀ s, |s| ≤ τ₀ → HasDerivAt (g i) (g (i + 1) s) s) →
    (∀ s, |s| ≤ τ₀ → |g 0 s| ≤ M₀) → (∀ s, |s| ≤ τ₀ → |g p s| ≤ Mp) →
    |g j 0| ≤ C * (M₀ / τ₀ ^ j + M₀ ^ (1 - (j : ℝ) / p) * Mp ^ ((j : ℝ) / p)) := fun p j hj => by
  obtain ⟨C, hC, bound⟩ := interval_bound (Nat.zero_lt_of_lt hj) hj.le
  refine ⟨C, hC, fun g τ₀ M₀ Mp hτ hM hMp hd h0 hpb => ?_⟩
  obtain ⟨h, hh, hle, hMh, hfin⟩ := exists_step_size p j hj τ₀ M₀ Mp hτ hM hMp
  have sub {x} (hx : x ∈ Set.Icc (0 : ℝ) h) : |x| ≤ τ₀ := (abs_of_nonneg hx.1).le.trans (hx.2.trans hle)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hfin hC.le)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact bound g h M₀ hh hM (fun i hi x hx => hd i hi x (sub hx)) (fun x hx => h0 x (sub hx))
    (fun x hx => (mul_le_mul_of_nonneg_right (hpb x (sub hx)) (by positivity)).trans hMh)
    0 ⟨le_rfl, hh.le⟩

namespace MultilinearLine
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem sum_signed_diagonal_eq_factorial_mul {j : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ)
    (hA : ∀ (σ : Equiv.Perm (Fin j)) (v : Fin j → E), A (v ∘ σ) = A v) (v : Fin j → E) :
    ∑ S : Finset (Fin j), (-1 : ℝ) ^ S.card * A (fun _ => ∑ l ∈ Sᶜ, v l) = (j.factorial : ℝ) * A v := by
  have hexp (S : Finset (Fin j)) : A (fun _ => ∑ l ∈ S, v l) =
      ∑ f : Fin j → Fin j, (if ∀ i, f i ∈ S then A (v ∘ f) else 0) := by
    rw [(A.map_sum_finset (fun _ l => v l) (fun _ => S) :), ← Finset.sum_filter]; apply Finset.sum_congr
    · ext f; simp [Fintype.mem_piFinset]
    · intro f _; rfl
  simp only [hexp, Finset.mul_sum]; rw [Finset.sum_comm]
  have hf (f : Fin j → Fin j) :
      ∑ S : Finset (Fin j), (-1 : ℝ) ^ S.card * (if ∀ i, f i ∈ Sᶜ then A (v ∘ f) else 0) =
        if Function.Bijective f then A (v ∘ f) else 0 := by
    set T := Finset.univ.image f with hT
    -- The surviving terms are indexed by subsets of the missing indices.
    have e1 (S : Finset (Fin j)) : (∀ i, f i ∈ Sᶜ) ↔ S ∈ Tᶜ.powerset := by
      rw [Finset.mem_powerset, Finset.subset_compl_comm]; simp [hT, Finset.subset_iff]
    have hbij : Tᶜ = ∅ ↔ Function.Bijective f := by
      rw [Finset.compl_eq_empty_iff, ← Finite.surjective_iff_bijective]
      exact ⟨fun h x => by simpa [hT] using (show x ∈ T by rw [h]; exact Finset.mem_univ _),
        fun h => Finset.image_univ_of_surjective h⟩
    have hsum : ∑ S ∈ Tᶜ.powerset, (-1 : ℝ) ^ S.card = if Function.Bijective f then 1 else 0 := by
      have h := congrArg (fun z : ℤ => (z : ℝ)) (Finset.sum_powerset_neg_one_pow_card (x := Tᶜ))
      simpa only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ite, Int.cast_zero, hbij] using h
    simp only [e1, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul,
      hsum, ite_mul, one_mul, zero_mul]
  simp only [hf]
  rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter (fun f : Fin j → Fin j => Function.Bijective f))
    (p := fun f : Fin j → Fin j => Function.Bijective f) (F := inferInstance) (by simp)]
  have hval (f : {f : Fin j → Fin j // Function.Bijective f}) : A (v ∘ f.val) = A v :=
    hA (Equiv.ofBijective _ f.property) v
  simp only [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_congr (Equiv.bijectiveEquiv (α := Fin j) (β := Fin j)), Fintype.card_perm, Fintype.card_fin]
theorem abs_of_diagonal {k : ℕ} {D : ℝ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin k → ℝ) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin k)) v, A (v ∘ σ) = A v)
    (h : ∀ v : Fin k → ℝ, (∀ l, |v l| ≤ 1) → |A (fun _ => v)| ≤ D) :
    |A (fun l => Pi.single l 1)| ≤ (2 : ℝ) ^ k / k.factorial * D := by
  have h0 : (0 : ℝ) < k.factorial := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ h0, mul_comm, ← abs_of_pos h0, ← abs_mul,
    sum_signed_diagonal_eq_factorial_mul A hsym (fun l => Pi.single l 1) |>.symm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 (S : Finset (Fin k)) (l) : |(∑ i ∈ S, (Pi.single i 1 : Fin k → ℝ)) l| ≤ 1 := by
    simp [Finset.sum_apply, Pi.single_apply, apply_ite abs] <;> split <;> norm_num
  calc
    _ ≤ ∑ _ : Finset (Fin k), D := Finset.sum_le_sum fun S _ => by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact h _ (h1 Sᶜ)
    _ = _ := by simp

end MultilinearLine

open MultilinearLine in
theorem landauKolmogorovMultivariateAtZero_holds : LandauKolmogorovMultivariateAtZero := fun j p hj => by
  obtain ⟨C₁, hC₁, hb⟩ := landauKolmogorovAtZero_holds p j hj
  refine ⟨(2 : ℝ) ^ j / j.factorial * C₁, by positivity, ?_⟩
  intro u τ₀ M₀ Mp hτ hM hMp hu hsize hhigh hsym; set A := iteratedFDeriv ℝ j u 0 with hA
  set R : ℝ := M₀ / τ₀ ^ j + M₀ ^ (1 - (j : ℝ) / p) * Mp ^ ((j : ℝ) / p) with hR
  have hline : ∀ w : Fin j → ℝ, ‖w‖ ≤ 1 → |A fun _ => w| ≤ C₁ * R := fun w hw => by
    have hs (s : ℝ) (h : |s| ≤ τ₀) : ‖s • w‖ ≤ τ₀ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact le_trans (b := |s| * 1) (mul_le_mul_of_nonneg_left hw (abs_nonneg _)) (by linarith)
    have := hb (fun i s => iteratedFDeriv ℝ i u (s • w) fun _ => w) τ₀ M₀ Mp hτ hM hMp
      (fun i hi s h => by
        refine (Calculus.hasDerivAt_iteratedFDeriv_along_line hi w (fun _ => w) s (hu _ (hs s h))).congr_deriv ?_
        congr 1; funext m
        cases m using Fin.cases <;> simp)
      (fun s h => by
        simp only [iteratedFDeriv_zero_apply]
        exact hsize _ (hs s h))
      (fun s h => by
        simpa only [Real.norm_eq_abs, Finset.prod_const_one, mul_one] using
          ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
            (m := fun _ => w) (b := fun _ => 1) (hhigh _ (hs s h)) (fun _ => hw))
    simpa only [zero_smul] using this
  rw [mul_assoc]
  exact abs_of_diagonal A hsym fun v hv =>
    hline v ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simpa using hv i)

open scoped ContDiff
namespace TwoCurves
theorem mixedPartial_single (p : (Fin 2 → ℝ) → imaginaryQuaternions) (l : Fin 2) :
    mixedPartial p ![l] = iteratedFDeriv ℝ 1 p 0 ![Pi.single l 1] := by simp [mixedPartial]
theorem mixedPartial_pair (p : (Fin 2 → ℝ) → imaginaryQuaternions) :
    mixedPartial p ![0, 1] = iteratedFDeriv ℝ 2 p 0 ![Pi.single 0 1, Pi.single 1 1] := by
  simp [mixedPartial, iteratedFDeriv_two_apply]
private abbrev Tri := imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions
private abbrev Path := (Fin 2 → ℝ) → imaginaryQuaternions
private def curveArgs (p v : Path) (t : Fin 2 → ℝ) : Tri := (p t, v t, p 0)

private theorem curveArgs_deriv {p v : Path} (hp : ContDiffAt ℝ 3 p 0) (hv : ContDiffAt ℝ 3 v 0)
    {r : ℕ} (hr0 : r ≠ 0) (hr : r ≤ 3) (w : Fin r → Fin 2 → ℝ) :
    iteratedFDeriv ℝ r (curveArgs p v) 0 w = (iteratedFDeriv ℝ r p 0 w, iteratedFDeriv ℝ r v 0 w, 0) := by
  have hn : (r : ℕ∞ω) ≤ 3 := by exact_mod_cast hr
  unfold curveArgs
  rw [iteratedFDeriv_prodMk hp (hv.prodMk contDiffAt_const) hn,
    iteratedFDeriv_prodMk hv contDiffAt_const hn, iteratedFDeriv_const_of_ne hr0]
  rfl

theorem expUnit_germ_injective {n : ℕ} {a b : (Fin n → ℝ) → imaginaryQuaternions} (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (he : ∀ᶠ t in 𝓝 (0 : Fin n → ℝ), expUnit (a t) = expUnit (b t)) : a =ᶠ[𝓝 0] b := by
  have close (f : (Fin n → ℝ) → imaginaryQuaternions) (hf : ContinuousAt f 0) (hf0 : f 0 = 0) :
      ∀ᶠ t in 𝓝 (0 : Fin n → ℝ), ‖f t‖ < Real.pi :=
    hf.norm.eventually (gt_mem_nhds (by simpa [hf0] using Real.pi_pos))
  filter_upwards [he, close a ha ha0, close b hb hb0] with t h hₐ hᵦ
  exact QuaternionExp.expUnitLipschitzInjective_holds.2 _ _ hₐ hᵦ h
-- The chain rule on a two-parameter germ only reads a point and three
-- partial derivatives. Its dependence on those data is smooth.
private abbrev Jet := imaginaryQuaternions × Tri × Tri × Tri
private def inputJet (u v : Path) (w : Tri := (mixedPartial u ![0, 1], mixedPartial v ![0, 1], 0)) : Jet :=
  (u 0, (mixedPartial u ![0], mixedPartial v ![0], 0), (mixedPartial u ![1], mixedPartial v ![1], 0), w)
private def transformJet (Θ : Tri → imaginaryQuaternions) (z : Jet) : Tri :=
  let x := diagonalTriple z.1
  (iteratedFDeriv ℝ 1 Θ x ![z.2.1], iteratedFDeriv ℝ 1 Θ x ![z.2.2.1],
    iteratedFDeriv ℝ 2 Θ x ![z.2.1, z.2.2.1] + iteratedFDeriv ℝ 1 Θ x ![z.2.2.2])
private theorem transformJet_smooth {Θ : Tri → imaginaryQuaternions}
    (h : ∀ a, ContDiffAt ℝ 3 Θ (diagonalTriple a)) : ContDiff ℝ 1 (transformJet Θ) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  have hp : ContDiffAt ℝ 1 (fun w : Jet => diagonalTriple w.1) z := by unfold diagonalTriple; fun_prop
  have h₁ := ((h z.1).fderiv_right (m := 1) (by norm_num)).comp z hp
  have h₂ := (((h z.1).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).comp z hp
  change ContDiffAt ℝ 1 (fun w => transformJet Θ w) z
  simp only [transformJet, ChainRuleSteps.iteratedFDeriv_one_vecCons, ChainRuleSteps.iteratedFDeriv_two_vecCons]
  have hx : ContDiffAt ℝ 1 (fun w : Jet => w.2.1) z := by fun_prop
  have hy : ContDiffAt ℝ 1 (fun w : Jet => w.2.2.1) z := by fun_prop
  have hs : ContDiffAt ℝ 1 (fun w : Jet => w.2.2.2) z := by fun_prop
  exact (h₁.clm_apply hx).prodMk ((h₁.clm_apply hy).prodMk (((h₂.clm_apply hx).clm_apply hy).add (h₁.clm_apply hs)))
end TwoCurves

open TwoCurves in
/-- The first two components of the transformed jet are independent of the
mixed partial. Set that input to zero when only first-order data are known. -/
theorem conjugatedCurveDerivStability : ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧ ∀ (a a' u u' v : Path) (ε : ℝ), 0 ≤ ε →
    a 0 = 0 → a' 0 = 0 → v 0 = 0 → ContDiffAt ℝ 3 a 0 → ContDiffAt ℝ 3 a' 0 → ContDiffAt ℝ 3 u 0 →
    ContDiffAt ℝ 3 u' 0 → ContDiffAt ℝ 3 v 0 →
    (∀ᶠ t in 𝓝 (0 : Fin 2 → ℝ), expUnit (a t) = expUnit (u t) * expUnit (v t) * (expUnit (u 0))⁻¹) →
    (∀ᶠ t in 𝓝 (0 : Fin 2 → ℝ), expUnit (a' t) = expUnit (u' t) * expUnit (v t) * (expUnit (u' 0))⁻¹) →
    ‖u 0‖ ≤ 1 → ‖u' 0‖ ≤ 1 →
    (∀ i, ‖mixedPartial u ![i]‖ ≤ K) → (∀ i, ‖mixedPartial u' ![i]‖ ≤ K) → (∀ i, ‖mixedPartial v ![i]‖ ≤ K) →
    ‖u 0 - u' 0‖ ≤ ε → (∀ i, ‖mixedPartial u ![i] - mixedPartial u' ![i]‖ ≤ ε) →
    (∀ i, ‖mixedPartial a ![i] - mixedPartial a' ![i]‖ ≤ C * ε) ∧
    (‖mixedPartial u ![0, 1]‖ ≤ K → ‖mixedPartial u' ![0, 1]‖ ≤ K → ‖mixedPartial v ![0, 1]‖ ≤ K →
      ‖mixedPartial u ![0, 1] - mixedPartial u' ![0, 1]‖ ≤ ε →
      ‖mixedPartial a ![0, 1] - mixedPartial a' ![0, 1]‖ ≤ C * ε) := fun K hK => by
  obtain ⟨Θ, U, _, hU, _, hdiag, hsm, hexp, hzero, _⟩ := conjugatedExpLogSmooth_holds
  have smoothAt (a : imaginaryQuaternions) : ContDiffAt ℝ 3 Θ (diagonalTriple a) :=
    hsm.contDiffAt (hU.mem_nhds (hdiag a))
  obtain ⟨C, hC⟩ := (transformJet_smooth smoothAt).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall (0 : Jet) (max 1 K)) (isCompact_closedBall _ _)
  refine ⟨C, C.coe_nonneg, ?_⟩
  intro a a' u u' v ε hε ha0 ha'0 hv0 hCa hCa' hCu hCu' hCv hE hE' hu hu'
    hKu hKu' hKv hd0 hd1
  have jets (b p : Path) (hb : ContDiffAt ℝ 3 b 0) (hb0 : b 0 = 0) (hp : ContDiffAt ℝ 3 p 0)
      (he : ∀ᶠ t in 𝓝 (0 : Fin 2 → ℝ), expUnit (b t) = expUnit (p t) * expUnit (v t) * (expUnit (p 0))⁻¹) :
      transformJet Θ (inputJet p v) = (mixedPartial b ![0], mixedPartial b ![1], mixedPartial b ![0, 1]) := by
    have h0 : curveArgs p v 0 = diagonalTriple (p 0) := by simp [curveArgs, diagonalTriple, hv0]
    have hs : ContDiffAt ℝ 3 (curveArgs p v) 0 := hp.prodMk (hCv.prodMk contDiffAt_const)
    have hsm' : ContDiffAt ℝ 3 Θ (curveArgs p v 0) := h0.symm ▸ smoothAt (p 0)
    have hev : ∀ᶠ t in 𝓝 (0 : Fin 2 → ℝ), curveArgs p v t ∈ U :=
      hs.continuousAt.eventually (by rw [h0]; exact hU.mem_nhds (hdiag _))
    have h : b =ᶠ[𝓝 0] Θ ∘ curveArgs p v := by
      refine expUnit_germ_injective hb.continuousAt (hsm'.comp 0 hs).continuousAt hb0
        (by simpa only [Function.comp_apply, h0] using hzero (p 0)) ?_
      filter_upwards [he, hev] with t ht hα
      simpa only [Function.comp_apply, curveArgs] using ht.trans (hexp _ hα).symm
    obtain ⟨f₁, f₂⟩ := ChainRuleSteps.iteratedFDeriv_comp12 Θ (curveArgs p v) 0 hsm' hs
    simp only [transformJet, inputJet, mixedPartial_single, mixedPartial_pair,
      (Filter.EventuallyEq.iteratedFDeriv ℝ h 1).self_of_nhds, (Filter.EventuallyEq.iteratedFDeriv ℝ h 2).self_of_nhds,
      f₁, f₂, h0, curveArgs_deriv hp hCv (r := 1) (by decide) (by decide),
      curveArgs_deriv hp hCv (r := 2) (by decide) (by decide)]
  have triple {a b : imaginaryQuaternions} (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K) : ‖((a, b, 0) : Tri)‖ ≤ K := by
    simp only [Prod.norm_def, norm_zero]; exact max_le ha (max_le hb hK)
  have hmem (p : Path) (h0 : ‖p 0‖ ≤ 1) (h1 : ∀ i, ‖mixedPartial p ![i]‖ ≤ K)
      (w : Tri) (hw : ‖w‖ ≤ K) : inputJet p v w ∈ Metric.closedBall (0 : Jet) (max 1 K) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact max_le (h0.trans (le_max_left _ _))
      ((max_le (triple (h1 0) (hKv 0)) (max_le (triple (h1 1) (hKv 1)) hw)).trans (le_max_right _ _))
  have close (w w' : Tri) (hw : ‖w‖ ≤ K) (hw' : ‖w'‖ ≤ K) (hd : ‖w - w'‖ ≤ ε) :
      dist (transformJet Θ (inputJet u v w)) (transformJet Θ (inputJet u' v w')) ≤ C * ε := by
    refine (hC.dist_le_mul _ (hmem u hu hKu w hw) _ (hmem u' hu' hKu' w' hw')).trans
      (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    rw [dist_eq_norm]
    simp only [inputJet, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_le_iff] at hd ⊢
    have h₀ := hd1 0; have h₁ := hd1 1; tauto
  have hJ := jets a u hCa ha0 hCu hE; have hJ' := jets a' u' hCa' ha'0 hCu' hE'
  refine ⟨?_, fun hKu2 hKu2' hKv2 hd2 => ?_⟩
  · have d := close 0 0 (by simpa using hK) (by simpa using hK) (by simpa using hε)
    rw [dist_eq_norm, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at d
    have e : ‖(transformJet Θ (inputJet u v)).1 - (transformJet Θ (inputJet u' v)).1‖ ≤ C * ε ∧
      ‖(transformJet Θ (inputJet u v)).2.1 - (transformJet Θ (inputJet u' v)).2.1‖ ≤ C * ε := ⟨d.1, d.2.1⟩
    rw [hJ, hJ'] at e; exact Fin.forall_fin_two.2 e
  · have d := close _ _ (triple hKu2 hKv2) (triple hKu2' hKv2)
      (by simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_le_iff]; tauto)
    rw [hJ, hJ', dist_eq_norm, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at d; exact d.2.2
end YangMills.Construction.ColdStepAtMirrorFrames
end
