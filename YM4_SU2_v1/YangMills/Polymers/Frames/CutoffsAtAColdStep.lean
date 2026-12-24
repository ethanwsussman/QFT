import YangMills.Polymers.Frames.ConvexLawsOnBalls
import YangMills.Polymers.Frames.IntegrandOfTheColdStep
noncomputable section
open scoped Quaternion
open YangMills.Construction.BlockAverages MeasureTheory

namespace YangMills.Construction.ColdStepAtMirrorFrames.CutoffExpectation
open scoped Classical
variable {ι : Type} [Fintype ι]

theorem density_nonneg (ρ : ℝ) (p : ℝ → ℝ) (Ψ : BondField ι → ℝ) (x : BondField ι) :
    0 ≤ ballDensity (cutoffFactor ρ p) Ψ x := by
  apply mul_nonneg _ (Real.exp_pos _).le
  exact Finset.prod_nonneg fun b _ => by unfold cutoffFactor; split <;> positivity

theorem density_pos {ρ : ℝ} {p : ℝ → ℝ} {Ψ : BondField ι → ℝ} {x : BondField ι}
    (hx : ∀ b, ‖x b‖ < ρ) : 0 < ballDensity (cutoffFactor ρ p) Ψ x := by
  refine mul_pos (Finset.prod_pos fun b _ => ?_) (Real.exp_pos _)
  rw [cutoffFactor, if_pos (hx b)]; exact Real.exp_pos _

theorem norm_lt_of_density_ne_zero {ρ : ℝ} {p : ℝ → ℝ} {Ψ : BondField ι → ℝ} {x : BondField ι}
    (hx : ballDensity (cutoffFactor ρ p) Ψ x ≠ 0) (b : ι) : ‖x b‖ < ρ := by
  exact norm_lt_of_radial_prod_ne_zero (r := cutoffFactor ρ p) (fun u hu => by simp [cutoffFactor, not_lt.mpr hu])
    (fun hzero => hx (by simp [ballDensity, hzero])) b

theorem density_eq_zero_off {ρ : ℝ} {p : ℝ → ℝ} {Ψ : BondField ι → ℝ} {x : BondField ι}
    (h : ¬ ∀ b, ‖x b‖ < ρ) : ballDensity (cutoffFactor ρ p) Ψ x = 0 := by
  by_contra hx; exact h (norm_lt_of_density_ne_zero hx)

theorem density_congr {ρ : ℝ} {p : ℝ → ℝ} {Φ Ψ : BondField ι → ℝ} (h : ∀ x, (∀ b, ‖x b‖ < ρ) → Φ x = Ψ x) :
    ballDensity (cutoffFactor ρ p) Φ = ballDensity (cutoffFactor ρ p) Ψ := funext fun x => by
  by_cases hx : ∀ b, ‖x b‖ < ρ
  · simp only [ballDensity, h x hx]
  · rw [density_eq_zero_off hx, density_eq_zero_off hx]

theorem ballExpectation_congr_on_ball {ρ : ℝ} {p : ℝ → ℝ} {Ψ g g' : BondField ι → ℝ} (h : ∀ η : BondField ι, (∀ b,
    ‖η b‖ < ρ) → g η = g' η) : ballExpectation (cutoffFactor ρ p) Ψ g = ballExpectation (cutoffFactor ρ p) Ψ g' :=
  BallExpectation.congr_of_density_ne_zero fun η hη => h η (norm_lt_of_density_ne_zero hη)

theorem abs_le {ρ B : ℝ} {p : ℝ → ℝ} {Ψ f : BondField ι → ℝ} (hB : 0 ≤ B)
    (hf : ∀ x, (∀ b, ‖x b‖ < ρ) → |f x| ≤ B) : |ballExpectation (cutoffFactor ρ p) Ψ f| ≤ B := by
  exact abs_ballExpectation_le_of_support hB (density_nonneg ρ p Ψ) (fun x hx => hf x (norm_lt_of_density_ne_zero hx))
end YangMills.Construction.ColdStepAtMirrorFrames.CutoffExpectation

namespace YangMills.Construction.ColdStepAtMirrorFrames
variable {F : BlockFrame}
def stepFrame (star : Bool) (a ρA : ℝ) (m : ℕ) (b : F.Site F.depth × Fin 4) (V : F.GaugeField F.top) :
    imaginaryQuaternions :=
  if star then minimizingBondCoordinate a ρA (finiteCells F) b V else bondFrameCoord a ρA m b V
def chartedEnergy (a : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) : ℝ :=
  blockEnergy a (finiteCells F) F.depth (chartedField w V) V
def ancestorSite (l : ℕ) {j : ℕ} (x : F.Site j) : F.Site l :=
  siteOfCoords l fun i => (siteCoords x i + ((F.blockSide : ℤ) ^ (l - j) - 1) / 2) / (F.blockSide : ℤ) ^ (l - j)
def chainActionBelow (a : ℝ) (S : Finset F.Cell) (X : F.FieldChain) : ℝ :=
  wilsonAction S (X 0) + a * ∑ j ∈ Finset.range F.depth, ∑ c ∈ innerBonds S (j + 1), blockFit (X j) (X (j + 1)) c
def IsMinimizingChainBelow (a : ℝ) (S : Finset F.Cell) (W : F.GaugeField F.depth) (X : F.FieldChain) : Prop :=
  X F.depth = W ∧ ∀ X' : F.FieldChain, X' F.depth = W → chainActionBelow a S X ≤ chainActionBelow a S X'
open Classical in
def chainSiteShare (a : ℝ) (S : Finset F.Cell) (y : F.Site F.depth) (X : F.FieldChain) : ℝ :=
  ∑ p ∈ innerPlaquettes S 0, (∑ x ∈ plaquetteCorners p, if ancestorSite F.depth x = y then (1 / 4 : ℝ) else 0) *
      (1 - ((plaquetteHolonomy (X 0) p : UnitQuaternion) : ℍ[ℝ]).re) +
    a * ∑ j ∈ Finset.range F.depth, ∑ c ∈ innerBonds S (j + 1),
      ((if ancestorSite F.depth c.1 = y then (1 / 2 : ℝ) else 0) +
        (if ancestorSite F.depth (c.1 + unitStep (j + 1) c.2) = y then (1 / 2 : ℝ) else 0)) *
      blockFit (X j) (X (j + 1)) c
open Classical in
def minimalSiteShare (a : ℝ) (y : F.Site F.depth) (W : F.GaugeField F.depth) : ℝ :=
  if h : ∃ X, IsMinimizingChainBelow a (finiteCells F) W X then
    chainSiteShare a (finiteCells F) y h.choose else 0
open Classical in
def cellEnergyShare (a : ℝ) (Y : F.Cell) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) : ℝ := (∑ y ∈ (sitesOfCells (finiteCells F) F.depth).filter fun y => enclosingCell y = Y,
    minimalSiteShare a y (chartedField w V)) + a / 2 * ∑ c ∈ (innerBonds (finiteCells F) F.top).filter
    (fun c => c.1 = Y ∨ c.1 + unitStep F.top c.2 = Y), blockFit (chartedField w V) V c
def coordsAboveFrame (star : Bool) (a ρA : ℝ) (m : ℕ) (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) :
    F.Site F.depth → Fin 4 → imaginaryQuaternions := fun x i => stepFrame star a ρA m (x, i) V + stepCoordinates η x i
def fieldAboveFrame (star : Bool) (a ρA : ℝ) (m : ℕ) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) : F.GaugeField F.depth := chartedField (coordsAboveFrame star a ρA m V η) V
def centredExpansion (star : Bool) (a ρA : ℝ) (m : ℕ) (f : LocalFamily) (y : F.Site F.depth) (η : StepVariable
    (finiteCells F)) (V : F.GaugeField F.top) : ℝ := subtractTrivial f F y (fieldAboveFrame star a ρA m V η)
open Classical in
def cellCentredExpansion (star : Bool) (a ρA : ℝ) (m : ℕ) (f : LocalFamily) (Y : F.Cell)
    (η : StepVariable (finiteCells F)) (V : F.GaugeField F.top) : ℝ := ∑ y ∈
    (sitesOfCells (finiteCells F) F.depth).filter (fun y => enclosingCell y = Y), centredExpansion star a ρA m f y η V
def haarRadialDensity (u : ℝ) : ℝ :=
  if u < Real.pi then (Real.sinc u) ^ 2 / (2 * Real.pi ^ 2) else 0
def haarLogRatio (w : imaginaryQuaternions) : ℝ := Real.log (haarRadialDensity ‖w‖ / haarRadialDensity 0)
def haarGapExcess (a x : ℝ) (W : F.GaugeField F.depth) (c : F.Site F.top × Fin 4) : ℝ :=
  haarGap (a * x * ‖contourAverage W c‖) - haarGap (a * x)
def stepExponent (star : Bool) (a ρA x : ℝ) (m : ℕ) (f : LocalFamily) (ν : ℝ) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) : ℝ :=
  x * (chartedEnergy a (coordsAboveFrame star a ρA m V η) V - chartedEnergy a (coordsAboveFrame star a ρA m V 0) V) -
    (∑ c ∈ innerBonds (finiteCells F) F.top, haarGapExcess a x (fieldAboveFrame star a ρA m V η) c) -
    (∑ b : FrameChordBond F, haarLogRatio (coordsAboveFrame star a ρA m V η b.1.1 b.1.2)) -
    ν * ∑ y ∈ sitesOfCells (finiteCells F) F.depth, centredExpansion star a ρA m f y η V
def cutoffWeight (ρ : ℝ) (p : ℝ → ℝ) (η : StepVariable (finiteCells F)) : ℝ :=
  ∏ b : FrameChordBond F, cutoffFactor ρ p ‖η b‖
def cutoffMean (ρ : ℝ) (p : ℝ → ℝ) (Ψ H : StepVariable (finiteCells F) → ℝ) : ℝ :=
  (∫ η, H η * (cutoffWeight ρ p η * Real.exp (- Ψ η))) / ∫ η, cutoffWeight ρ p η * Real.exp (- Ψ η)
def cellQuadratic (lam x : ℝ) (Y : F.Cell) (η : StepVariable (finiteCells F)) : ℝ :=
  ∑ b : FrameChordBond F, if enclosingCell b.1.1 = Y then x * lam / 2 * ‖η b‖ ^ 2 else 0
theorem cellQuadratic_pushforwardField {ι : Type} [Fintype ι] [DecidableEq ι] (lam x : ℝ) (z : F.Cell)
    {j : ι → (FrameChordBond F)} (hj : Function.Injective j) (ζ : BondField ι) :
    cellQuadratic lam x z (pushforwardField j ζ) =
      ∑ i, if enclosingCell (j i).1.1 = z then x * lam / 2 * ‖ζ i‖ ^ 2 else 0 := by
  unfold cellQuadratic; symm
  refine Fintype.sum_of_injective j hj _ _ (fun b hb => ?_) (fun i => ?_)
  · suffices e : pushforwardField j ζ b = 0 by simp [e]
    · exact LocalCalculus.pushforwardField_apply_of_not_mem_range j ζ b (fun k hk => hb ⟨k, hk⟩)
  · rw [LocalCalculus.pushforwardField_apply_image j hj]
def totalQuadratic (lam x : ℝ) (η : StepVariable (finiteCells F)) : ℝ := ∑ b : FrameChordBond F, x * lam / 2 * ‖η b‖ ^ 2
theorem cellQuadratic_fderiv_single (lam x : ℝ) (Y : F.Cell) (η : StepVariable (finiteCells F))
    (b : FrameChordBond F) (e : BondVector) : DifferentiableAt ℝ (cellQuadratic (F := F) lam x Y) η ∧
    fderiv ℝ (cellQuadratic (F := F) lam x Y) η (Pi.single b e) =
      if enclosingCell b.1.1 = Y then x * lam / 2 * (2 * inner ℝ (η b) e) else 0 := by
  classical
  let w (c : FrameChordBond F) := if enclosingCell c.1.1 = Y then x * lam / 2 else 0
  have he : cellQuadratic (F := F) lam x Y = fun ζ : StepVariable (finiteCells F) => ∑ c, w c * ‖ζ c‖ ^ 2 :=
    funext fun ζ => by simp [cellQuadratic, w, ite_mul]
  rw [he]
  refine ⟨(BondSumCalculus.hasFDerivAt_sum (S := Finset.univ) (η := η)
    (fun i _ => BondSumCalculus.hasFDerivAt_mul_norm_sq (w i) (η i))).differentiableAt, ?_⟩
  change fderiv ℝ _ η (bondVariation b e) = _
  rw [BondSumCalculus.fderiv_weightedNormSq_bondVariation Finset.univ w η b e, if_pos (Finset.mem_univ _)]
  by_cases h : enclosingCell b.1.1 = Y <;> simp [w, h] <;> ring
theorem contDiff_cellQuadratic_order {n : WithTop ℕ∞} (lam x : ℝ) (Y : F.Cell) :
    ContDiff ℝ n (cellQuadratic (F := F) lam x Y) := by
  refine ContDiff.sum fun b _ => ?_; split_ifs
  · exact contDiff_const.mul ((contDiff_apply ℝ _ b).norm_sq ℝ)
  · exact contDiff_const
theorem sum_cellQuadratic_eq_total (hmem : ∀ z, z ∈ finiteCells F) (lam x : ℝ) (η : StepVariable (finiteCells F)) :
    ∑ z ∈ finiteCells F, cellQuadratic lam x z η = totalQuadratic lam x η := by
  classical
  unfold cellQuadratic totalQuadratic; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_ite_eq]; simp only [hmem, if_true]
def chartedSlope (a : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    (b : F.Site F.depth × Fin 4) (e : imaginaryQuaternions) : ℝ :=
  deriv (fun u : ℝ => chartedEnergy a (Function.update w b.1 (Function.update (w b.1) b.2 (w b.1 b.2 + u • e))) V) 0
open Classical in
def cellExponent (star : Bool) (a ρA x : ℝ) (m : ℕ) (Y : F.Cell) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) : ℝ :=
  x * (∑ b : FrameChordBond F, if enclosingCell b.1.1 = Y then
      ∫ v in (0 : ℝ)..1, chartedSlope a (coordsAboveFrame star a ρA m V (v • η)) V b.1
        (toImaginary (η b)) else 0) -
    (∑ c ∈ (innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y),
      haarGapExcess a x (fieldAboveFrame star a ρA m V η) c) -
    (∑ b : FrameChordBond F, if enclosingCell b.1.1 = Y then
      haarLogRatio (coordsAboveFrame star a ρA m V η b.1.1 b.1.2) else 0)
def interactionDensity (star : Bool) (a ρA ρ lam x : ℝ) (m : ℕ) (p : ℝ → ℝ) (f : LocalFamily)
    (Y : F.Cell) (V : F.GaugeField F.top) : ℝ := - ∫ τ in (0 : ℝ)..1, cutoffMean ρ p
    (fun η => τ * stepExponent star a ρA x m f 0 V η + (1 - τ) * totalQuadratic lam x η)
    (fun η => cellExponent star a ρA x m Y V η - cellQuadratic lam x Y η)
def expansionDensity (star : Bool) (a ρA ρ x : ℝ) (m : ℕ) (p : ℝ → ℝ) (f : LocalFamily) (Y : F.Cell)
    (V : F.GaugeField F.top) : ℝ :=
  ∫ ν in (0 : ℝ)..1, cutoffMean ρ p (stepExponent star a ρA x m f ν V) fun η => cellCentredExpansion star a ρA m f Y η V
def frameDensity (star : Bool) (a ρA x : ℝ) (m : ℕ) (Y : F.Cell) (V : F.GaugeField F.top) : ℝ :=
  - x * (cellEnergyShare a Y (fun z i => stepFrame star a ρA m (z, i) V) V - minimalCellShare a (finiteCells F) Y V)

def openBallProduct (F : BlockFrame) (ρ : ℝ) : Set (StepVariable (finiteCells F)) := {η | ∀ b, ‖η b‖ < ρ}
theorem _root_.YangMills.Construction.Interpolation.RegularStepAtMinimizer.cutoffWeight_properties {ρ : ℝ} {p : ℝ → ℝ} (hρ : 0 < ρ)
    (hrim : IsRadialCutoff ρ fun u => cutoffFactor ρ p (max u 0)) :
    Measurable (cutoffWeight (F := F) ρ p) ∧ (∀ η : StepVariable (finiteCells F), 0 ≤ cutoffWeight ρ p η) ∧
      (∀ η : StepVariable (finiteCells F), η ∉ openBallProduct F ρ → cutoffWeight ρ p η = 0) ∧
      Integrable (cutoffWeight (F := F) ρ p) ∧ 0 < ∫ η : StepVariable (finiteCells F), cutoffWeight ρ p η := by
  let r : ℝ → ℝ := fun u => cutoffFactor ρ p (max u 0)
  have he : cutoffWeight (F := F) ρ p = radialWeightProd (ι := FrameChordBond F) r := funext fun η => by
    simp [cutoffWeight, radialWeightProd, r]
  rw [he]; have hcont := (hrim.contDiff_prod (ι := FrameChordBond F) hρ).continuous
  have hcs := radial_prod_hasCompactSupport (ι := FrameChordBond F) hρ.le hrim.zero
  have hnn (η : StepVariable (finiteCells F)) : 0 ≤ radialWeightProd r η :=
    Finset.prod_nonneg fun b _ => hrim.nonneg (norm_nonneg (η b))
  have hzero : radialWeightProd r (0 : StepVariable (finiteCells F)) ≠ 0 := by
    apply ne_of_gt
    refine Finset.prod_pos fun b _ => ?_; exact hrim.pos _ (norm_nonneg _) (by simpa using hρ)
  refine ⟨hcont.measurable, hnn, fun η hη => ?_, hcont.integrable_of_hasCompactSupport hcs,
    hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs hnn hzero⟩
  exact Classical.byContradiction fun h => hη (norm_lt_of_radial_prod_ne_zero hrim.zero h)
structure IsRegularStep (a ρA ρ lam x M : ℝ) (m : ℕ) (p : ℝ → ℝ) (f : LocalFamily)
    (V : F.GaugeField F.top) : Prop where
  cutoffWeight_nonneg : ∀ η : StepVariable (finiteCells F), 0 ≤ cutoffWeight ρ p η
  cutoffWeight_eq_zero_of_not_mem : ∀ η : StepVariable (finiteCells F), η ∉ openBallProduct F ρ → cutoffWeight ρ p η = 0
  integrable_cutoffWeight : Integrable (cutoffWeight (F := F) ρ p)
  integral_cutoffWeight_pos : 0 < ∫ η : StepVariable (finiteCells F), cutoffWeight ρ p η
  bound_nonneg : 0 ≤ M
  continuousOn_cellExponent : ∀ Y, ContinuousOn (cellExponent false a ρA x m Y V) (openBallProduct F ρ)
  continuousOn_cellCentredExpansion : ∀ Y,
    ContinuousOn (fun η => cellCentredExpansion false a ρA m f Y η V) (openBallProduct F ρ)
  abs_cellExponent_le : ∀ Y, ∀ η ∈ openBallProduct F ρ, |cellExponent false a ρA x m Y V η| ≤ M
  abs_cellCentredExpansion_le : ∀ Y, ∀ η ∈ openBallProduct F ρ, |cellCentredExpansion false a ρA m f Y η V| ≤ M
  stepExponent_eq_sum : ∀ η ∈ openBallProduct F ρ, stepExponent false a ρA x m f 0 V η =
    ∑ Y ∈ finiteCells F, cellExponent false a ρA x m Y V η
end YangMills.Construction.ColdStepAtMirrorFrames
