import YangMills.Polymers.Contours.ConstantsOfTheColdChain
import YangMills.Polymers.Chains.SecondDifferencesAsLimits
import YangMills.Polymers.Contours.CutOnTheQuaternionsProof
import YangMills.Polymers.Frames.MirrorOfAMovedTopForm
import YangMills.Polymers.Frames.DerivativesOfAWeightedMean
import YangMills.Polymers.Bounds.LeastActionOfAFrameOnItsTorus
namespace YangMills.Construction.ColdStepAtMirrorFrames
open scoped Classical
open BlockAverages
noncomputable section
theorem _root_.YangMills.Construction.BlockAverages.IsLargeCubicTorus.extent_ge
    {F : BlockFrame} (h : IsLargeCubicTorus F) {m : ℕ} (hm : m ≤ 64) (i : Fin 4) : m ≤ F.extent i := by
  obtain ⟨n, hn, hs⟩ := h; exact (hs i).symm ▸ hm.trans hn
def diagonalTriple (r : imaginaryQuaternions) :
    imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions := (r, 0, r)
def ConjugatedExpLogSmooth : Prop :=
  ∃ (Θ : imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions → imaginaryQuaternions)
    (U : Set (imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions)) (C : ℝ), IsOpen U ∧ 0 ≤ C ∧
    (∀ r, diagonalTriple r ∈ U) ∧ ContDiffOn ℝ 3 Θ U ∧
    (∀ z ∈ U, expUnit (Θ z) = expUnit z.1 * expUnit z.2.1 * (expUnit z.2.2)⁻¹) ∧ (∀ r, Θ (diagonalTriple r) = 0) ∧
    (∀ (r : imaginaryQuaternions) (j : ℕ), ‖r‖ ≤ 1 → j ≤ 3 → ‖iteratedFDeriv ℝ j Θ (diagonalTriple r)‖ ≤ C) ∧
    (∀ z : imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions, fderiv ℝ Θ 0 z = z.1 + z.2.1 - z.2.2) ∧
    (∀ r, AnalyticAt ℝ Θ (diagonalTriple r)) ∧
    ∀ (r : imaginaryQuaternions) (z : imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions),
      ‖r‖ ≤ 1 → ‖fderiv ℝ Θ (diagonalTriple r) z - fderiv ℝ Θ 0 z‖ ≤ C * ‖r‖ * ‖z‖

def finestSide (F : BlockFrame) (i : Fin 4) : ℕ := F.period 0 i
def constantCurvatureField (F : BlockFrame) (X : imaginaryQuaternions) (μ ν : Fin 4) (l : ℕ) :
    F.GaugeField 0 := fun z i =>
  let N : ℝ := finestSide F μ
  let κ : ℝ := 2 * Real.pi * l / N ^ 2
  if i = ν then expUnit ((κ * siteCoords z μ) • X)
  else if i = μ ∧ siteCoords z μ + 1 = finestSide F μ then expUnit ((- κ * N * siteCoords z ν) • X)
  else 1
def constantCurvatureChain (F : BlockFrame) (X : imaginaryQuaternions) (μ ν : Fin 4) (l : ℕ) : (j : ℕ) → F.GaugeField j
  | 0 => constantCurvatureField F X μ ν l
  | j + 1 => fun y i => polarUnit (contourAverage (constantCurvatureChain F X μ ν l j) (y, i))
variable {F : BlockFrame}
def linearFluxAngle (g : ℝ) (μ ν : Fin 4) (φ : (Fin 4 → ℤ) → ℝ) (z : Fin 4 → ℤ) (i : Fin 4) : ℝ :=
  φ (z + Pi.single i 1) - φ z + if i = ν then g * (z μ : ℝ) else 0
def IsAbelianLinearAlong {j : ℕ} (X : imaginaryQuaternions) (g : ℝ) (μ ν : Fin 4) (U : F.GaugeField j) : Prop :=
  ∃ φ : (Fin 4 → ℤ) → ℝ, ∀ z i, U (siteOfCoords j z) i = expUnit (linearFluxAngle g μ ν φ z i • X)
def IsAbelianLinearPair {j : ℕ} (X : imaginaryQuaternions) (g : ℝ) (μ ν : Fin 4) (U : F.GaugeField j)
    (V : F.GaugeField (j + 1)) : Prop := ∃ φ : (Fin 4 → ℤ) → ℝ, (∀ z i, U (siteOfCoords j z) i =
    expUnit (linearFluxAngle g μ ν φ z i • X)) ∧ ∀ z i, V (siteOfCoords (j + 1) z) i =
    expUnit (linearFluxAngle ((F.blockSide : ℝ) ^ 2 * g) μ ν (fun z => φ fun k => (F.blockSide : ℤ) * z k) z i • X)
def levelFlux (F : BlockFrame) (μ : Fin 4) (l j : ℕ) : ℝ := 2 * Real.pi * l / (F.period j μ : ℝ) ^ 2
def ConstantCurvatureChainAbelian : Prop := ∀ (F : BlockFrame) (X : imaginaryQuaternions)
    (μ ν : Fin 4) (n l : ℕ), Odd F.blockSide → (∀ i, F.extent i = n) → 0 < n → ‖X‖ = 1 → μ < ν →
    2 * Real.pi * l / (n : ℝ) ^ 2 ≤ 1 → ∀ j, j ≤ F.top → IsAbelianLinearAlong X (levelFlux F μ l j) μ ν
    (constantCurvatureChain F X μ ν l j) ∧ (j < F.top → IsAbelianLinearPair X (levelFlux F μ l j) μ ν
    (constantCurvatureChain F X μ ν l j) (constantCurvatureChain F X μ ν l (j + 1)))

def MinimalActionGaugeInvariant : Prop := ∀ (F : BlockFrame) (a : ℝ) (S : Finset F.Cell) (k : ℕ), k ≤
    F.top → 0 < F.blockSide → ∀ (γ : F.Site k → UnitQuaternion) (W : F.GaugeField k),
    minimalAction a S k (gaugeTransform γ W) = minimalAction a S k W

def LinearFieldChartGauge : Prop :=
  ∀ (F : BlockFrame) (X : imaginaryQuaternions) (g : ℝ) (μ ν : Fin 4) (n : ℕ), Odd F.blockSide →
    (∀ i, F.extent i = n) → 3 ≤ n → ‖X‖ = 1 → μ < ν →
    ∀ (U : F.GaugeField F.depth) (V : F.GaugeField F.top), IsAbelianLinearPair X g μ ν U V →
      ∃ (γ : F.Site F.depth → UnitQuaternion) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions),
        (∀ z, γ (cellCentre F.depth z) = 1) ∧
        (∀ x, ∃ β : ℝ, γ x = expUnit (β • X)) ∧ (∀ x i, gaugeTransform γ U x i = chartedField w V x i) ∧
        (∀ b, IsAxialTreeBond b → w b.1 b.2 = 0) ∧ ∀ x i, ‖w x i‖ ≤ (F.blockSide : ℝ) ^ 2 * |g|

def AdmissibleParametersExist : Prop := ∀ (a δ₁ : ℝ) (L : ℕ) (lam ρA σA cg : ℝ) (N : ℕ → ℝ), 1 ≤
    a → Odd L → ColdChain.ColdChainConstants a δ₁ L lam ρA σA cg N → ∃ c : ColdChainParameters, c.δ₁ =
    δ₁ ∧ c.δ' = δ₁ / 4 ∧ c.lam = lam ∧ c.ρA = ρA ∧ c.σA = σA ∧ c.cg = cg ∧ c.N = N ∧ c.Admissible a L

def ConstantCurvatureMinimalAction : Prop :=
  ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a → Odd L → c.Admissible a L → ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ (F : BlockFrame) (X : imaginaryQuaternions) (μ ν : Fin 4) (n l : ℕ), F.blockSide = L →
      (∀ i, F.extent i = n) → 64 ≤ n → ‖X‖ = 1 → μ < ν → 2 * Real.pi * l / (n : ℝ) ^ 2 ≤ γ₀ →
      (∀ W' : F.GaugeField F.depth, blockEnergy a (finiteCells F) F.depth (constantCurvatureChain F X μ ν l F.depth)
            (constantCurvatureChain F X μ ν l F.top) ≤
          blockEnergy a (finiteCells F) F.depth W' (constantCurvatureChain F X μ ν l F.top)) ∧
      minimalAction a (finiteCells F) F.top (constantCurvatureChain F X μ ν l F.top) =
        ((n : ℝ) * (L : ℝ) ^ F.top) ^ 4 * (1 - Real.cos (2 * Real.pi * l / ((n : ℝ) * (L : ℝ) ^ F.top) ^ 2))

def constantCurvatureMinimalActionStatement : Prop := ConstantCurvatureMinimalAction

def ColdChainAtSmallCoordinates : Prop := ∀ a : ℝ, 0 < a → ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L →
    ∀ floor : ℕ → ℝ, ∃ (lam ρ σA cg : ℝ) (N : ℕ → ℝ),
      (∀ k, floor k ≤ N k) ∧ ColdChain.ColdChainConstants a δ L lam ρ σA cg N

section
def BlocksCoverLowerLevel : Prop := ∀ F : BlockFrame, Odd F.blockSide → (∀ i, 0 < F.extent i) → ∀ x : F.Site F.depth,
    x ∈ sitesOfCells (finiteCells F) F.depth
theorem BlocksCoverLowerLevel.mem_chordBonds_iff {F : BlockFrame} (hcover : BlocksCoverLowerLevel) (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i)
    (b : F.Site F.depth × Fin 4) : b ∈ chordBonds (finiteCells F) ↔ ¬ IsAxialTreeBond b := by
  simp only [chordBonds, innerBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
  have h := hcover F hL hs; exact ⟨fun hb => hb.2, fun hb => ⟨⟨h _, h _⟩, hb⟩⟩
theorem BlocksCoverLowerLevel.chartedField_congr {F : BlockFrame} (hcover : BlocksCoverLowerLevel)
    (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i)
    {w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions} (V : F.GaugeField F.top)
    (h : ∀ b ∈ chordBonds (finiteCells F), w b.1 b.2 = w' b.1 b.2) : chartedField w V = chartedField w' V :=
  chartedField_eq_of_agree_off_tree V fun x i ht => h (x, i) ((hcover.mem_chordBonds_iff hL hs _).2 ht)
open scoped Quaternion
def ChartedFieldContourBound : Prop :=
  ∀ (F : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) (ε : ℝ),
    Odd F.blockSide → (∀ i, 2 ≤ F.extent i) → 0 ≤ ε → (∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2‖ ≤ ε) →
    ∀ (c : F.Site F.top × Fin 4) (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)), h ∈ centredCube F.blockSide →
      ‖((pathHolonomy (chartedField w V) (refineSite c.1) (bondContour F.blockSide h π c.2) *
          (V c.1 c.2)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤
        5 * (F.blockSide : ℝ) * ε

end

abbrev transferSite (G : BlockFrame) {k : ℕ} (x : F.Site k) : G.Site k := FrameTransfer.transferSite G k x
def transferField (G : BlockFrame) {k : ℕ} (W : F.GaugeField k) : G.GaugeField k := fun x i => W (transferSite F x) i
structure SharePeriods (F G : BlockFrame) (K : ℕ) : Prop where
  blockSide_eq : F.blockSide = G.blockSide
  blockSide_odd : Odd F.blockSide
  extent_pos_left : ∀ i, 0 < F.extent i
  extent_pos_right : ∀ i, 0 < G.extent i
  le_top_left : K ≤ F.top
  le_top_right : K ≤ G.top
  period_eq : ∀ k, k ≤ K → ∀ i, F.period k i = G.period k i
def chartEnergyOnSegment (a : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (w dw : F.Site F.depth → Fin 4 →
    imaginaryQuaternions) (τ : ℝ) : ℝ := blockEnergy a S F.depth (chartedField (fun x i => w x i + τ • dw x i) V) V
theorem chartCriticalPointIsMinimal : ∀ (F : BlockFrame) (a κ r σ : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top)
      (w₀ w₁ : F.Site F.depth → Fin 4 → imaginaryQuaternions), 0 < κ → HasCoerciveHessian a κ r σ S V →
      (∀ b, b ∉ chordBonds S → w₀ b.1 b.2 = 0) → (∀ b, b ∉ chordBonds S → w₁ b.1 b.2 = 0) →
      (∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → (∀ b ∈ chordBonds S, ‖w₀ b.1 b.2 + τ • (w₁ b.1 b.2 - w₀ b.1 b.2)‖ ≤ r) ∧
        IsCold S F.depth σ (chartedField (fun x i => w₀ x i + τ • (w₁ x i - w₀ x i)) V)) →
      (∃ ψ : ℝ → ℝ, HasDerivAt ψ 0 0 ∧
        IsLocalMin (fun t => chartEnergyOnSegment a S V w₀ (fun x i => w₁ x i - w₀ x i) t - ψ t) 0) →
      blockEnergy a S F.depth (chartedField w₀ V) V + κ * (∑ b ∈ chordBonds S, ‖w₁ b.1 b.2 - w₀ b.1 b.2‖ ^ 2) / 2 ≤
        blockEnergy a S F.depth (chartedField w₁ V) V := fun F a lam ρ σ S V w₀ w₁ hlam hfloor h0 h1 hseg hcrit => by
  set dw : F.Site F.depth → Fin 4 → imaginaryQuaternions := fun x i => w₁ x i - w₀ x i with hdw
  set φ : ℝ → ℝ := chartEnergyOnSegment a S V w₀ dw with hφ
  have hend0 : φ 0 = blockEnergy a S F.depth (chartedField w₀ V) V := by simp [hφ, chartEnergyOnSegment]
  have hend1 : φ 1 = blockEnergy a S F.depth (chartedField w₁ V) V := by simp [hφ, chartEnergyOnSegment, hdw]
  rw [← hend0, ← hend1]; change φ 0 + lam * (∑ b ∈ chordBonds S, ‖dw b.1 b.2‖ ^ 2) / 2 ≤ φ 1
  by_cases hzero : ∀ b ∈ chordBonds S, dw b.1 b.2 = 0
  · have hall (x) (i) : dw x i = 0 := by
      if hb : (x, i) ∈ chordBonds S then exact hzero _ hb else ?neg
      · simp only [hdw, h0 (x, i) hb, (h1 (x, i) hb :), sub_zero]
    simp [hφ, chartEnergyOnSegment, hall]
  · push_neg at hzero; obtain ⟨b₀, hb₀, hne⟩ := hzero
    have hκ : 0 < lam * ∑ b ∈ chordBonds S, ‖dw b.1 b.2‖ ^ 2 := by
      apply mul_pos hlam; apply Finset.sum_pos' (fun _ _ => by positivity)
      exact ⟨b₀, hb₀, by have := norm_pos_iff.2 hne; positivity⟩
    refine Calculus.quadratic_lower_of_stationary_support φ _ hκ (@fun τ hτ0 hτ1 => ?_) hcrit
    obtain ⟨hρ, hcold⟩ := hseg τ hτ0 hτ1
    have hoff (b) (hb : b ∉ chordBonds S) : (w₀ b.1 b.2 + τ • dw b.1 b.2) = 0 := by
      simp only [hdw, h0 b hb, h1 b hb, sub_zero, smul_zero, add_zero]
    have hoff' (b) (hb : b ∉ chordBonds S) : dw b.1 b.2 = 0 := by simp only [hdw, h0 b hb, h1 b hb, sub_zero]
    have := hfloor (fun x i => w₀ x i + τ • dw x i) dw hoff hoff' hρ hcold
    have hshift : (fun s : ℝ => blockEnergy a S F.depth
        (chartedField (fun x i => (w₀ x i + τ • dw x i) + s • dw x i) V) V) = fun s => φ (τ + s) := funext fun s => by
      simp only [hφ, chartEnergyOnSegment, add_smul, add_assoc]
    rw [hshift] at this
    rwa [(funext fun s => deriv_comp_const_add φ τ s), deriv_comp_const_add (deriv φ) τ 0, add_zero] at this

def sumCellSharesEqAction : Prop := ∀ (F : BlockFrame) (a : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top), 0 ≤ a → Odd F.blockSide → (∀ i, 2 ≤ F.extent i) →
    ∑ Y ∈ finiteCells F, minimalCellShare a (finiteCells F) Y V = minimalAction a (finiteCells F) F.top V ∧
    ∑ Y ∈ finiteCells F, cellEnergyShare a Y w V = chartedEnergy a w V

def HaarLogRatioNearZero : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ v : imaginaryQuaternions, ‖v‖ ≤ 1 → ContDiffAt ℝ 3 haarLogRatio v ∧
    (∀ e : imaginaryQuaternions, |fderiv ℝ haarLogRatio v e| ≤ C * ‖e‖) ∧
    ∀ e e' : imaginaryQuaternions, |fderiv ℝ (fun z => fderiv ℝ haarLogRatio z e) v e'| ≤ C * ‖e‖ * ‖e'‖

section
open Set
theorem cutoffFactor_antitone {ρ : ℝ} {p : ℝ → ℝ} (hρ : 0 < ρ) (hp : IsCutoff ρ p)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : cutoffFactor ρ p v ≤ cutoffFactor ρ p u := by
  by_cases hv : v < ρ
  · simp only [cutoffFactor, if_pos hv, if_pos (huv.trans_lt hv)]
    exact Real.exp_le_exp.mpr (neg_le_neg (cutoff_mono hρ hp hu huv hv))
  · rw [cutoffFactor, if_neg hv]; exact (hp.cutoffFactor_nonneg_le_one hu).1
theorem cutoffFactor_isRadialCutoff : CutoffFactorIsRadialCutoff := fun ρ p hρ hp => by
  let r : ℝ → ℝ := fun u => cutoffFactor ρ p (max u 0)
  have hone (u : ℝ) (hu : u ≤ 5 * ρ / 8) : r u = 1 := by
    have h : max u 0 ≤ 5 * ρ / 8 := max_le hu (by positivity)
    rw [show r u = cutoffFactor ρ p (max u 0) by rfl, cutoffFactor, if_pos (by linarith),
      hp.vanish_small _ (le_max_right _ _) h, neg_zero, Real.exp_zero]
  have hzero (u : ℝ) (hu : ρ ≤ u) : r u = 0 := by
    simp only [r, cutoffFactor, if_neg (not_lt.mpr (hu.trans (le_max_left _ _)))]
  refine ⟨fun u hu h => ?_, hzero, fun u _ => hone u,
    (QuaternionCutoff.cutoffFactor_clamped_contDiff ρ p hρ hp).of_le (by simp), ?_⟩
  · simpa [r, cutoffFactor, max_eq_left hu, h] using Real.exp_pos (-p u)
  · have ha : Antitone r := fun _ _ huv => cutoffFactor_antitone hρ hp (le_max_right _ _) (max_le_max huv le_rfl)
    exact fun _ _ => ha.deriv_nonpos
end

section
open MeasureTheory
noncomputable def cutoffLaw (F : BlockFrame) (ρ : ℝ) (p : ℝ → ℝ) : Measure (StepVariable (finiteCells F)) :=
  volume.withDensity fun η => ENNReal.ofReal (cutoffWeight ρ p η)
def CutoffMeanIsGibbsMean : Prop := ∀ (F : BlockFrame) (ρ : ℝ) (p : ℝ → ℝ), 0 < ρ → IsCutoff ρ p →
    IsFiniteMeasure (cutoffLaw F ρ p) ∧ cutoffLaw F ρ p ≠ 0 ∧ (∀ᵐ η ∂cutoffLaw F ρ p, ∀ b, ‖η b‖ < ρ) ∧
      ∀ Ψ H : StepVariable (finiteCells F) → ℝ, cutoffMean ρ p Ψ H = gibbsMean (cutoffLaw F ρ p) Ψ H
end

def IsBoundedContinuousOn (ι : Type) (ρ : ℝ) (f : BondField ι → ℝ) : Prop :=
  ContinuousOn f (openPolyball ι ρ) ∧ ∃ M, ∀ η ∈ openPolyball ι ρ, |f η| ≤ M
-- Bounded Continuous
section
variable {ι : Type} {ρ : ℝ} {f g : BondField ι → ℝ}
theorem IsBoundedContinuousOn.const (c : ℝ) : IsBoundedContinuousOn ι ρ (fun _ => c) :=
  ⟨continuousOn_const, |c|, fun _ _ => le_rfl⟩
theorem IsBoundedContinuousOn.add (hf : IsBoundedContinuousOn ι ρ f) (hg : IsBoundedContinuousOn ι ρ g) :
    IsBoundedContinuousOn ι ρ (fun η => f η + g η) := by
  obtain ⟨cf, M, hM⟩ := hf
  exact match hg with | ⟨cg, N, hN⟩ => ⟨cf.add cg, M + N, fun η hη => (abs_add_le _ _).trans (add_le_add (hM η hη) (hN η hη))⟩
theorem IsBoundedContinuousOn.mul (hf : IsBoundedContinuousOn ι ρ f) (hg : IsBoundedContinuousOn ι ρ g) :
    IsBoundedContinuousOn ι ρ (fun η => f η * g η) := by
  obtain ⟨⟨cf, M, hM⟩, ⟨cg, N, hN⟩⟩ := hf, hg
  refine ⟨cf.mul cg, |M| * |N|, fun η hη => ?_⟩; rw [abs_mul]
  exact mul_le_mul ((hM η hη).trans (le_abs_self M)) ((hN η hη).trans (le_abs_self N)) (abs_nonneg _) (abs_nonneg _)
theorem IsBoundedContinuousOn.sum {α : Type} (s : Finset α) (h : α → BondField ι → ℝ)
    (hh : ∀ a ∈ s, IsBoundedContinuousOn ι ρ (h a)) : IsBoundedContinuousOn ι ρ (fun η => ∑ a ∈ s, h a η) := by
  choose! M hM using fun a ha => (hh a ha).2
  exact ⟨continuousOn_finsetSum _ fun a ha => (hh a ha).1, ∑ a ∈ s, M a, fun η hη =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => hM a ha η hη)⟩
theorem IsBoundedContinuousOn.norm_sq_apply (hρ : 0 < ρ) (b : ι) : IsBoundedContinuousOn ι ρ (fun η => ‖η b‖ ^ 2) := by
  refine ⟨(((continuous_apply b).norm).pow 2).continuousOn, ρ ^ 2, fun η hη => ?_⟩
  rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hη b).le 2
end

def bondListDist {j k : ℕ} (y : F.Site j) (c : Fin k → F.Site j × Fin 4) : ℕ :=
  Finset.univ.sup fun l : Fin k => siteSupDist y (c l).1
structure ColdEstimatesBelow (a δ : ℝ) (N : ℕ → ℝ) (W : F.GaugeField F.depth) : Prop where
  minimalAction_analytic : ∀ (k : ℕ) (c : Fin k → F.Site F.depth × Fin 4) (X : Fin k → imaginaryQuaternions),
    AnalyticAt ℝ (fun τ : Fin k → ℝ => minimalAction a (finiteCells F) F.depth (leftTranslate (bondSpread c X τ) W)) 0
  siteShare_analytic : ∀ (y : F.Site F.depth) (k : ℕ) (c : Fin k → F.Site F.depth × Fin 4)
    (X : Fin k → imaginaryQuaternions),
    AnalyticAt ℝ (fun τ : Fin k → ℝ => minimalSiteShare a y (leftTranslate (bondSpread c X τ) W)) 0
  siteShare_deriv_decay : ∀ (y : F.Site F.depth) (k : ℕ) (c : Fin k → F.Site F.depth × Fin 4)
    (X : Fin k → imaginaryQuaternions), 1 ≤ k →
    AreUnitVectors X → |bondDeriv (minimalSiteShare a y) W c X| ≤ N k * Real.exp (-δ * bondListDist y c)
  siteShare_gauge_invariant : ∀ (y : F.Site F.depth) (γ : F.Site F.depth → UnitQuaternion),
    minimalSiteShare a y (gaugeTransform γ W) = minimalSiteShare a y W
  siteShare_translate : ∀ y h : F.Site F.depth, minimalSiteShare a (y + h) (translateField h W) = minimalSiteShare a y W
structure ColdComparisonBelow (a δ δ₂ s s₀ : ℝ) (N : ℕ → ℝ) {F' : BlockFrame} (W : F.GaugeField F.depth)
    (W' : F'.GaugeField F'.depth) (y : F.Site F.depth) (y' : F'.Site F'.depth) (r : ℕ) : Prop where
  siteShare_deriv_close : ∀ (k : ℕ) (h : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions),
    (∀ l, BondWithinRadius r (h l)) → AreUnitVectors X →
    |bondDeriv (minimalSiteShare a y) W (bondsAt y h) X - bondDeriv (minimalSiteShare a y') W' (bondsAt y' h) X| ≤
      derivativeScale s k * N k * Real.exp (-δ * r)
  minimalAction_firstDeriv_close : s ≤ s₀ → 2 ≤ r → ∀ (i : Fin 4) (X : Fin 1 → imaginaryQuaternions), AreUnitVectors X →
    |bondDeriv (minimalAction a (finiteCells F) F.depth) W (bondsAt y fun _ => (0, i)) X -
      bondDeriv (minimalAction a (finiteCells F') F'.depth) W' (bondsAt y' fun _ => (0, i)) X| ≤
      N 0 * s * Real.exp (-(δ₂ * r))

def AdmissibleMomentBounds {ι P : Type} [Fintype ι] [DecidableEq ι] [Fintype P]
    (ρ m r S : ℝ) (p : ℝ → ℝ) (pos : ι → P) (D : P → P → ℝ) (Φ : BondField ι → ℝ) : Prop :=
  ∀ z, ballExpectation (cutoffFactor ρ p) Φ (weightedSqNormNear r pos D z) ≤ 8 * S ^ 2 / m
def AdmissibleMomentBoundsHold : Prop := ∀ (ι P : Type) [Fintype ι] [DecidableEq ι] [Fintype P]
    (ρ m r S : ℝ) (p : ℝ → ℝ) (pos : ι → P) (D : P → P → ℝ) (Φ : BondField ι → ℝ), 0 < ρ → 0 < m → 0 < r →
    IsCutoff ρ p → IsPseudoMetricOnBonds D → IsAdmissiblePotential ρ m r (fun b b' => D (pos b) (pos b')) Φ →
    (∀ z, ∑ b, Real.exp (-(r / 4 * D (pos b) z)) ≤ S) → AdmissibleMomentBounds ρ m r S p pos D Φ

open MeasureTheory in
theorem cutoffMeanIsGibbsMean_of_cutoffFactorIsRadialCutoff (hRadial : CutoffFactorIsRadialCutoff) :
    CutoffMeanIsGibbsMean := fun F ρ p hρ hp => by
  obtain ⟨hm, hnonneg, hsupp, hint, hpos⟩ :=
    Interpolation.RegularStepAtMinimizer.cutoffWeight_properties (F := F) hρ (hRadial ρ p hρ hp)
  refine ⟨isFiniteMeasure_withDensity_ofReal hint.2, fun h0 => ?_, ?_, fun Ψ H => ?_⟩
  · have h1 := (withDensity_eq_zero_iff hm.ennreal_ofReal.aemeasurable).mp h0
    have h2 : cutoffWeight (F := F) ρ p =ᵐ[volume] 0 :=
      Filter.Eventually.mono h1 fun η hη => le_antisymm (ENNReal.ofReal_eq_zero.mp hη) (hnonneg η)
    rw [integral_congr_ae h2] at hpos; simp at hpos
  · rw [cutoffLaw, ae_withDensity_iff hm.ennreal_ofReal]
    refine Filter.Eventually.of_forall fun η hη => ?_
    change η ∈ openBallProduct F ρ; exact Classical.byContradiction fun h => hη (by simp [hsupp η h])
  · have key (g : StepVariable (finiteCells F) → ℝ) : ∫ η, g η ∂cutoffLaw F ρ p = ∫ η, cutoffWeight ρ p η * g η := by
      rw [cutoffLaw, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun η => by simp [ENNReal.toReal_ofReal (hnonneg η)]
    unfold cutoffMean gibbsMean; rw [key, key]; congr 1
    · apply integral_congr_ae; refine Filter.Eventually.of_forall fun η => ?_
      simp only; ring

def expFlow {j : ℕ} (B : F.Site j → Fin 4 → imaginaryQuaternions) (W : F.GaugeField j) (u : ℝ) : F.GaugeField j :=
  leftTranslate (fun y i => u • B y i) W
def DerivBoundAlongFlow : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : BlockFrame) (j : ℕ)
    (T : Finset (F.Site j × Fin 4)) (G : F.GaugeField j → E) (W : F.GaugeField j)
    (B : F.Site j → Fin 4 → imaginaryQuaternions) (M : ℕ → ℝ), (∀ b, b ∈ T) → (∀ l, 0 ≤ M l) →
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → ContDiffThreeAlongBonds G (expFlow B W u)) →
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∀ (l : ℕ) (c : Fin l → F.Site j × Fin 4) (X : Fin l → imaginaryQuaternions), 1 ≤ l → l ≤ 3 →
      AreUnitVectors X → ‖bondDeriv G (expFlow B W u) c X‖ ≤ M l) →
    ∀ (k : ℕ) (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ 2 → AreUnitVectors X →
      ‖bondDeriv G (expFlow B W 1) c X - bondDeriv G W c X‖ ≤ C₀ * (M 1 + M 2 + M 3) * ∑ b ∈ T, ‖B b.1 b.2‖

namespace RegularFamilyDerivs
theorem bondDeriv_sub_const_sub {j k : ℕ} (G : F.GaugeField j → ℝ) (a : ℝ) (W W' : F.GaugeField j)
    (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions) : bondDeriv (fun V => G V - a) W c X -
    bondDeriv (fun V => G V - a) W' c X = bondDeriv G W c X - bondDeriv G W' c X := by
  cases k with
  | zero => simp only [bondDeriv, iteratedFDeriv_zero_apply]; ring
  | succ n => simp only [bondDeriv_sub_const_of_ne_zero (Nat.succ_ne_zero n)]

/-- Compare the centered derivative at the two ends of a regular flow segment. -/
theorem exists_regular_flow_bound (hflow : DerivBoundAlongFlow) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (σ δ E E₃ : ℝ) (f : LocalFamily) (F : BlockFrame)
      (y : F.Site F.depth) (T : Finset (F.Site F.depth × Fin 4)) (W : F.GaugeField F.depth)
      (B : F.Site F.depth → Fin 4 → imaginaryQuaternions) (k : ℕ)
      (c : Fin k → F.Site F.depth × Fin 4) (X : Fin k → imaginaryQuaternions),
      0 ≤ δ → 0 ≤ E → E ≤ E₃ → (∀ b, b ∈ T) → (∀ U, IsSmallCurvature σ U → ContDiffThreeAlongBonds (f F y) U) →
      (∀ (U : F.GaugeField F.depth) (l : ℕ) (d : Fin l → F.Site F.depth × Fin 4)
        (Z : Fin l → imaginaryQuaternions), IsSmallCurvature σ U → 1 ≤ l → l ≤ 3 →
        AreUnitVectors Z → |bondDeriv (f F y) U d Z| ≤
          (if l = 3 then E₃ else E) / torusDecayFactor L δ (bondSpan y d)) →
      (∀ u : ℝ, 0 ≤ u → u ≤ 1 → IsSmallCurvature σ (expFlow B W u)) → k ≤ 2 → AreUnitVectors X →
      |bondDeriv (subtractTrivial f F y) (expFlow B W 1) c X -
        bondDeriv (subtractTrivial f F y) W c X| ≤ C * E₃ * ∑ b ∈ T, ‖B b.1 b.2‖ := by
  obtain ⟨C, hC, hflow⟩ := hflow; refine ⟨3 * C, by positivity, ?_⟩
  intro L σ δ E E₃ f F y T W B k c X hδ hE hEE hT hsm hdec hfl hk hX
  have hbd (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) (l : ℕ)
      (d : Fin l → F.Site F.depth × Fin 4) (Z : Fin l → imaginaryQuaternions)
      (hl₁ : 1 ≤ l) (hl₃ : l ≤ 3) (hZ : AreUnitVectors Z) : ‖bondDeriv (f F y) (expFlow B W u) d Z‖ ≤ E₃ := by
    rw [Real.norm_eq_abs]
    have hw := one_le_torusDecayFactor_of_nonneg L hδ (show 0 ≤ (bondSpan y d : ℝ) by positivity)
    exact (hdec _ l d Z (hfl u h0 h1) hl₁ hl₃ hZ).trans
      ((div_le_self (by split_ifs <;> linarith) hw).trans (by split_ifs <;> linarith))
  have h := hflow ℝ F F.depth T (f F y) W B (fun _ => E₃) hT (fun _ => hE.trans hEE)
    (fun u h0 h1 => hsm _ (hfl u h0 h1)) hbd k c X hk hX
  change |bondDeriv (fun U => f F y U - f F y (uniformField F F.depth)) (expFlow B W 1) c X -
    bondDeriv (fun U => f F y U - f F y (uniformField F F.depth)) W c X| ≤ _
  rw [bondDeriv_sub_const_sub]
  simpa only [Real.norm_eq_abs, show C * (E₃ + E₃ + E₃) = 3 * C * E₃ by ring] using h
end RegularFamilyDerivs

section
open scoped Quaternion
def FlatCoordinatesScalar : Prop := ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), Odd L → c.Admissible a L →
    ∀ (F : BlockFrame) (b : F.Site F.depth × Fin 4) (e : F.Site F.top × Fin 4) (X : imaginaryQuaternions),
      IsBlockTorus L F → ‖X‖ = 1 → torusCoordinate a c.ρA b (uniformField F F.top) = 0 ∧
      bondDeriv (torusCoordinate a c.ρA b) (uniformField F F.top) ![e] ![X] =
        (-(((bondDeriv (torusCoordinate a c.ρA b) (uniformField F F.top) ![e] ![X] : imaginaryQuaternions) : ℍ[ℝ]) *
          (X : ℍ[ℝ])).re) • X

def SmallMinimizersAt (F : BlockFrame) (a : ℝ) (k : ℕ) (P : F.GaugeField k → F.FieldChain → Prop) : Prop :=
  ∃ C m₀ : ℝ, 1 ≤ C ∧ 0 < m₀ ∧ ∀ m : ℝ, 0 < m → m ≤ m₀ → ∀ Y : F.GaugeField k, (∀ x i, ‖(Y x i : ℍ[ℝ]) - 1‖ ≤ m) →
    ∃ Z : F.FieldChain, Z k = Y ∧ P Y Z ∧ (∀ j, j ≤ k → ∀ x i, ‖(Z j x i : ℍ[ℝ]) - 1‖ ≤ C * m) ∧
    wilsonAction (finiteCells F) (Z 0) + a * ∑ j ∈ Finset.range k, ∑ b ∈ innerBonds (finiteCells F) (j + 1),
    blockFit (Z j) (Z (j + 1)) b = minimalAction a (finiteCells F) k Y
end

def ColdEstimatesAtEveryDepth : Prop :=
  ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a → Odd L → 2 ^ 40 ≤ L → c.Admissible a L →
    ∃ N : ℕ → ℝ, (∀ k, 0 < N k) ∧
      (∀ (F : BlockFrame) (s : ℝ) (W : F.GaugeField F.depth), IsBlockTorus L F → 0 < s → s ≤ c.σA →
        IsSmallCurvature s W → ColdEstimatesBelow a c.δ₁ N W) ∧
      ∀ (F F' : BlockFrame) (s : ℝ) (W : F.GaugeField F.depth) (W' : F'.GaugeField F'.depth)
        (y : F.Site F.depth) (y' : F'.Site F'.depth) (r : ℕ), IsBlockTorus L F → IsBlockTorus L F' →
        F'.depth = F.depth → 0 < s → s ≤ c.σA → IsSmallCurvature s W → IsSmallCurvature s W' → AgreeOnBox W W' y y' r →
        ColdComparisonBelow a c.δ₁ c.δ₂ s c.s₀ N W W' y y' r

open MeasureTheory
theorem IsDominatedSmoothFamily.mono {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {k ord : ℕ}
    {B B' : Set (Fin k → ℝ)} {K K' : ℝ} {G : (Fin k → ℝ) → Ω → ℝ} (hB : B' ⊆ B) (hK : K ≤ K')
    (h : IsDominatedSmoothFamily μ ord B K G) : IsDominatedSmoothFamily μ ord B' K' G := by
  refine ⟨fun τ hτ => h.aestronglyMeasurable τ (hB hτ), ?_, ?_⟩
  · filter_upwards [h.contDiffOn] with ω hω using hω.mono hB
  · filter_upwards [h.norm_iteratedFDeriv_le] with ω hω j hj τ hτ using le_trans (hω j hj τ (hB hτ)) hK
theorem dominatedFamilyOnClosedBalls {ord : ℕ} (ι : Type) [Fintype ι] (k : ℕ) (ρ : ℝ) (μ : Measure (BondField ι))
    (G : (Fin k → ℝ) × (ℝ × BondField ι) → ℝ) : (∀ᵐ η ∂μ, ∀ b, ‖η b‖ ≤ ρ) → (∀ (v : ℝ) (η : BondField ι),
    v ∈ Set.Icc (0 : ℝ) 1 → (∀ b, ‖η b‖ ≤ ρ) → ContDiffAt ℝ ord G (0, v, η)) → ∃ r M : ℝ, 0 <
    r ∧ ∀ v ∈ Set.Icc (0 : ℝ) 1, IsDominatedSmoothFamily μ ord (Metric.ball 0 r) M fun τ η => G (τ, v, η) := by
  intro hμ hG; set K : Set (BondField ι) := {η | ∀ b, ‖η b‖ ≤ ρ} with hK
  have hcomp : IsCompact K := isCompact_bondField_le ρ
  obtain ⟨r, M, hr, hcont, hsm⟩ := ScaleDerivatives.exists_uniform_jet_bound (n := ord) G 0
    (Set.Icc (0 : ℝ) 1 ×ˢ K) (isCompact_Icc.prod hcomp) (fun z hz => hG z.1 z.2 hz.1 hz.2)
  refine ⟨r, M, hr, fun v hv => ⟨fun τ hτ => ?_, ?_, ?_⟩⟩
  · have hm : MeasurableSet K := hcomp.isClosed.measurableSet
    have hc : ContinuousOn (fun η => G (τ, v, η)) K := by
      have h1 := hcont τ hτ
      exact h1.comp (show ContinuousOn (fun η : BondField ι => (v, η)) K by fun_prop) fun η hη => ⟨hv, hη⟩
    have h1 : AEStronglyMeasurable (fun η => G (τ, v, η)) (μ.restrict K) := hc.aestronglyMeasurable hm
    rwa [(Measure.restrict_eq_self_of_ae_mem hμ : μ.restrict K = μ)] at h1
  · exact Filter.Eventually.mono hμ fun η hη => (hsm (v, η) ⟨hv, hη⟩).1
  · exact Filter.Eventually.mono hμ fun η hη => (hsm (v, η) ⟨hv, hη⟩).2
theorem dominatedSmoothFamilyOnClosedBondBall {ord : ℕ} {ι : Type} [Fintype ι] {k : ℕ} {ρ : ℝ}
    {μ : Measure (BondField ι)} (G : (Fin k → ℝ) × BondField ι → ℝ) (hμ : ∀ᵐ η ∂μ, ∀ b, ‖η b‖ ≤ ρ)
    (hG : ∀ η : BondField ι, (∀ b, ‖η b‖ ≤ ρ) → ContDiffAt ℝ ord G (0, η)) :
    ∃ r M : ℝ, 0 < r ∧ IsDominatedSmoothFamily μ ord (Metric.ball 0 r) M (fun τ η => G (τ, η)) := by
  let π : (Fin k → ℝ) × (ℝ × BondField ι) → (Fin k → ℝ) × BondField ι := fun z => (z.1, z.2.2)
  have hπ : ContDiff ℝ ord π := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  obtain ⟨r, M, hr, hD⟩ := dominatedFamilyOnClosedBalls (ord := ord) ι k ρ μ (G ∘ π) hμ
    (fun v η _ hη => (hG η hη).comp (f := π) (0, v, η) hπ.contDiffAt)
  exact ⟨r, M, hr, hD 0 (Set.left_mem_Icc.mpr zero_le_one)⟩
end

namespace ChainRuleSteps
variable {V W F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem iteratedFDeriv_one_vecCons (f : V → F) (x a : V) :
    iteratedFDeriv ℝ 1 f x ![a] = fderiv ℝ f x a := by simp [iteratedFDeriv_one_apply]
theorem iteratedFDeriv_two_vecCons (f : V → F) (x a b : V) :
    iteratedFDeriv ℝ 2 f x ![a, b] = fderiv ℝ (fderiv ℝ f) x a b := by simp [iteratedFDeriv_two_apply]
theorem iteratedFDeriv_comp12 (f : W → F) (γ : V → W) (x : V) (hf : ContDiffAt ℝ 3 f (γ x)) (hγ : ContDiffAt ℝ 3 γ x) :
    (∀ a : V, iteratedFDeriv ℝ 1 (f ∘ γ) x ![a] = iteratedFDeriv ℝ 1 f (γ x) ![iteratedFDeriv ℝ 1 γ x ![a]]) ∧
    (∀ a b : V, iteratedFDeriv ℝ 2 (f ∘ γ) x ![a, b] =
      iteratedFDeriv ℝ 2 f (γ x) ![iteratedFDeriv ℝ 1 γ x ![a], iteratedFDeriv ℝ 1 γ x ![b]] +
      iteratedFDeriv ℝ 1 f (γ x) ![iteratedFDeriv ℝ 2 γ x ![a, b]]) := by
  refine ⟨fun a => ?_, @fun a b => ?_⟩
  · simp only [iteratedFDeriv_one_vecCons]
    rw [fderiv_comp x (hf.differentiableAt (by norm_num)) (hγ.differentiableAt (by norm_num))]; rfl
  · simp only [iteratedFDeriv_one_vecCons, iteratedFDeriv_two_vecCons]
    exact LineCalculus.second_fderiv_of_eventuallyEq_comp Filter.EventuallyEq.rfl
      (hf.of_le (by norm_num)) (hγ.of_le (by norm_num)) a b
end ChainRuleSteps

noncomputable section
variable {F : BlockFrame}
abbrev LevelForm (F : BlockFrame) (j : ℕ) : Type := F.Site j → Fin 4 → ℝ
abbrev FormChain (F : BlockFrame) : Type := (j : ℕ) → LevelForm F j
def plaquetteCurl {j : ℕ} (B : LevelForm F j) (x : F.Site j) (μ ν : Fin 4) : ℝ :=
  B x μ + B (x + unitStep j μ) ν - B (x + unitStep j ν) μ - B x ν
def lineAverage {j : ℕ} (B : LevelForm F j) : LevelForm F (j + 1) := fun y i =>
  (1 / (F.blockSide : ℝ) ^ 4) * ∑ h ∈ centredCube F.blockSide, ∑ l ∈ Finset.range F.blockSide,
    B (refineSite y + siteOfCoords j h + siteOfCoords j (Pi.single i (l : ℤ))) i
def blockAverage {j : ℕ} (φ : F.Site j → ℝ) : F.Site (j + 1) → ℝ := fun y =>
  (1 / (F.blockSide : ℝ) ^ 4) * ∑ h ∈ centredCube F.blockSide, φ (refineSite y + siteOfCoords j h)
def chainMisfit (B : FormChain F) (j : ℕ) : LevelForm F (j + 1) := fun y i => lineAverage (B j) y i - B (j + 1) y i
def orientedPlanes : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun e => e.1 < e.2
def chainEnergyPolar (a : ℝ) (B D : FormChain F) : ℝ := (∑ x ∈ sitesOfCells (finiteCells F) 0, ∑ e ∈ orientedPlanes,
    plaquetteCurl (B 0) x e.1 e.2 * plaquetteCurl (D 0) x e.1 e.2) + a * ∑ j ∈ Finset.range F.top, ∑ y ∈
    sitesOfCells (finiteCells F) (j + 1), ∑ i : Fin 4, chainMisfit B j y i * chainMisfit D j y i
def topBondIndicator (c : F.Site F.top × Fin 4) : LevelForm F F.top := fun y i =>
  if (y, i) = c then 1 else 0
structure IsFlatChain (a : ℝ) (c : F.Site F.top × Fin 4) (B : FormChain F) : Prop where
  top_eq : B F.top = topBondIndicator c
  stationary : ∀ D : FormChain F, D F.top = 0 → chainEnergyPolar a B D = 0
open Classical in
def rawChainEnergyOnCells (a : ℝ) (B : FormChain F) (X : Set F.Cell) : ℝ :=
  (∑ x ∈ (sitesOfCells (finiteCells F) 0).filter (fun x => enclosingCell x ∈ X), ∑ e ∈ orientedPlanes,
    plaquetteCurl (B 0) x e.1 e.2 ^ 2) + a * ∑ j ∈ Finset.range F.top, ∑ y ∈
    (sitesOfCells (finiteCells F) (j + 1)).filter (fun y => enclosingCell y ∈ X), ∑ i : Fin 4, chainMisfit B j y i ^ 2
def chainEnergyOnCells (a : ℝ) (B : FormChain F) (X : Set F.Cell) : ℝ :=
  rawChainEnergyOnCells a B X + Real.sqrt (rawChainEnergyOnCells a B X)
theorem rawChainEnergy_le (a : ℝ) (B : FormChain F) (X : Set F.Cell) :
    rawChainEnergyOnCells a B X ≤ chainEnergyOnCells a B X := le_add_of_nonneg_right (Real.sqrt_nonneg _)
theorem rawChainEnergy_nonneg {a : ℝ} (ha : 0 ≤ a) (B : FormChain F) (X : Set F.Cell) :
    0 ≤ rawChainEnergyOnCells a B X := by
  exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg ha
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
def cellBall (z : F.Cell) (r : ℕ) : Set F.Cell := {y | cellSupDist y z ≤ r}
def pathSum {j : ℕ} (B : LevelForm F j) : F.Site j → List PathStep → ℝ
  | _, [] => 0
  | x, st :: r => (if st.2 then B x st.1 else - B (x - unitStep j st.1) st.1) +
      pathSum B (x + stepDisplacement j st) r
def addGradient {j : ℕ} (B : LevelForm F j) (φ : F.Site j → ℝ) : LevelForm F j :=
  fun x i => B x i + (φ (x + unitStep j i) - φ x)
def cellAverage (φ : F.Site 0 → ℝ) (z : F.Cell) : ℝ :=
  (1 / ((F.blockSide : ℝ) ^ F.top) ^ 4) * ∑ h ∈ centredCube (F.blockSide ^ F.top), φ (cellCentre 0 z + siteOfCoords 0 h)
def iteratedLineAverage (B : LevelForm F 0) : (j : ℕ) → LevelForm F j
  | 0 => B
  | j + 1 => lineAverage (iteratedLineAverage B j)
end

def flatChainEnergyNearCell : Prop := ∀ a : ℝ, 1 ≤ a → ∃ del C : ℝ, 0 < del ∧ del ≤ 1 ∧ 0 < C ∧ ∃ L₀ : ℕ,
    ∀ (F : BlockFrame) (c : F.Site F.top × Fin 4) (B : FormChain F),
    Odd F.blockSide → L₀ ≤ F.blockSide → IsLargeCubicTorus F → IsFlatChain a c B → ∀ (z : F.Cell) (r : ℕ), r ≤ 24 →
      chainEnergyOnCells a B (cellBall z r) ≤ C * Real.exp (-(2 * del * cellSupDist z c.1))

def CurlSizeBound : Prop := ∀ a : ℝ, 1 ≤ a → ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ,
    ∀ (F : BlockFrame) (c : F.Site F.top × Fin 4) (B : FormChain F),
    Odd F.blockSide → L₀ ≤ F.blockSide → IsLargeCubicTorus F → IsFlatChain a c B →
    ∀ (Y : F.Cell) (p : F.Site F.depth) (e : Fin 4 × Fin 4), e ∈ orientedPlanes → cellSupDist (enclosingCell p) Y ≤ 2 →
      |plaquetteCurl (B F.depth) p e.1 e.2| ≤
        C * (F.blockSide : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (chainEnergyOnCells a B (cellBall Y 24))

end YangMills.Construction.ColdStepAtMirrorFrames
namespace YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields MeasureTheory
def ExpansionAtMinimizingChainField : Prop :=
  ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters) (σ δ E E₃ : ℝ) (t n₀ m : ℕ) (f : LocalFamily), 1 ≤ a → Odd L →
    c.Admissible a L → 0 < σ → IsRegularFamily L t n₀ σ δ E E₃ f → ∃ γ₁ : ℝ, 0 < γ₁ ∧
      ∀ (X : imaginaryQuaternions) (μ ν : Fin 4) (n l : ℕ), 64 ≤ n → n₀ ≤ n * L → ‖X‖ = 1 →
      μ < ν → 2 * Real.pi * l / (n : ℝ) ^ 2 ≤ γ₁ → ∀ y : (torusFrame L t n).Site (torusFrame L t n).depth,
        centredExpansion true a c.ρA m f y 0 (constantCurvatureChain (torusFrame L t n) X μ ν l (torusFrame L t n).top) =
          subtractTrivial f (torusFrame L t n) y
            (constantCurvatureChain (torusFrame L t n) X μ ν l (torusFrame L t n).depth)
end YangMills.Construction.ColdStepAtMirrorFrames
