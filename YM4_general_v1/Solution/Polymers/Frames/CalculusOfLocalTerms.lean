import Solution.Polymers.Contours.CutOnTheQuaternionsProof  import Solution.Polymers.Bounds.ExpansionOfAMeanInTheTop  import Solution.Polymers.Contours.LabelDataOfAStep  set_option autoImplicit false
namespace YangMills.Construction.ColdStepAtMirrorFrames  open Classical BlockAverages  noncomputable section
theorem _root_.YangMills.Construction.BlockAverages.IsLargeCubicTorus.extent_ge {F : BlockFrame} (h : IsLargeCubicTorus F) {m : ℕ} (hm : m ≤ 64) (i : Fin 4) : m ≤ F.extent i := by obtain ⟨n, hn, hs⟩ := h; exact (hs i).symm ▸ hm.trans hn
variable {F : BlockFrame}
def AdmissibleParametersExist : Prop := ∀ (a δ₁ : ℝ) (L : ℕ) (lam ρA σA cg : ℝ) (N : ℕ → ℝ), 1 ≤ a → Odd L → ColdChain.ColdChainConstants a δ₁ L lam ρA σA cg N → ∃ c : ColdChainParameters, c.δ₁ = δ₁ ∧ c.δ' = δ₁ / 4 ∧ c.lam = lam ∧ c.ρA = ρA ∧ c.σA = σA ∧ c.cg = cg ∧ c.N = N ∧ c.Admissible a L
section
def BlocksCoverLowerLevel : Prop := ∀ F : BlockFrame, Odd F.blockSide → (∀ i, 0 < F.extent i) → ∀ x : F.Site F.depth, x ∈ sitesOfCells (finiteCells F) F.depth
theorem BlocksCoverLowerLevel.mem_chordBonds_iff {F : BlockFrame} (hcover : BlocksCoverLowerLevel) (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) (b : F.Site F.depth × Fin 4) : b ∈ chordBonds (finiteCells F) ↔ ¬ IsAxialTreeBond b := by simp only [chordBonds, innerBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]; have h := hcover F hL hs; exact ⟨fun hb => hb.2, fun hb => ⟨⟨h _, h _⟩, hb⟩⟩
open scoped Quaternion
def ChartedFieldContourBound : Prop := ∀ (F : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) (ε : ℝ), Odd F.blockSide → (∀ i, 2 ≤ F.extent i) → 0 ≤ ε → (∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2‖ ≤ ε) → ∀ (c : F.Site F.top × Fin 4) (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)), h ∈ centredCube F.blockSide → ‖((pathHolonomy (chartedField w V) (refineSite c.1) (bondContour F.blockSide h π c.2) * (V c.1 c.2)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ 5 * (F.blockSide : ℝ) * ε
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
def sumCellSharesEqAction : Prop := ∀ (F : BlockFrame) (a : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top), 0 ≤ a → Odd F.blockSide → (∀ i, 2 ≤ F.extent i) → ∑ Y ∈ finiteCells F, minimalCellShare a (finiteCells F) Y V = minimalAction a (finiteCells F) F.top V ∧ ∑ Y ∈ finiteCells F, cellEnergyShare a Y w V = chartedEnergy a w V
section  open Set
theorem cutoffFactor_antitone {ρ : ℝ} {p : ℝ → ℝ} (hρ : 0 < ρ) (hp : IsCutoff ρ p) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : cutoffFactor ρ p v ≤ cutoffFactor ρ p u := by open Classical in exact if hv : v < ρ then (by simp only [cutoffFactor, if_pos hv, if_pos (huv.trans_lt hv)]; exact Real.exp_le_exp.mpr (neg_le_neg (cutoff_mono hρ hp hu huv hv))) else (by rw [cutoffFactor, if_neg hv]; exact (hp.cutoffFactor_nonneg_le_one hu).1)
theorem cutoffFactor_isRadialCutoff : CutoffFactorIsRadialCutoff := fun ρ p hρ hp => by let r : ℝ → ℝ := fun u => cutoffFactor ρ p (max u 0); have hone (u : ℝ) (hu : u ≤ 5 * ρ / 8) : r u = 1 := (by have h : max u 0 ≤ 5 * ρ / 8 := max_le hu (by positivity); rw [show r u = cutoffFactor ρ p (max u 0) by rfl, cutoffFactor, if_pos (by linarith), hp.vanish_small _ (le_max_right _ _) h, neg_zero, Real.exp_zero]); have hzero (u : ℝ) (hu : ρ ≤ u) : r u = 0 := (by simp only [r, cutoffFactor, if_neg (not_lt.mpr (hu.trans (le_max_left _ _)))]); exact ⟨fun u hu h => (by simpa [r, cutoffFactor, max_eq_left hu, h] using Real.exp_pos (-p u)), hzero, fun u _ => hone u, (QuaternionCutoff.cutoffFactor_clamped_contDiff ρ p hρ hp).of_le (by simp), (by have ha : Antitone r := fun _ _ huv => cutoffFactor_antitone hρ hp (le_max_right _ _) (max_le_max huv le_rfl); exact fun _ _ => ha.deriv_nonpos)⟩
end
-- Bounded Continuous
def bondListDist {j k : ℕ} (y : F.Site j) (c : Fin k → F.Site j × Fin 4) : ℕ := Finset.univ.sup fun l : Fin k => siteSupDist y (c l).1
structure ColdEstimatesBelow (a δ : ℝ) (N : ℕ → ℝ) (W : F.GaugeField F.depth) : Prop where
  minimalAction_analytic : ∀ (k : ℕ) (c : Fin k → F.Site F.depth × Fin 4) (X : Fin k → imaginaryQuaternions), AnalyticAt ℝ (fun τ : Fin k → ℝ => minimalAction a (finiteCells F) F.depth (leftTranslate (bondSpread c X τ) W)) 0
  siteShare_analytic : ∀ (y : F.Site F.depth) (k : ℕ) (c : Fin k → F.Site F.depth × Fin 4) (X : Fin k → imaginaryQuaternions), AnalyticAt ℝ (fun τ : Fin k → ℝ => minimalSiteShare a y (leftTranslate (bondSpread c X τ) W)) 0
  siteShare_deriv_decay : ∀ (y : F.Site F.depth) (k : ℕ) (c : Fin k → F.Site F.depth × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k → AreUnitVectors X → |bondDeriv (minimalSiteShare a y) W c X| ≤ N k * Real.exp (-δ * bondListDist y c)
  siteShare_gauge_invariant : ∀ (y : F.Site F.depth) (γ : F.Site F.depth → UnitQuaternion), minimalSiteShare a y (gaugeTransform γ W) = minimalSiteShare a y W
  siteShare_translate : ∀ y h : F.Site F.depth, minimalSiteShare a (y + h) (translateField h W) = minimalSiteShare a y W
structure ColdComparisonBelow (a δ δ₂ s s₀ : ℝ) (N : ℕ → ℝ) {F' : BlockFrame} (W : F.GaugeField F.depth)
    (W' : F'.GaugeField F'.depth) (y : F.Site F.depth) (y' : F'.Site F'.depth) (r : ℕ) : Prop where
  siteShare_deriv_close : ∀ (k : ℕ) (h : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions), (∀ l, BondWithinRadius r (h l)) → AreUnitVectors X → |bondDeriv (minimalSiteShare a y) W (bondsAt y h) X - bondDeriv (minimalSiteShare a y') W' (bondsAt y' h) X| ≤ derivativeScale s k * N k * Real.exp (-δ * r)
  minimalAction_firstDeriv_close : s ≤ s₀ → 2 ≤ r → ∀ (i : Fin 4) (X : Fin 1 → imaginaryQuaternions), AreUnitVectors X → |bondDeriv (minimalAction a (finiteCells F) F.depth) W (bondsAt y fun _ => (0, i)) X - bondDeriv (minimalAction a (finiteCells F') F'.depth) W' (bondsAt y' fun _ => (0, i)) X| ≤ N 0 * s * Real.exp (-(δ₂ * r))
section  open scoped Quaternion
def SmallMinimizersAt (F : BlockFrame) (a : ℝ) (k : ℕ) (P : F.GaugeField k → F.FieldChain → Prop) : Prop := ∃ C m₀ : ℝ, 1 ≤ C ∧ 0 < m₀ ∧ ∀ m : ℝ, 0 < m → m ≤ m₀ → ∀ Y : F.GaugeField k, (∀ x i, ‖(Y x i : ℍ[ℝ]) - 1‖ ≤ m) → ∃ Z : F.FieldChain, Z k = Y ∧ P Y Z ∧ (∀ j, j ≤ k → ∀ x i, ‖(Z j x i : ℍ[ℝ]) - 1‖ ≤ C * m) ∧ wilsonAction (finiteCells F) (Z 0) + a * ∑ j ∈ Finset.range k, ∑ b ∈ innerBonds (finiteCells F) (j + 1), blockFit (Z j) (Z (j + 1)) b = minimalAction a (finiteCells F) k Y
end
def ColdEstimatesAtEveryDepth : Prop := ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a → Odd L → 2 ^ 40 ≤ L → c.Admissible a L → ∃ N : ℕ → ℝ, (∀ k, 0 < N k) ∧ (∀ (F : BlockFrame) (s : ℝ) (W : F.GaugeField F.depth), IsBlockTorus L F → 0 < s → s ≤ c.σA → IsSmallCurvature s W → ColdEstimatesBelow a c.δ₁ N W) ∧ ∀ (F F' : BlockFrame) (s : ℝ) (W : F.GaugeField F.depth) (W' : F'.GaugeField F'.depth) (y : F.Site F.depth) (y' : F'.Site F'.depth) (r : ℕ), IsBlockTorus L F → IsBlockTorus L F' → F'.depth = F.depth → 0 < s → s ≤ c.σA → IsSmallCurvature s W → IsSmallCurvature s W' → AgreeOnBox W W' y y' r → ColdComparisonBelow a c.δ₁ c.δ₂ s c.s₀ N W W' y y' r
open MeasureTheory
theorem IsDominatedSmoothFamily.mono {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {k ord : ℕ} {B B' : Set (Fin k → ℝ)} {K K' : ℝ} {G : (Fin k → ℝ) → Ω → ℝ} (hB : B' ⊆ B) (hK : K ≤ K') (h : IsDominatedSmoothFamily μ ord B K G) : IsDominatedSmoothFamily μ ord B' K' G := ⟨fun τ hτ => h.aestronglyMeasurable τ (hB hτ), (by filter_upwards [h.contDiffOn] with ω hω using hω.mono hB), (by filter_upwards [h.norm_iteratedFDeriv_le] with ω hω j hj τ hτ using le_trans (hω j hj τ (hB hτ)) hK)⟩
end  noncomputable section  variable {F : BlockFrame}
abbrev LevelForm (F : BlockFrame) (j : ℕ) : Type := F.Site j → Fin 4 → ℝ
abbrev FormChain (F : BlockFrame) : Type := (j : ℕ) → LevelForm F j
def plaquetteCurl {j : ℕ} (B : LevelForm F j) (x : F.Site j) (μ ν : Fin 4) : ℝ := B x μ + B (x + unitStep j μ) ν - B (x + unitStep j ν) μ - B x ν
def lineAverage {j : ℕ} (B : LevelForm F j) : LevelForm F (j + 1) := fun y i => (1 / (F.blockSide : ℝ) ^ 4) * ∑ h ∈ centredCube F.blockSide, ∑ l ∈ Finset.range F.blockSide, B (refineSite y + siteOfCoords j h + siteOfCoords j (Pi.single i (l : ℤ))) i
def blockAverage {j : ℕ} (φ : F.Site j → ℝ) : F.Site (j + 1) → ℝ := fun y => (1 / (F.blockSide : ℝ) ^ 4) * ∑ h ∈ centredCube F.blockSide, φ (refineSite y + siteOfCoords j h)
def chainMisfit (B : FormChain F) (j : ℕ) : LevelForm F (j + 1) := fun y i => lineAverage (B j) y i - B (j + 1) y i
def orientedPlanes : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun e => e.1 < e.2
def chainEnergyPolar (a : ℝ) (B D : FormChain F) : ℝ := (∑ x ∈ sitesOfCells (finiteCells F) 0, ∑ e ∈ orientedPlanes, plaquetteCurl (B 0) x e.1 e.2 * plaquetteCurl (D 0) x e.1 e.2) + a * ∑ j ∈ Finset.range F.top, ∑ y ∈ sitesOfCells (finiteCells F) (j + 1), ∑ i : Fin 4, chainMisfit B j y i * chainMisfit D j y i
def topBondIndicator (c : F.Site F.top × Fin 4) : LevelForm F F.top := fun y i => if (y, i) = c then 1 else 0
structure IsFlatChain (a : ℝ) (c : F.Site F.top × Fin 4) (B : FormChain F) : Prop where
  top_eq : B F.top = topBondIndicator c
  stationary : ∀ D : FormChain F, D F.top = 0 → chainEnergyPolar a B D = 0
open Classical in
def rawChainEnergyOnCells (a : ℝ) (B : FormChain F) (X : Set F.Cell) : ℝ := (∑ x ∈ (sitesOfCells (finiteCells F) 0).filter (fun x => enclosingCell x ∈ X), ∑ e ∈ orientedPlanes, plaquetteCurl (B 0) x e.1 e.2 ^ 2) + a * ∑ j ∈ Finset.range F.top, ∑ y ∈ (sitesOfCells (finiteCells F) (j + 1)).filter (fun y => enclosingCell y ∈ X), ∑ i : Fin 4, chainMisfit B j y i ^ 2
def chainEnergyOnCells (a : ℝ) (B : FormChain F) (X : Set F.Cell) : ℝ := rawChainEnergyOnCells a B X + Real.sqrt (rawChainEnergyOnCells a B X)
theorem rawChainEnergy_le (a : ℝ) (B : FormChain F) (X : Set F.Cell) : rawChainEnergyOnCells a B X ≤ chainEnergyOnCells a B X := le_add_of_nonneg_right (Real.sqrt_nonneg _)
theorem rawChainEnergy_nonneg {a : ℝ} (ha : 0 ≤ a) (B : FormChain F) (X : Set F.Cell) : 0 ≤ rawChainEnergyOnCells a B X := by exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg ha (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
def cellBall (z : F.Cell) (r : ℕ) : Set F.Cell := {y | cellSupDist y z ≤ r}
def pathSum {j : ℕ} (B : LevelForm F j) : F.Site j → List PathStep → ℝ
  | _, [] => 0
  | x, st :: r => (if st.2 then B x st.1 else - B (x - unitStep j st.1) st.1) +
      pathSum B (x + stepDisplacement j st) r
def addGradient {j : ℕ} (B : LevelForm F j) (φ : F.Site j → ℝ) : LevelForm F j := fun x i => B x i + (φ (x + unitStep j i) - φ x)
def cellAverage (φ : F.Site 0 → ℝ) (z : F.Cell) : ℝ := (1 / ((F.blockSide : ℝ) ^ F.top) ^ 4) * ∑ h ∈ centredCube (F.blockSide ^ F.top), φ (cellCentre 0 z + siteOfCoords 0 h)
def iteratedLineAverage (B : LevelForm F 0) : (j : ℕ) → LevelForm F j
  | 0 => B
  | j + 1 => lineAverage (iteratedLineAverage B j)
end
def flatChainEnergyNearCell : Prop := ∀ a : ℝ, 1 ≤ a → ∃ del C : ℝ, 0 < del ∧ del ≤ 1 ∧ 0 < C ∧ ∃ L₀ : ℕ, ∀ (F : BlockFrame) (c : F.Site F.top × Fin 4) (B : FormChain F), Odd F.blockSide → L₀ ≤ F.blockSide → IsLargeCubicTorus F → IsFlatChain a c B → ∀ (z : F.Cell) (r : ℕ), r ≤ 24 → chainEnergyOnCells a B (cellBall z r) ≤ C * Real.exp (-(2 * del * cellSupDist z c.1))
def CurlSizeBound : Prop := ∀ a : ℝ, 1 ≤ a → ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ (F : BlockFrame) (c : F.Site F.top × Fin 4) (B : FormChain F), Odd F.blockSide → L₀ ≤ F.blockSide → IsLargeCubicTorus F → IsFlatChain a c B → ∀ (Y : F.Cell) (p : F.Site F.depth) (e : Fin 4 × Fin 4), e ∈ orientedPlanes → cellSupDist (enclosingCell p) Y ≤ 2 → |plaquetteCurl (B F.depth) p e.1 e.2| ≤ C * (F.blockSide : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (chainEnergyOnCells a B (cellBall Y 24))
end YangMills.Construction.ColdStepAtMirrorFrames  noncomputable section  open scoped Quaternion ContDiff  open NormedSpace  open YangMills.Construction.QuaternionLog (qlog)  namespace YangMills.Construction.ColdStepAtMirrorFrames
local instance normedAlgebraRatQuaternion : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
open YangMills.Construction.QuaternionLog (hasFDerivAt_exp_zero_refl exp_zero_eq_one) in
theorem analyticAt_qlog_one : AnalyticAt ℝ qlog 1 := by have := (show ContDiffAt ℝ ω (exp : ℍ[ℝ] → ℍ[ℝ]) 0 from (exp_analytic (𝕂 := ℝ) (0 : ℍ[ℝ])).contDiffAt).to_localInverse hasFDerivAt_exp_zero_refl (by simp); rw [exp_zero_eq_one] at this; exact this.analyticAt
end YangMills.Construction.ColdStepAtMirrorFrames  end  section  open scoped Classical  set_option linter.unusedSectionVars false  namespace YangMills.Construction.ColdStepAtMirrorFrames.BlockComparison  open MeasureTheory  variable {ι κ P : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype P]
theorem sum_comp_le_sum_of_injective (j : κ → ι) (hj : Function.Injective j) (w : ι → ℝ) (hw : ∀ b, 0 ≤ w b) : ∑ k, w (j k) ≤ ∑ b, w b := by rw [← Finset.sum_image (s := Finset.univ) (g := j) (f := w) (fun a _ b _ h => hj h)]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hw b
