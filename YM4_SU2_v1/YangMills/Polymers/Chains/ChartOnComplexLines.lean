import YangMills.Polymers.Chains.LocalFirstVariationProof
open scoped Quaternion Classical
noncomputable section
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.ComplexChart
open scoped Matrix.Norms.L2Operator
open Metric
open BlockAverages ComplexifiedQuaternions ComplexContours ComplexChainStep ComplexRemainders
  LatticeFractionalIntegration LatticePaths
def complexTreeHolonomy (X : F.ComplexField F.depth) (x : F.Site F.depth) : ComplexQuat :=
  complexPathHolonomy X (cellCentre F.depth (enclosingCell x)) (axisPath (cellOffset x) 1)
def complexGaugedBondElement (X : F.ComplexField F.depth) (k : F.Cell → ComplexQuat) (T : ComplexQuat)
    (b : F.Site F.depth × Fin 4) : ComplexQuat :=
  k (enclosingCell b.1) * complexTreeHolonomy X b.1 * X b.1 b.2 *
    Matrix.adjugate (complexTreeHolonomy X (b.1 + unitStep F.depth b.2)) *
    Matrix.adjugate (k (enclosingCell (b.1 + unitStep F.depth b.2))) *
      if IsCrossingBond b then Matrix.adjugate T else 1
theorem complexGaugedBondElement_complexify (X : F.GaugeField F.depth) (k : F.Cell → UnitQuaternion)
    (V : F.GaugeField F.top) (b : F.Site F.depth × Fin 4) {T : ComplexQuat}
    (ht : IsCrossingBond b → T = ofUnit (V (enclosingCell b.1) b.2)) :
    complexGaugedBondElement (complexifyField X) (fun y => ofUnit (k y)) T b = ofUnit (gaugedBondElement X k V b) := by
  by_cases h : IsCrossingBond b
  case' pos => rw [ht h]
  all_goals
    simp only [complexGaugedBondElement, gaugedBondElement, complexTreeHolonomy, treeHolonomy,
      complexPathHolonomy_complexify, ofUnit_mul,
      ← ofUnit_inv, ofUnit_one, h, if_true, if_false] <;> rfl
theorem exists_analytic_log_near_one : ∃ (Lg : ComplexQuat → ComplexQuat) (r : ℝ), 0 < r ∧
    AnalyticOnNhd ℂ Lg (ball 1 r) ∧
    (∀ E ∈ ball (1 : ComplexQuat) r, ‖Lg E‖ ≤ 1) ∧ ∀ A : ComplexQuat, ‖A‖ < r → Lg (NormedSpace.exp A) = A := by
  let e : ComplexQuat ≃L[ℂ] ComplexQuat := ContinuousLinearEquiv.refl ℂ ComplexQuat
  have hs : HasStrictFDerivAt (NormedSpace.exp : ComplexQuat → ComplexQuat) (e : ComplexQuat →L[ℂ] ComplexQuat) 0 :=
    hasStrictFDerivAt_exp_zero (𝕂 := ℂ)
  let P := hs.toOpenPartialHomeomorph NormedSpace.exp
  have h0 : (0 : ComplexQuat) ∈ P.source := hs.mem_toOpenPartialHomeomorph_source
  have hP0 : P 0 = 1 := NormedSpace.exp_zero
  have han := hP0 ▸ P.analyticAt_symm' (i := e) h0 (NormedSpace.exp_analytic (𝕂 := ℂ) 0) hs.hasFDerivAt.fderiv
  have hsym : P.symm 1 = 0 := hP0 ▸ P.left_inv h0
  have h2 : ∀ᶠ E in nhds (1 : ComplexQuat), ‖P.symm E‖ < 1 := by
    have hc : ContinuousAt (fun E => ‖P.symm E‖) 1 := han.continuousAt.norm
    exact hc.eventually_lt_const (show (fun E => ‖P.symm E‖) 1 < 1 by simp [hsym])
  obtain ⟨r1, hr1, h12⟩ := Metric.eventually_nhds_iff_ball.1 (han.eventually_analyticAt.and h2)
  obtain ⟨r3, hr3, h33⟩ := Metric.eventually_nhds_iff_ball.1 (P.eventually_left_inverse h0)
  refine ⟨P.symm, min r1 r3, lt_min hr1 hr3, fun E hE => (h12 E (ball_subset_ball (min_le_left _ _) hE)).1,
    fun E hE => (h12 E (ball_subset_ball (min_le_left _ _) hE)).2.le, fun A hA => h33 A ?_⟩
  rw [mem_ball_zero_iff]; exact hA.trans_le (min_le_right _ _)
namespace BlockGeometry
open BlockAverages.ChartOverTop (enclosingCell_blockPoint cellOffset_blockPoint exists_blockPoint)
-- Near
variable {D : Finset F.Cell} {X : F.ComplexField F.depth} {R : F.GaugeField F.depth} {tt : ℝ}
theorem norm_relativeHolonomy_axisPath_sub_one_le (hodd : Odd F.blockSide) (hg : ∀ b ∈ innerBonds D F.depth,
    BondNearReal X R tt b.1 b.2) (ht : 0 ≤ tt) (hsm : 4 * (F.blockSide : ℝ) * tt ≤ 1)
    {x : F.Site F.depth} (hx : x ∈ sitesOfCells D F.depth) : ‖relativeHolonomy X R
    (cellCentre F.depth (enclosingCell x)) (axisPath (cellOffset x) 1) - 1‖ ≤ 4 * (F.blockSide : ℝ) * tt := by
  obtain ⟨y, hy, h, hh, rfl⟩ := exists_blockPoint hx
  rw [enclosingCell_blockPoint hodd y hh, cellOffset_blockPoint hodd y hh]
  have hp : PathNearReal X R tt (cellCentre F.depth y) (axisPath h 1) :=
    pathBondsSatisfy_axisPath (Q := BondNearReal X R tt) _ (fun v hv k hk =>
      hg (cellCentre F.depth y + siteOfCoords F.depth v, k) (ChartOverTop.cellCentre_add_mem_innerBonds hy hv hk)) hh 1
  have := norm_relativeHolonomy_sub_one_le_of_length_le ht hp (length_axisPath_le F.blockSide h hh 1)
    (by push_cast; linarith)
  refine this.trans (le_of_eq ?_); push_cast; ring
theorem norm_complexBalancingGauge_sub_one_le (hodd : Odd F.blockSide) (hg : ∀ b ∈ innerBonds D F.depth,
    BondNearReal X R tt b.1 b.2) (ht : 0 ≤ tt) (hsm : 4 * (F.blockSide : ℝ) * tt ≤ 1 / 8)
    {y : F.Cell} (hy : y ∈ D) : ‖complexBalancingGauge X R y - 1‖ ≤ 20 * (F.blockSide : ℝ) * tt := by
  have hp : ∀ h ∈ centredCube F.blockSide, ∀ π, PathNearReal X R tt (refineSite y) (axisPath h π) := fun h hh π => by
    rw [ChartOverTop.refineSite_eq_cellCentre]
    exact pathBondsSatisfy_axisPath (Q := BondNearReal X R tt) _ (fun v hv k hk =>
      hg (cellCentre F.depth y + siteOfCoords F.depth v, k) (ChartOverTop.cellCentre_add_mem_innerBonds hy hv hk)) hh π
  have h1 := (legBounds hodd ht (by linarith) hp).1
  set e := complexRelativePathAverage X R y - 1 with he
  have h2 : complexRelativePathAverage X R y = 1 + e := by rw [he, add_sub_cancel]
  have h3 := norm_unitPart_one_add_sub_le (e := e) (h1.trans hsm)
  have h4 : ‖unitPart (1 + e) - 1‖ ≤ 5 * ‖e‖ := by
    refine (norm_le_norm_sub_add _ (purePart e)).trans ?_; nlinarith [norm_purePart_le e, norm_nonneg e]
  have h7 : complexBalancingGauge X R y - 1 = Matrix.adjugate (unitPart (1 + e) - 1) := by
    rw [adjugate_map_sub, adjugate_one_complexQuat, complexBalancingGauge, h2]
  rw [h7, norm_adjugate]; exact h4.trans (by nlinarith [norm_nonneg e])
private theorem norm_adj_sub {A : ComplexQuat} {g : UnitQuaternion} {δ : ℝ} (h : ‖A - ofUnit g‖ ≤ δ) :
    ‖Matrix.adjugate A - ofUnit g⁻¹‖ ≤ δ := by rwa [ofUnit_inv, ← adjugate_map_sub, norm_adjugate]
-- Estimate each successive partial product against its unitary reference.
private theorem norm_product_sub {A B : ComplexQuat} {g k : UnitQuaternion} {d δ : ℝ}
    (hA : ‖A - ofUnit g‖ ≤ d) (hB : ‖B - ofUnit k‖ ≤ δ) (hd : d ≤ 1) : ‖A * B - ofUnit (g * k)‖ ≤ d + 2 * δ := by
  have ha : ‖A‖ ≤ 2 := by
    refine (norm_le_norm_sub_add A (ofUnit g)).trans ?_
    rw [ComplexCells.norm_ofUnit]; linarith only [hA, hd]
  rw [ofUnit_mul, add_comm]; refine (norm_sub_le_norm_sub_add_norm_sub _ (A * ofUnit k) _).trans ?_
  rw [← mul_sub, ← sub_mul, norm_mul_ofUnit]; exact add_le_add (norm_mul_le_of_le ha hB) hA
theorem norm_complexGaugedBondElement_sub_one_le (hodd : Odd F.blockSide)
    (hg : ∀ b ∈ innerBonds D F.depth, BondNearReal X R tt b.1 b.2)
    (ht : 0 ≤ tt) (hsm : 4 * (F.blockSide : ℝ) * tt ≤ 1 / 8) {V : F.GaugeField F.top} {τ : ComplexQuat} {δ : ℝ}
    {b : F.Site F.depth × Fin 4} (hb : b ∈ innerBonds D F.depth) (hδ : 20 * (F.blockSide : ℝ) * tt + ‖τ‖ +
      ‖((gaugedBondElement R (fun _ => 1) V b : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ δ)
    (hδ1 : 14 * δ ≤ 1) :
    ‖complexGaugedBondElement X (complexBalancingGauge X R) ((1 + τ) * ofUnit (V (enclosingCell b.1) b.2)) b - 1‖ ≤
      14 * δ := by
  obtain ⟨x, i⟩ := b
  obtain ⟨hx, hx'⟩ := ChartOverTop.mem_innerBonds.1 hb; simp only at hx hx' hδ ⊢
  have hG := norm_nonneg (((gaugedBondElement R (fun _ => 1) V (x, i) : UnitQuaternion) : ℍ[ℝ]) - 1)
  have hLtt : tt ≤ (F.blockSide : ℝ) * tt := le_mul_of_one_le_left ht (by exact_mod_cast hodd.pos)
  have hτ0 := norm_nonneg τ; have hD : 20 * (F.blockSide : ℝ) * tt ≤ δ := by linarith only [hτ0, hδ, hG]
  have hτ : ‖τ‖ ≤ δ := by linarith only [hLtt, ht, hδ, hG]
  have hδ0 := (norm_nonneg _).trans hτ
  have gauge {y} (hy : y ∈ sitesOfCells D F.depth) : ‖complexBalancingGauge X R (enclosingCell y) - ofUnit 1‖ ≤ δ := by
    rw [ofUnit_one]
    exact (norm_complexBalancingGauge_sub_one_le hodd hg ht hsm (BlockLines.enclosingCell_mem hodd hy)).trans hD
  have tree {y} (hy : y ∈ sitesOfCells D F.depth) : ‖complexTreeHolonomy X y - ofUnit (treeHolonomy R y)‖ ≤ δ := by
    rw [norm_sub_ofUnit]
    exact (norm_relativeHolonomy_axisPath_sub_one_le hodd hg ht (by linarith only [hsm]) hy).trans
      (by linarith only [hD, hLtt, ht])
  have link : ‖X x i - ofUnit (R x i)‖ ≤ δ := by
    rw [norm_sub_ofUnit]
    exact (show ‖linkDeviation X R x i‖ ≤ tt from (hg (x, i) hb).1).trans (by linarith only [hD, hLtt, ht])
  let v := V (enclosingCell x) i
  have top : ‖(if IsCrossingBond (x, i) then Matrix.adjugate ((1 + τ) * ofUnit v) else 1) -
      ofUnit (if IsCrossingBond (x, i) then v⁻¹ else 1)‖ ≤ δ := by
    split_ifs
    · apply norm_adj_sub; rwa [add_mul, one_mul, add_sub_cancel_left, norm_mul_ofUnit]
    · simpa [ofUnit_one] using hδ0
  have h1 := norm_product_sub (gauge hx) (tree hx) (by linarith only [hδ1, hδ0])
  have h2 := norm_product_sub h1 link (by linarith only [hδ1, hδ0])
  have h3 := norm_product_sub h2 (norm_adj_sub (tree hx')) (by linarith only [hδ1, hδ0])
  have h4 := norm_product_sub h3 (norm_adj_sub (gauge hx')) (by linarith only [hδ1, hδ0])
  have h5 := norm_product_sub h4 top (by linarith only [hδ1, hδ0])
  have hbound : ‖ofUnit (gaugedBondElement R (fun _ => 1) V (x, i)) - 1‖ ≤ δ := by
    rw [CellContexts.norm_ofUnit_sub_one, BlockAverages.unitDeviation]; linarith only [hLtt, ht, hδ, hτ0]
  simp only [complexGaugedBondElement, gaugedBondElement, v] at hbound h5 ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h5 hbound).trans (by linarith only [hδ0]))
end BlockGeometry
end YangMills.Construction.ComplexChart

namespace YangMills.Construction.ComplexLineChart
open scoped Matrix.Norms.L2Operator
open Metric
open BlockAverages.ChartOverTop (enclosingCell_blockPoint cellOffset_blockPoint exists_blockPoint)
open BlockAverages ComplexChart ComplexChart.BlockGeometry ComplexifiedQuaternions Analytic ComplexLevels
  ComplexContours ComplexAnalyticity ComplexDifferences ComplexChainStep ComplexRemainders
  LatticeFractionalIntegration LatticePaths
open CellSpans CellContexts
section Family
variable {ι : Type} [Fintype ι]
def imagToComplexCLM : imaginaryQuaternions →L[ℝ] ComplexQuat := ofQuatCLM.comp imaginaryQuaternions.subtypeL
theorem norm_imagToComplexCLM (a : imaginaryQuaternions) : ‖imagToComplexCLM a‖ = ‖a‖ := norm_ofQuat _
def complexLine (v : ι → imaginaryQuaternions) (w : ι → ℝ) (ζ : ι → ℂ) : ComplexQuat :=
  ∑ l, ζ l • ((w l : ℂ) • imagToComplexCLM (v l))
theorem analyticAt_complexLine (v : ι → imaginaryQuaternions) (w : ι → ℝ) (z : ι → ℂ) :
    AnalyticAt ℂ (complexLine v w) z := Finset.analyticAt_fun_sum _ fun i _ => by
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt z).smul analyticAt_const
def complexLineChart (U : ChainChart F) (A : ι → ChainChart F) (w : ι → ℝ) (ζ : ι → ℂ) :
    ComplexChainChart F := spanChart U A (fun l => (w l : ℂ) * ζ l)
theorem complexLineChart_complexify (U : ChainChart F) (A : ι → ChainChart F) (w : ι → ℝ) (t : ι → ℝ) :
    complexLineChart U A w (complexifyCLM t) = realChart (chartShiftAlong U A (fun l => w l * t l)) := by
  simp [complexLineChart, spanChart, realChart, chartShiftAlong, zeroChart, complexifyCLM_apply]
end Family
-- Chart
theorem analyticAt_complexTreeHolonomy {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {z : P} (hodd : Odd F.blockSide) {D : Finset F.Cell} {X : P → F.ComplexField F.depth}
    (hX : ∀ b ∈ innerBonds D F.depth, AnalyticAt ℂ (fun w => X w b.1 b.2) z) {x : F.Site F.depth}
    (hx : x ∈ sitesOfCells D F.depth) : AnalyticAt ℂ (fun w => complexTreeHolonomy (X w) x) z := by
  obtain ⟨y, hy, h, hh, rfl⟩ := exists_blockPoint hx
  simp only [complexTreeHolonomy]; rw [enclosingCell_blockPoint hodd y hh, cellOffset_blockPoint hodd y hh]
  exact analyticAt_complexPathHolonomy (pathBondsSatisfy_axisPath _
    (fun v hv k hk => hX (cellCentre F.depth y + siteOfCoords F.depth v, k)
      (ChartOverTop.cellCentre_add_mem_innerBonds hy hv hk)) hh 1)
theorem analyticAt_complexBalancingGauge_of_near {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {z : P}
    (hodd : Odd F.blockSide) {D : Finset F.Cell} {X : P → F.ComplexField F.depth} {R : F.GaugeField F.depth}
    {tt : ℝ} (ht : 0 ≤ tt) (hsm : 4 * (F.blockSide : ℝ) * tt ≤ 1 / 8) (hX : ∀ b ∈ innerBonds D F.depth,
    AnalyticAt ℂ (fun w => X w b.1 b.2) z) (hg : ∀ b ∈ innerBonds D F.depth, BondNearReal (X z) R tt b.1 b.2)
    {y : F.Cell} (hy : y ∈ D) : AnalyticAt ℂ (fun w => complexBalancingGauge (X w) R y) z := by
  refine analyticAt_complexBalancingGauge hodd R ht hsm (fun h hh π => ?_) (fun h hh π => ?_)
  · rw [ChartOverTop.refineSite_eq_cellCentre]
    exact analyticAt_complexPathHolonomy (pathBondsSatisfy_axisPath _
      (fun v hv k hk => hX (cellCentre F.depth y + siteOfCoords F.depth v, k)
        (ChartOverTop.cellCentre_add_mem_innerBonds hy hv hk)) hh π)
  · rw [ChartOverTop.refineSite_eq_cellCentre]
    exact pathBondsSatisfy_axisPath (Q := BondNearReal (X z) R tt) _ (fun v hv k hk =>
      hg (cellCentre F.depth y + siteOfCoords F.depth v, k) (ChartOverTop.cellCentre_add_mem_innerBonds hy hv hk)) hh π
theorem analyticAt_complexGaugedBondElement {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {z : P} (hodd : Odd F.blockSide) {D : Finset F.Cell} {X : P → F.ComplexField F.depth}
    {R : F.GaugeField F.depth} {tt : ℝ} (ht : 0 ≤ tt) (hsm : 4 * (F.blockSide : ℝ) * tt ≤ 1 / 8)
    (hX : ∀ b ∈ innerBonds D F.depth, AnalyticAt ℂ (fun w => X w b.1 b.2) z)
    (hg : ∀ b ∈ innerBonds D F.depth, BondNearReal (X z) R tt b.1 b.2) {T : P → ComplexQuat}
    (hT : AnalyticAt ℂ T z) {b : F.Site F.depth × Fin 4} (hb : b ∈ innerBonds D F.depth) :
    AnalyticAt ℂ (fun w => complexGaugedBondElement (X w) (complexBalancingGauge (X w) R) (T w) b) z := by
  obtain ⟨hx, hx'⟩ := ChartOverTop.mem_innerBonds.1 hb
  have h1 := analyticAt_complexBalancingGauge_of_near hodd ht hsm hX hg (BlockLines.enclosingCell_mem hodd hx)
  have h2 := analyticAt_complexBalancingGauge_of_near hodd ht hsm hX hg (BlockLines.enclosingCell_mem hodd hx')
  have h3 := analyticAt_complexTreeHolonomy hodd hX hx
  have h4 := analyticAt_complexTreeHolonomy hodd hX hx'
  simp only [complexGaugedBondElement]
  refine ((((h1.mul h3).mul (hX b hb)).mul (analyticAt_adjugate h4)).mul (analyticAt_adjugate h2)).mul ?_
  by_cases hcr : IsCrossingBond b
  · simpa only [if_pos hcr] using analyticAt_adjugate hT
  · simp only [if_neg hcr]; exact analyticAt_const
theorem exists_leftInverse_imagToComplexCLM :
    ∃ P : ComplexQuat →L[ℝ] imaginaryQuaternions, ∀ a, P (imagToComplexCLM a) = a := by
  have hinj : LinearMap.ker (imagToComplexCLM : imaginaryQuaternions →ₗ[ℝ] ComplexQuat) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a ha; exact norm_eq_zero.1 ((norm_imagToComplexCLM a).symm.trans (norm_eq_zero.2 ha))
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  exact ⟨LinearMap.toContinuousLinearMap g, fun a => LinearMap.congr_fun hg a⟩
section Extension
variable {ι : Type} [Fintype ι]
def complexLineBondElement (R : F.FieldChain) (V : F.GaugeField F.top) (b : F.Site F.depth × Fin 4)
    (U : ChainChart F) (A : ι → ChainChart F) (w : ι → ℝ) (ε : ι → imaginaryQuaternions) (ζ : ι → ℂ) :
    ComplexQuat := complexGaugedBondElement (complexChartField R (complexLineChart U A w ζ) F.depth)
    (complexBalancingGauge (complexChartField R (complexLineChart U A w ζ) F.depth) (R F.depth))
    (unitExp (complexLine ε w ζ) * ofUnit (V (enclosingCell b.1) b.2)) b
theorem spanLocalNorm_on_ball {k : ℕ} {S : Finset F.Cell} {Y : F.Cell} {R : F.FieldChain}
    {c ρ : ℝ} {U : ChainChart F} (hU : localNorm S R U (oneSiteWeights F) Y ≤ c)
    (A : Fin k → ChainChart F) (w q : Fin k → ℝ) (hw : ∀ l, 0 ≤ w l) (hρ : 0 < ρ)
    (hbud : ρ * ∑ l, w l * q l ≤ c) (hA : ∀ l, localNorm S R (A l) (oneSiteWeights F) Y ≤ q l)
    {ζ : Fin k → ℂ} (hζ : ζ ∈ ball (0 : Fin k → ℂ) ρ) : spanLocalNorm S R U A (fun l => (w l : ℂ) * ζ l) Y ≤ 2 * c := by
  rw [two_mul]
  refine add_le_add hU ((Finset.sum_le_sum fun l _ => ?_).trans ((Finset.mul_sum _ _ _).symm.le.trans hbud))
  have h1 : ‖ζ l‖ ≤ ρ := (norm_le_pi_norm ζ l).trans (mem_ball_zero_iff.mp hζ).le
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw l)]; rw [mul_comm (w l), mul_assoc]
  exact mul_le_mul h1 (mul_le_mul_of_nonneg_left (hA l) (hw l)) (mul_nonneg (hw l) (Real.sqrt_nonneg _)) hρ.le

theorem complexLineChart_bondsOnBall (hodd : Odd F.blockSide) {R : F.FieldChain}
    {S : Finset F.Cell} {Y : F.Cell} {k : ℕ} {C₀ s c : ℝ} (ctx : CellNormBounds.CellHypotheses S Y R C₀ s (2 * c))
    (U : ChainChart F) (A : Fin k → ChainChart F) (ε : Fin k → imaginaryQuaternions) (w q : Fin k → ℝ)
    (hw : ∀ l, 0 ≤ w l) {ρ : ℝ} (hρ : 0 < ρ) (hbud : ρ * ∑ l, w l * q l ≤ c)
    (hU : localNorm S R U (oneSiteWeights F) Y ≤ c)
    (hA : ∀ l, localNorm S R (A l) (oneSiteWeights F) Y ≤ q l) (hεq : ∀ l, ‖ε l‖ ≤ q l) :
    (∀ ζ ∈ ball (0 : Fin k → ℂ) ρ, ∀ b' ∈ innerBonds (cellBall S Y 1) F.depth,
      BondNearReal (complexChartField R (complexLineChart U A w ζ) F.depth) (R F.depth) (8 * (2 * c)) b'.1 b'.2) ∧
    (∀ ζ ∈ ball (0 : Fin k → ℂ) ρ, ∀ b' ∈ innerBonds (cellBall S Y 1) F.depth,
      AnalyticAt ℂ (fun ζ' => complexChartField R (complexLineChart U A w ζ') F.depth b'.1 b'.2) ζ) ∧
    ∀ ζ ∈ ball (0 : Fin k → ℂ) ρ, ‖complexLine ε w ζ‖ ≤ c := by
  let scale (ζ : Fin k → ℂ) := fun l => (w l : ℂ) * ζ l
  have hfield (ζ) (hζ : ζ ∈ ball (0 : Fin k → ℂ) ρ) := (CellFirstVariation.analyticAt_span_fields hodd ctx U A
    (sourceBounds_spanChart hodd R U A (scale ζ) (spanLocalNorm_on_ball hU A w q hw hρ hbud hA hζ))).1
  refine ⟨fun ζ hζ b hb => ?_, fun ζ hζ b hb => ?_, fun ζ hζ => ?_⟩
  · exact ⟨(hfield ζ hζ).1 F.depth (Nat.lt_succ_self _) b hb, det_complexChartField R _ F.depth _ _⟩
  · have hs : AnalyticAt ℂ scale ζ :=
      analyticAt_pi_iff.2 fun i => analyticAt_const.mul (analyticAt_pi_iff.1 analyticAt_id i)
    exact ((hfield ζ hζ).2 F.depth (Nat.lt_succ_self _) b hb).comp hs
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => ?_).trans ((Finset.mul_sum _ _ _).symm.le.trans hbud))
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw l), norm_imagToComplexCLM]
    exact mul_le_mul ((norm_le_pi_norm ζ l).trans (mem_ball_zero_iff.mp hζ).le)
      (mul_le_mul_of_nonneg_left (hεq l) (hw l)) (mul_nonneg (hw l) (norm_nonneg _)) hρ.le

theorem rotatedField_complexLine (V : F.GaugeField F.top) (x : F.Site F.top) (i : Fin 4)
    (e : ι → F.Site F.top → Fin 4 → imaginaryQuaternions) {ε : ι → imaginaryQuaternions}
    (hε : ∀ l, ε l = e l x i) (w t : ι → ℝ) : unitExp (complexLine ε w (complexifyCLM t)) * ofUnit (V x i) =
      ofUnit (rotatedField (topVariationAlong e (fun l => w l * t l)) V x i) := by
  let a := topVariationAlong e (fun l => w l * t l) x i
  have eq : complexLine ε w (complexifyCLM t) = imagToComplexCLM a := by
    simp only [complexLine, complexifyCLM_apply, a, topVariationAlong, map_sum, map_smul, Complex.coe_smul, hε]
    simp only [smul_smul, mul_comm]
  rw [eq]; change unitExp (ofQuat (a : ℍ[ℝ])) * _ = _
  rw [← complexifiedImaginary_zero, unitExp_complexifiedImaginary_zero, ← ofUnit_mul]; rfl
end Extension
section Scale
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem le_mul_prod_of_scaled {m : ℕ} {x C : ℝ} (q : Fin m → ℝ) (hq : ∀ l, 0 ≤ q l)
    (h : ∀ w : Fin m → ℝ, (∀ l, 0 < w l) → (∀ l, w l * q l ≤ 1) → (∏ l, w l) * x ≤ C) : x ≤ C * ∏ l, q l := by
  suffices h : ∀ ε : ℝ, 0 < ε → x ≤ C * ∏ l, (q l + ε) by
    simpa only [add_zero] using RightLimits.le_at_endpoint h (by apply Continuous.continuousWithinAt; fun_prop)
  intro ε hε0; have hpos (l) : 0 < q l + ε := add_pos_of_nonneg_of_pos (hq l) hε0
  have h1 := h (fun l => (q l + ε)⁻¹) (fun l => inv_pos.2 (hpos l)) (fun l => by
    rw [inv_mul_le_iff₀ (hpos l)]
    linarith)
  have hP : 0 < ∏ l, (q l + ε) := Finset.prod_pos fun l _ => hpos l
  rw [Finset.prod_inv_distrib, inv_mul_le_iff₀ hP] at h1; linarith
theorem localRepresentation_of_extension [CompleteSpace E] {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G] [CompleteSpace G]
    (J : E →L[ℝ] G) (P : G →L[ℝ] E) (hP : ∀ x, P (J x) = x) (hJ : ∀ x, ‖J x‖ = ‖x‖)
    {S : Finset F.Cell} {R : F.FieldChain} {Y : F.Cell} {B : Finset (F.Site F.top × Fin 4)}
    {U : ChainChart F} {Φ : ChainChart F → (F.Site F.top → Fin 4 → imaginaryQuaternions) → E}
    {c M : ℝ} (hc : 0 < c) (hlocal : ∀ U' U'' v, ChartEqOnBonds S U' U'' → Φ U' v = Φ U'' v)
    (hext : ∀ (m : ℕ) (A : Fin m → ChainChart F) (e : Fin m → F.Site F.top → Fin 4 → imaginaryQuaternions)
      (w : Fin m → ℝ), (∀ l, 0 ≤ w l) → ∀ {ρ : ℝ}, 0 < ρ → ρ * ∑ l, w l * localDirectionSize S R B Y (A l) (e l) ≤ c →
        ∃ g, IsBoundedHolomorphicExtension J (fun t : Fin m → ℝ =>
          Φ (chartShiftAlong U A (fun l => w l * t l)) (topVariationAlong e (fun l => w l * t l))) g ρ M) :
    IsLocalRepresentation S R Y B (fun n => cauchyHalvingConstant n * M / (c / ((n : ℝ) + 1)) ^ n) U Φ := by
  refine ⟨hlocal, @fun m A e => ?_, @fun m A e => ?_⟩
  · let q := fun l => localDirectionSize S R B Y (A l) (e l)
    have hs : 0 ≤ ∑ l, q l := Finset.sum_nonneg fun _ _ => localDirectionSize_nonneg _ _ _ _ _ _
    obtain ⟨g,hg⟩ := hext m A e (fun _ => 1) (fun _ => zero_le_one) (ρ := c / (∑ l, q l + 1))
      (by positivity) (by
        simp only [one_mul]; change c / (∑ l, q l + 1) * ∑ l, q l ≤ c
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith)
    simpa only [one_mul] using hg.analyticAt_of_leftInverse P hP
  · let q := fun l => localDirectionSize S R B Y (A l) (e l)
    have hq (l) : 0 ≤ q l := localDirectionSize_nonneg _ _ _ _ _ _
    refine le_mul_prod_of_scaled q hq fun w hw hwq => ?_
    have hbud : c / ((m : ℝ) + 1) * ∑ l, w l * q l ≤ c := by
      have h1 : ∑ l, w l * q l ≤ m := (Finset.sum_le_sum fun l _ => hwq l).trans (by simp)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    obtain ⟨g,hg⟩ := hext m A e w (fun l => (hw l).le) (ρ := c / ((m : ℝ) + 1)) (by positivity) hbud
    have h := hg.norm_iteratedFDeriv_basis_le P hP hJ
    have he := CoordinateJetScaling.fullJet_diag
      (fun t : Fin m → ℝ => Φ (chartShiftAlong U A t) (topVariationAlong e t)) w
    simp only [CoordinateJetScaling.jet, id_eq] at he
    rwa [he, norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun l _ => (hw l).le)] at h
end Scale
def crossingRotation (b : F.Site F.depth × Fin 4) (e : F.Site F.top → Fin 4 → imaginaryQuaternions) :
    imaginaryQuaternions :=
  if IsCrossingBond b then e (enclosingCell b.1) b.2 else 0
theorem exists_bounded_extension_bondChartCoords (hB : referenceBoundsStatement)
    (hRf : referenceChordNearOneStatement) : ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ c : ℝ, 0 < c ∧
      ∀ (F : BlockFrame) (m : ℕ) (S : Finset F.Cell), F.blockSide = L → IsAdmissibleAmbient F → 1024 ≤ m →
        IsOrthantRegular S m →
        ∀ (s : ℝ) (V : F.GaugeField F.top), 0 < s → s ≤ c → IsCold S F.top s V → ∀ b ∈ chordBonds S,
          ∀ U : ChainChart F, localNorm S (referenceFieldChain S V) U (oneSiteWeights F) (enclosingCell b.1) ≤ c →
          ∀ (k : ℕ) (A : Fin k → ChainChart F) (e : Fin k → F.Site F.top → Fin 4 → imaginaryQuaternions)
            (w : Fin k → ℝ) (ρ : ℝ), (∀ l, 0 ≤ w l) → 0 < ρ →
            ρ * ∑ l, w l * localDirectionSize S (referenceFieldChain S V) (topBondsAt b) (enclosingCell b.1) (A l) (e l) ≤ c →
            ∃ g, IsBoundedHolomorphicExtension imagToComplexCLM
              (fun t : Fin k → ℝ => bondChartCoord (referenceFieldChain S V) V b
                (chartShiftAlong U A (fun l => w l * t l)) (topVariationAlong e (fun l => w l * t l))) g ρ 1 := by
  obtain ⟨C, L1, hC, hctx⟩ := cellHypotheses_of_referenceBounds hB
  obtain ⟨L2, hRef⟩ := hRf
  obtain ⟨Lg, r, hr, hLa, hLb, hLi⟩ := exists_analytic_log_near_one
  refine ⟨max (max L1 L2) 5, fun L hL hge => ?_⟩
  obtain ⟨⟨hL1, hL2⟩, hL5⟩ := (max_le_iff.mp hge).imp max_le_iff.mp id
  obtain ⟨cR, CR, hcR, hCR, href⟩ := hRef L hL hL2
  obtain ⟨c₀, y₀, hc₀, hy₀, hcx⟩ := hctx L hL hL1 hL5
  -- The same neighborhood handles the reference and the finitely many directions.
  let K := 13 * C + 1; let H : ℝ := (320 * L + 2) * K + CR
  let c := min (min c₀ cR) (min (y₀ / (2 * K)) (min 1 r / (56 * H)))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩; intro F m S hFL hamb hm hreg s V hs hsc hcold b hb U hU k A e w ρ hw hρ hbud
  have hodd : Odd F.blockSide := hFL ▸ hL
  obtain ⟨⟨hcc, hcR'⟩, hcY, hcH⟩ := (le_min_iff.mp (le_rfl : c ≤ c)).imp le_min_iff.mp le_min_iff.mp
  rw [le_div_iff₀ (by positivity)] at hcY
  rw [le_div_iff₀ (by positivity)] at hcH
  have hkc : c ≤ K * c := le_mul_of_one_le_left hc.le (by unfold K; linarith)
  have hctx' := hcx F m S hFL hamb hm hreg s V hs (hsc.trans hcc) hcold (enclosingCell b.1)
    (2 * (K * c)) (by unfold K; nlinarith [mul_le_mul_of_nonneg_left hsc hC.le]) (by linarith)
  have hGr := href F m S hFL hamb hm hreg s V hs (hsc.trans hcR') hcold b hb
  have hbD : b ∈ innerBonds (cellBall S (enclosingCell b.1) 1) F.depth :=
    BlockLines.mem_innerBonds_cellBall_of_mem_bondsOver hodd S _ (Nat.le_succ _)
      (CoordinateSeminorms.mem_bondsOver.mpr ⟨(Finset.mem_filter.mp hb).1, by simp⟩)
  have hδ : 20 * (F.blockSide : ℝ) * (8 * (2 * (K * c))) + 2 * (K * c) + CR * s ≤ H * c := by
    rw [hFL]; unfold H; linarith [mul_le_mul_of_nonneg_left hsc hCR.le]
  -- Scale the chart and the crossing rotation by the same directional budget.
  let R := referenceFieldChain S V; let ε := fun l => crossingRotation b (e l)
  let q l := localDirectionSize S R (topBondsAt b) (enclosingCell b.1) (A l) (e l)
  have hεq (l) : ‖ε l‖ ≤ q l := by
    dsimp only [q, localDirectionSize]; refine le_trans ?_ (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    by_cases hcr : IsCrossingBond b <;> simp [ε, crossingRotation, topVariationNorm, topBondsAt, hcr]
  obtain ⟨hgood, hfield, hline⟩ := complexLineChart_bondsOnBall hodd hctx' U A ε w q hw hρ
    (hbud.trans hkc) (hU.trans hkc) (fun l => le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hεq
  -- Keep the bond element in the logarithm's domain.
  let δ := H * c
  have hδ1 : 14 * δ ≤ 1 := by linarith only [hcH.trans (min_le_left _ _), show δ = H * c from rfl]
  have hδ2 : 2 * (14 * δ) < r := by linarith only [hr, hcH.trans (min_le_right _ _), show δ = H * c from rfl]
  have ht0 : 0 ≤ 8 * (2 * (K * c)) := by positivity
  have hc1 := hctx'.small.le_bound; have hc2 := hctx'.small.chart_scale_le hodd.pos
  have hsm : 4 * (F.blockSide : ℝ) * (8 * (2 * (K * c))) ≤ 1 / 8 := by linarith
  have hnear (ζ) (hζ : ζ ∈ ball (0 : Fin k → ℂ) ρ) : ‖complexLineBondElement R V b U A w ε ζ - 1‖ ≤ 14 * δ := by
    set τ : ComplexQuat := unitExp (complexLine ε w ζ) - 1 with hτ
    have hτn : ‖τ‖ ≤ 2 * (K * c) := by
      have h1 := norm_unitExp_sub_one_le ((hline ζ hζ).trans (by linarith)); have h2 := hline ζ hζ
      exact hτ.symm ▸ (by linarith)
    have e1 : unitExp (complexLine ε w ζ) = 1 + τ := by rw [hτ, add_sub_cancel]
    unfold complexLineBondElement
    exact e1.symm ▸ norm_complexGaugedBondElement_sub_one_le hodd (hgood ζ hζ) ht0 hsm hbD
      ((add_le_add (add_le_add le_rfl hτn) hGr).trans hδ) hδ1
  have hmem (ζ) (hζ : ζ ∈ ball (0 : Fin k → ℂ) ρ) : complexLineBondElement R V b U A w ε ζ ∈ ball (1 : ComplexQuat) r := by
    rw [mem_ball, dist_eq_norm]; linarith only [(hnear ζ hζ), hδ2, hr]
  refine ⟨fun ζ => Lg (complexLineBondElement R V b U A w ε ζ), hρ,
    fun ζ hζ => ?_, fun ζ hζ => hLb _ (hmem ζ hζ), fun t ht => ?_⟩
  · have hT : AnalyticAt ℂ (fun ζ' => unitExp (complexLine ε w ζ') * ofUnit (V (enclosingCell b.1) b.2)) ζ :=
      (analyticAt_unitExp (analyticAt_complexLine ε w ζ)).mul analyticAt_const
    have hE : AnalyticAt ℂ (fun ζ' => complexLineBondElement R V b U A w ε ζ') ζ :=
      analyticAt_complexGaugedBondElement hodd ht0 hsm (hfield ζ hζ) (hgood ζ hζ) hT hbD
    exact (hLa _ (hmem ζ hζ)).comp hE
  · set ζ : Fin k → ℂ := complexifyCLM t with hζd
    have hζ : ζ ∈ ball (0 : Fin k → ℂ) ρ := by rwa [mem_ball_zero_iff, hζd, norm_complexifyCLM]
    set U' := chartShiftAlong U A (fun l => w l * t l)
    set v := topVariationAlong e (fun l => w l * t l)
    set X := chartField R U' F.depth; set G := gaugedBondElement X (chartGauge R U' F.top) (rotatedField v V) b
    have hcf : complexChartField R (complexLineChart U A w ζ) F.depth = complexifyField X := by
      rw [hζd, complexLineChart_complexify, complexChartField_realChart]
    have hlink : complexBalancingGauge (complexifyField X) (R F.depth) = fun y => ofUnit (chartGauge R U' F.top y) :=
      funext fun y => complexBalancingGauge_complexify X (R F.depth) y
    have hE : complexLineBondElement R V b U A w ε ζ = ofUnit G := by
      rw [complexLineBondElement, hcf, hlink]
      refine complexGaugedBondElement_complexify X _ (rotatedField v V) b ?_
      exact fun hcr => rotatedField_complexLine V _ _ e (ε := ε) (fun l => by simp [ε, crossingRotation, hcr]) w t
    have hGn : ‖(G : ℍ[ℝ]) - 1‖ ≤ 14 * δ := by
      change BlockAverages.unitDeviation G ≤ 14 * δ
      rw [← CellContexts.norm_ofUnit_sub_one, ← hE]; exact hnear ζ hζ
    have hlog := hLi (ofQuat ((LumpContours.minimalLog G : imaginaryQuaternions) : ℍ[ℝ])) (by
      rw [norm_ofQuat]
      exact (GaugeFixing.norm_minimalLog_le G).trans_lt (by linarith))
    rw [← ofQuat_exp, ← GaugeFixing.coe_expUnit, GaugeFixing.expUnit_minimalLog] at hlog
    show imagToComplexCLM (LumpContours.minimalLog G) = Lg (complexLineBondElement R V b U A w ε ζ)
    simpa only [hE] using! hlog.symm
end YangMills.Construction.ComplexLineChart

namespace YangMills.Construction.ComplexTopFit
open scoped Matrix.Norms.L2Operator
open Metric
open BlockAverages ComplexLineChart ComplexifiedQuaternions ComplexLevels ComplexChainStep ComplexContours
  ComplexRemainders ComplexBondTerms ComplexAnalyticity ComplexDifferences ComplexCells NearbyCellTerms Analytic
variable {ι : Type} [Fintype ι]
def rotatedTopLine (V : F.GaugeField F.top) (b : F.Site (F.depth + 1) × Fin 4) (ε : ι → imaginaryQuaternions)
    (w : ι → ℝ) (ζ : ι → ℂ) : ComplexQuat := unitExp (complexLine ε w ζ) * ofUnit (V b.1 b.2)
def complexTopFit (R : F.FieldChain) (V : F.GaugeField F.top) (b : F.Site (F.depth + 1) × Fin 4) (U : ChainChart F)
    (A : ι → ChainChart F) (w : ι → ℝ) (ε : ι → imaginaryQuaternions) (ζ : ι → ℂ) : ℂ :=
  complexBlockFit (complexGaugedContourAverage (complexChartField R (complexLineChart U A w ζ) F.depth)
    (complexBalancingGauge (complexChartField R (complexLineChart U A w ζ) F.depth) (R F.depth)) b)
    (rotatedTopLine V b ε w ζ)
open CellSpans CellContexts CellFirstVariation
private theorem adjugate_sub_one_eq (A : ComplexQuat) : Matrix.adjugate A - 1 = Matrix.adjugate (A - 1) := by
  rw [adjugate_map_sub, adjugate_one_complexQuat]
theorem fit_realChart (R : F.FieldChain) (U : ChainChart F) {j : ℕ} (c : F.Site (j + 1) × Fin 4)
    (G : F.GaugeField (j + 1)) : complexBlockFit (complexGaugedContourAverage (complexChartField R (realChart U) j)
      (complexBalancingGauges R (realChart U) (j + 1)) c) (ofUnit (G c.1 c.2)) =
      ((gaugedBlockFit (chartField R U j) (chartGauge R U (j + 1)) G c : ℝ) : ℂ) := by
  rw [complexChartField_realChart, ComplexChartCoordinates.complexBalancingGauges_realChart,
    complexGaugedContourAverage_complexify]
  exact ComplexChartCoordinates.complexBlockFit_ofQuat_ofUnit _ _
attribute [local irreducible] complexGaugedContourAverage in
theorem isBoundedHolomorphicExtension_gaugedBlockFit (hodd : Odd F.blockSide)
    {k : ℕ} {R : F.FieldChain} {V : F.GaugeField F.top} {S : Finset F.Cell} {Y : F.Cell} {C₀ s c : ℝ}
    (ctx : CellNormBounds.CellHypotheses S Y R C₀ s (2 * c))
    {b : F.Site (F.depth + 1) × Fin 4} (hb : b ∈ innerBonds (cellBall S Y 1) (F.depth + 1))
    (hQ : ‖ofUnit (V b.1 b.2 * (polarUnit (contourAverage (R F.depth) b))⁻¹) - 1‖ ≤ 2 * c) (hc0 : 0 < c)
    (U : ChainChart F) (A : Fin k → ChainChart F) (e : Fin k → F.Site F.top → Fin 4 → imaginaryQuaternions)
    (ε : Fin k → imaginaryQuaternions)
    (hε : ∀ l, ε l = e l b.1 b.2) (w q : Fin k → ℝ) (hw : ∀ l, 0 ≤ w l) {ρ : ℝ} (hρ : 0 < ρ)
    (hbud : ρ * ∑ l, w l * q l ≤ c) (hU : localNorm S R U (oneSiteWeights F) Y ≤ c)
    (hA : ∀ l, localNorm S R (A l) (oneSiteWeights F) Y ≤ q l) (hεq : ∀ l, ‖ε l‖ ≤ q l) :
    IsBoundedHolomorphicExtension Complex.ofRealCLM (fun t : Fin k → ℝ =>
      gaugedBlockFit (chartField R (chartShiftAlong U A (fun l => w l * t l)) F.depth)
        (chartGauge R (chartShiftAlong U A (fun l => w l * t l)) (F.depth + 1))
        (rotatedField (topVariationAlong e (fun l => w l * t l)) V) b)
      (complexTopFit R V b U A w ε) ρ (((32 * hullBondCount F.blockSide + 2) * (2 * c)) ^ 2) := by
  have ht0 : 0 ≤ 8 * (2 * c) := by positivity
  have hc1 := ctx.small.le_bound
  have hσ : C₀ * s ≤ 1 / 64 := by linarith [ctx.const_mul_scale_le]
  obtain ⟨hgood, hfield, hline⟩ := ComplexLineChart.complexLineChart_bondsOnBall
    hodd ctx U A ε w q hw hρ hbud hU hA hεq
  have hmean (ζ) (hζ : ζ ∈ ball (0 : Fin k → ℂ) ρ) :=
    analyticAt_chartMean hodd R (W := complexLineChart U A w) (z := ζ) ht0 hσ (ctx.small.hull_scale_le hodd)
      (show F.depth < F.top from Nat.lt_succ_self _) hb (fun d hd => (hgood ζ hζ d hd).1)
      ((ctx.near.uniform hodd (mul_pos ctx.const_pos ctx.scale_pos).le) F.depth le_rfl b hb) (hfield ζ hζ)
  refine ⟨hρ, fun ζ hζ => ?_, fun ζ hζ => ?_, fun t ht => ?_⟩
  · obtain ⟨hM, hre⟩ := hmean ζ hζ
    have hT : AnalyticAt ℂ (fun ζ' => rotatedTopLine V b ε w ζ') ζ :=
      (analyticAt_unitExp (analyticAt_complexLine ε w ζ)).mul analyticAt_const
    exact analyticAt_complexBlockFit_comp hM (Or.inl hre) hT
  · refine CellContexts.topMeanBounds hodd ctx (hgood ζ hζ) hb ?_ ?_
    · rw [rotatedTopLine, Matrix.det_mul, det_unitExp, det_ofUnit, one_mul]
    · let g := V b.1 b.2; let p := polarUnit (contourAverage (R F.depth) b)
      let E := unitExp (complexLine ε w ζ)
      have hexp : ‖E - 1‖ ≤ 2 * c :=
        (norm_unitExp_sub_one_le ((hline ζ hζ).trans (by linarith))).trans (by linarith [hline ζ hζ])
      have aux : ofUnit p * Matrix.adjugate (E * ofUnit g) - 1 =
          ofUnit (p * g⁻¹) * (Matrix.adjugate E - 1) + ofUnit (p * g⁻¹) * (1 - ofUnit (g * p⁻¹)) := by
        rw [Matrix.adjugate_mul_distrib, ← ofUnit_inv, ← mul_assoc, ← ofUnit_mul, mul_sub, mul_sub, ← ofUnit_mul]
        simp [ofUnit_one]
      change ‖ofUnit p * Matrix.adjugate (E * ofUnit g) - 1‖ ≤ _
      rw [aux]; refine (norm_add_le _ _).trans ?_
      rw [norm_ofUnit_mul, norm_ofUnit_mul, adjugate_sub_one_eq, norm_adjugate, norm_sub_rev (1 : ComplexQuat)]
      exact (add_le_add hexp hQ).trans (by linarith)
  · set ζ : Fin k → ℂ := complexifyCLM t with hζd
    set U' := chartShiftAlong U A (fun l => w l * t l) with hU'
    set v := topVariationAlong e (fun l => w l * t l) with hv
    have hW : complexLineChart U A w ζ = realChart U' := complexLineChart_complexify U A w t
    have hT : rotatedTopLine V b ε w ζ = ofUnit (rotatedField v V b.1 b.2) := rotatedField_complexLine V _ _ e hε w t
    unfold complexTopFit; simpa only [hW, hT] using! (fit_realChart R U' b (rotatedField v V)).symm
end YangMills.Construction.ComplexTopFit

namespace YangMills.Construction.LowerShare
open scoped Matrix.Norms.L2Operator
open Metric Filter BlockAverages
variable {k : ℕ}
-- Weights
theorem plaquetteWeight_nonneg (Y : F.Cell) (p : F.Site 0 × Fin 4 × Fin 4) : 0 ≤ plaquetteWeight Y p := by
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num
theorem plaquetteWeight_le_one (Y : F.Cell) (p : F.Site 0 × Fin 4 × Fin 4) : plaquetteWeight Y p ≤ 1 := by
  unfold plaquetteWeight
  have h1 : ∀ x ∈ plaquetteCorners p, (if enclosingCell x = Y then (1 / 4 : ℝ) else 0) ≤ 1 / 4 := fun x _ => by
    split_ifs <;> norm_num
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  have hc : (plaquetteCorners p).card ≤ 4 := Finset.card_le_four
  have hc' : ((plaquetteCorners p).card : ℝ) ≤ 4 := by exact_mod_cast hc
  rw [nsmul_eq_mul]; linarith
theorem bondWeight_nonneg (Y : F.Cell) {j : ℕ} (c : F.Site j × Fin 4) : 0 ≤ bondWeight Y c := by
  unfold bondWeight
  split_ifs <;> norm_num
theorem bondWeight_le_one (Y : F.Cell) {j : ℕ} (c : F.Site j × Fin 4) : bondWeight Y c ≤ 1 := by
  unfold bondWeight
  split_ifs <;> norm_num
theorem innerPlaquette_of_weight_ne_zero (hodd : Odd F.blockSide) {S : Finset F.Cell} {Y : F.Cell}
    {p : F.Site 0 × Fin 4 × Fin 4} (hp : p ∈ innerPlaquettes S 0) (hn : plaquetteWeight Y p ≠ 0) :
    p ∈ innerPlaquettes (cellBall S Y 1) 0 := by
  unfold plaquetteWeight at hn; obtain ⟨x, hx, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hxY : enclosingCell x = Y := of_not_not fun hn => h (if_neg hn)
  simpa only [← hxY] using PlaquettesNearCell.plaquette_in_ball_of_corner hodd hp hx
theorem mem_innerBonds_cellBall_of_bondWeight_ne_zero (hodd : Odd F.blockSide)
    {S : Finset F.Cell} {Y : F.Cell} {j : ℕ} (hj : j ≤ F.top) {c : F.Site j × Fin 4}
    (hc : c ∈ innerBonds S j) (hn : bondWeight Y c ≠ 0) : c ∈ innerBonds (cellBall S Y 1) j := by
  refine BlockLines.mem_innerBonds_cellBall_of_endpoint hodd hj hc ?_
  by_contra! h; exact hn (by simp [bondWeight, h.1, h.2])
-- Complex
def lowerCellTerms (a : ℝ) (S : Finset F.Cell) (Y : F.Cell) (R : F.FieldChain) (W : ComplexChainChart F)
    (V : F.GaugeField F.top) (z : F.Cell) : ℂ := ∑ q ∈ plaquettesOver S {z} 0, (plaquetteWeight Y q : ℂ) *
    complexPlaquetteTerm (complexChartField R W 0) q + (a : ℂ) * ∑ j ∈ Finset.range (F.top - 1), ∑ c ∈
    bondsOver S {z} (j + 1), (bondWeight Y c : ℂ) * complexBondTerm R W V j c
def lowerExtension (a : ℝ) (S : Finset F.Cell) (Y : F.Cell) (R : F.FieldChain) (W : ComplexChainChart F)
    (V : F.GaugeField F.top) : ℂ := ∑ z ∈ cellBall S Y 1, lowerCellTerms a S Y R W V z
section Hypotheses
variable {S : Finset F.Cell} {Y : F.Cell} {R : F.FieldChain} {C₀ s y : ℝ}
theorem cellSupDist_le_of_mem_cellBall {z : F.Cell} (hz : z ∈ cellBall S Y 1) : cellSupDist Y z ≤ 1 := by
  exact (Finset.mem_filter.1 hz).2
theorem analyticAt_lowerExtension_spanChart (hodd : Odd F.blockSide) (a : ℝ)
    (V : F.GaugeField F.top) (ctx : ∀ z, CellNormBounds.CellHypotheses S z R C₀ s y) (U : ChainChart F)
    (A : Fin k → ChainChart F) {t₀ : Fin k → ℂ} (h0 : CellSpans.spanLocalNorm S R U A t₀ Y ≤ y) :
    AnalyticAt ℂ (fun t => lowerExtension a S Y R (CellSpans.spanChart U A t) V) t₀ := by
  refine Finset.analyticAt_fun_sum _ fun z hz => ?_
  have hsz := NearbyCellTerms.sourceBounds_spanChart hodd (cellSupDist_le_of_mem_cellBall hz) R U A t₀ h0
  have h := (CellFirstVariation.analyticAt_span_fields hodd (ctx z) U A hsz).2 V
  apply AnalyticAt.add
  · exact Finset.analyticAt_fun_sum _ fun q hq => analyticAt_const.fun_mul (h.1 q hq)
  · refine analyticAt_const.fun_mul ?_
    refine Finset.analyticAt_fun_sum _ fun j hj => Finset.analyticAt_fun_sum _ fun c hc => ?_
    exact analyticAt_const.fun_mul (h.2 j ((Finset.mem_range.1 hj).trans_le (Nat.sub_le _ _)) c hc).1
theorem complexBondTerm_realChart (R : F.FieldChain) (U : ChainChart F) (V : F.GaugeField F.top) {j : ℕ}
    (hj : j + 1 < F.top) (c : F.Site (j + 1) × Fin 4) : complexBondTerm R (realChart U) V j c =
      ((gaugedBlockFit (chartField R U j) (chartGauge R U (j + 1)) (chartField R U (j + 1)) c : ℝ) : ℂ) := by
  unfold complexBondTerm
  rw [ComplexBondTerms.complexFieldChain_of_ne R _ V (k := j) (by omega),
    ComplexBondTerms.complexFieldChain_of_ne R _ V (k := j + 1) (by omega)]
  conv_lhs => arg 2; rw [complexChartField_realChart]
  exact ComplexTopFit.fit_realChart R U c (chartField R U (j + 1))
theorem sum_eq_sum_fiberwise_cell {β : Type} [DecidableEq β] {M : Type} [AddCommMonoid M] (P : Finset β)
    (g : β → F.Cell) (B : Finset F.Cell) (f : β → M) (hf : ∀ p ∈ P, f p ≠ 0 → g p ∈ B) :
    ∑ p ∈ P, f p = ∑ z ∈ B, ∑ p ∈ P.filter (fun p => g p = z), f p := by
  rw [Finset.sum_fiberwise_eq_sum_filter]; exact (Finset.sum_filter_of_ne fun p hp hn => hf p hp hn).symm
theorem ofReal_lowerSlice_eq_lowerExtension (hodd : Odd F.blockSide) (a : ℝ) (V : F.GaugeField F.top)
    (U' : ChainChart F) : ((lowerEvaluation a S R Y U' : ℝ) : ℂ) = lowerExtension a S Y R (realChart U') V := by
  unfold lowerEvaluation lowerExtension lowerCellTerms; push_cast
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
  · have e1 := sum_eq_sum_fiberwise_cell (innerPlaquettes S 0) (fun p => enclosingCell p.1) (cellBall S Y 1)
      (fun p => (plaquetteWeight Y p : ℂ) *
        (1 - (((plaquetteHolonomy (chartField R U' 0) p : UnitQuaternion) : ℍ[ℝ]).re : ℂ)))
      (fun p hp hn => BlockLines.enclosingCell_mem hodd (Finset.mem_product.1 (Finset.mem_filter.1
        (innerPlaquette_of_weight_ne_zero hodd hp (fun h0 => hn (by simp [h0])))).1).1)
    refine e1.symm ▸ Finset.sum_congr rfl fun z _ => ?_
    simp only [plaquettesOver, Finset.mem_singleton]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [complexChartField_realChart, ComplexChartCoordinates.complexPlaquetteTerm_complexify]
    push_cast; rfl
  · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j + 1 < F.top := by
      have := Finset.mem_range.1 hj; simp only [BlockFrame.top] at this ⊢; omega
    have e1 := sum_eq_sum_fiberwise_cell (innerBonds S (j + 1)) (fun c => enclosingCell c.1) (cellBall S Y 1)
      (fun c => (bondWeight Y c : ℂ) * ((gaugedBlockFit (chartField R U' j) (chartGauge R U' (j + 1))
        (chartField R U' (j + 1)) c : ℝ) : ℂ))
      (fun c hc hn => BlockLines.enclosingCell_mem hodd (ChartCoordinates.innerBonds_ends
        (mem_innerBonds_cellBall_of_bondWeight_ne_zero hodd hj'.le hc (fun h0 => hn (by simp [h0])))).1)
    rw [e1]; refine Finset.sum_congr rfl fun z hz => ?_
    simp only [bondsOver, Finset.mem_singleton]
    exact Finset.sum_congr rfl fun c hc => by rw [complexBondTerm_realChart R U' V hj' c]
end Hypotheses

open CellFirstVariation NearbyCellTerms CellSpans CellContexts ComplexLevels
theorem norm_lowerExtension_le {S : Finset F.Cell} {Y : F.Cell} {R : F.FieldChain} {C₀ s y : ℝ} (hodd : Odd F.blockSide) (a : ℝ)
    (V : F.GaugeField F.top) (all : ∀ z, CellNormBounds.CellHypotheses S z R C₀ s y) (U : ChainChart F)
    (A : Fin k → ChainChart F) {t : Fin k → ℂ} (h0 : spanLocalNorm S R U A t Y ≤ y) :
    ‖lowerExtension a S Y R (spanChart U A t) V‖ ≤ 81 * (plaquetteConstant + |a| * 9) * y ^ 2 := by
  rw [mul_assoc 81]
  refine (norm_sum_le _ _).trans (BlockLines.sum_cellBall_le (by norm_num) (by unfold plaquetteConstant; positivity) ?_)
  · intro z hz'; have ctx := all z
    let W := spanChart U A t
    have hz := NearbyCellTerms.sourceBounds_spanChart hodd (cellSupDist_le_of_mem_cellBall hz') R U A t h0
    have hy := ctx.small; have hy0 := hy.pos
    have hy1 := hy.le_bound; have hCs := ctx.const_mul_scale_le
    have hball := CellSources.deviationBall_of_finsetLpNorm_le (ctx.level_le W) hz.base_le hz.upper_le (by linarith)
    have hmid := sum_norm_complexBondTerm_lowerBonds_le hodd V ctx hball
      (fun j hj c hc h hh π => ((ctx.near.uniform hodd (mul_pos ctx.const_pos ctx.scale_pos).le) j hj c hc h hh π).trans hCs)
    unfold lowerCellTerms; rw [add_mul, mul_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ => ?_).trans (sum_norm_complexPlaquetteTerm_le hodd ctx hz))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (plaquetteWeight_nonneg Y q)]
      exact mul_le_of_le_one_left (norm_nonneg _) (plaquetteWeight_le_one Y q)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hmid) (abs_nonneg a)
      refine norm_sum_lowerBonds_le hodd S z (fun j b => (bondWeight Y b : ℂ) * complexBondTerm R W V j b)
        (complexBondTerm R W V) fun j b => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bondWeight_nonneg Y b)]
      exact mul_le_of_le_one_left (norm_nonneg _) (bondWeight_le_one Y b)
end YangMills.Construction.LowerShare

namespace YangMills.Construction.ReferenceShare
open scoped Matrix.Norms.L2Operator
open BlockAverages LowerShare
variable {S : Finset F.Cell} {Y : F.Cell} {R : F.FieldChain} {C₀ s y : ℝ}
open BlockAverages.ChartCoordinates in
theorem share_congr_near (hodd : Odd F.blockSide) (a : ℝ) (R : F.FieldChain) (V : F.GaugeField F.top) (Y : F.Cell)
    {U U' : ChainChart F} (h : ChartEqOnBonds (cellBall S Y 1) U U') (v : F.Site F.top → Fin 4 → imaginaryQuaternions) :
    localCellShare a S R V Y U v = localCellShare a S R V Y U' v := by
  obtain ⟨hpEq, hbEq⟩ := chartTerms_congr hodd R R (rotatedField v V) (fun _ _ _ _ _ _ => rfl) h
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p hp => ?_) (congrArg (a * ·) (Finset.sum_congr rfl fun j hj =>
    Finset.sum_congr rfl fun c hc => ?_))
  · by_cases hw : plaquetteWeight Y p = 0
    · unfold plaquetteWeight at hw; rw [hw, zero_mul, zero_mul]
    rw [hpEq p (innerPlaquette_of_weight_ne_zero hodd hp hw)]
  · have hjn : j < F.top := Finset.mem_range.1 hj
    by_cases hw : bondWeight Y c = 0
    · unfold bondWeight at hw; rw [hw, zero_mul, zero_mul]
    rw [hbEq j hjn c (mem_innerBonds_cellBall_of_bondWeight_ne_zero hodd hjn hc hw)]
end YangMills.Construction.ReferenceShare
end
