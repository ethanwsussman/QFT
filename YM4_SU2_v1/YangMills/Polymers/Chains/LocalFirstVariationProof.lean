import YangMills.Polymers.Chains.CellContexts
open scoped Quaternion Topology Classical
set_option linter.unusedSectionVars false
noncomputable section
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.CellFirstVariation
open scoped Matrix.Norms.L2Operator
open Metric
open BlockAverages ComplexifiedQuaternions ComplexDifferences CellSpans ComplexCells ComplexContours ComplexChainStep
  ComplexRemainders ComplexLevels CellNormBounds ComplexPlaquettes ComplexAnalyticity ComplexBondTerms LevelRecursion
  CellContexts PlaquettesNearCell CellSources
variable {j : ℕ}
def cellTerms (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (W : ComplexChainChart F) (T : F.ComplexField F.top)
    (z : F.Cell) : ℂ := ∑ p ∈ plaquettesOver S {z} 0, complexPlaquetteTerm (complexChartField R W 0) p +
    (a : ℂ) * ∑ j ∈ Finset.range F.top, ∑ c ∈ bondsOver S {z} (j + 1), complexBondTermOverTop R W T j c
-- Sums
theorem complexTotalOverTop_eq_sum_cellTerms (hodd : Odd F.blockSide) (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain)
    (T : F.ComplexField F.top) (W : ComplexChainChart F) :
    complexTotalOverTop a S R W T = ∑ z ∈ S, cellTerms a S R W T z := by
  have e2 (j) : ∑ c ∈ innerBonds S (j + 1), complexBondTermOverTop R W T j c =
      ∑ z ∈ S, ∑ c ∈ bondsOver S {z} (j + 1), complexBondTermOverTop R W T j c :=
    BlockWeights.sum_innerBonds_eq_sum_cells hodd S (j + 1) (complexBondTermOverTop R W T j)
  simp only [complexTotalOverTop, cellTerms, BlockWeights.sum_innerPlaquettes_eq_sum_cells hodd S
    (complexPlaquetteTerm (complexChartField R W 0)), e2, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range F.top) (t := S)]
-- Over
open BlockAverages.ComplexChartCoordinates (complexChainOverTop_top complexChainOverTop_of_lt complexBondTermOverTop_eq)
variable {m : ℕ}
theorem analyticAt_affine_sum (c₀ : ComplexifiedQuaternions.ComplexQuat) (c : Fin m → ComplexifiedQuaternions.ComplexQuat)
    (t₀ : Fin m → ℂ) : AnalyticAt ℂ (fun w : Fin m → ℂ => c₀ + ∑ l, w l • c l) t₀ := by
  refine analyticAt_const.add (Finset.analyticAt_fun_sum _ fun l _ => ?_)
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) l).analyticAt t₀).smul analyticAt_const
attribute [local irreducible] complexGaugedContourAverage in
theorem analyticAt_span_fields (hodd : Odd F.blockSide) {S : Finset F.Cell}
    {z : F.Cell} {R : F.FieldChain} {C₀ s y : ℝ} (ctx : CellNormBounds.CellHypotheses S z R C₀ s y)
    (U : ChainChart F) (A : Fin m → ChainChart F) {t₀ : Fin m → ℂ} (hsz : SourceBounds S z R (spanChart U A t₀) y) :
    ((∀ j, j < F.top → ∀ b ∈ innerBonds (cellBall S z 1) j, ‖levelDeviation R (spanChart U A t₀) j b.1 b.2‖ ≤ 8 * y) ∧
      ∀ j, j < F.top → ∀ b ∈ innerBonds (cellBall S z 1) j,
        AnalyticAt ℂ (fun w => complexChartField R (spanChart U A w) j b.1 b.2) t₀) ∧
    ∀ V : F.GaugeField F.top, (∀ p ∈ plaquettesOver S {z} 0,
        AnalyticAt ℂ (fun w => complexPlaquetteTerm (complexChartField R (spanChart U A w) 0) p) t₀) ∧
      ∀ j, j < F.top → ∀ c ∈ bondsOver S {z} (j + 1),
        AnalyticAt ℂ (fun w => complexBondTerm R (spanChart U A w) V j c) t₀ ∧
        AnalyticAt ℂ (fun w => complexGaugedContourAverage (complexChartField R (spanChart U A w) j)
          (complexBalancingGauge (complexChartField R (spanChart U A w) j) (R j)) c) t₀ := by
  let W := spanChart U A
  have hy := ctx.small; have hy0 := hy.pos
  have hy1 := hy.le_bound
  have hball := deviationBall_of_finsetLpNorm_le (ctx.level_le (W t₀)) hsz.base_le hsz.upper_le (by linarith)
  have ht : 0 ≤ 8 * y := by positivity
  have hσ : C₀ * s ≤ 1 / 64 := ctx.const_mul_scale_le.trans (by linarith)
  have hτ := hy.hull_scale_le hodd
  have href := ctx.near.uniform hodd (mul_pos ctx.const_pos ctx.scale_pos).le
  have hF (j : ℕ) : j < F.top → ∀ b ∈ innerBonds (cellBall S z 1) j,
      AnalyticAt ℂ (fun w => complexChartField R (spanChart U A w) j b.1 b.2) t₀ := by
    induction j with
    | zero =>
      intro _ b _
      have hfine : AnalyticAt ℂ (fun w => baseSource (spanChart U A w) b.1 b.2) t₀ := by
        simp only [baseSource_spanChart]; exact analyticAt_affine_sum _ _ _
      simp only [complexChartField]; exact (analyticAt_unitExp hfine).mul analyticAt_const
    | succ j ih =>
      intro hj c hc; have hj' : j < F.top := by omega
      obtain ⟨hM, hre⟩ := analyticAt_chartMean (W := W) (z := t₀) hodd R ht hσ hτ hj' hc
        (hball.norm_deviation_le j hj') (href j hj' c hc) (ih hj')
      have hcoarse : AnalyticAt ℂ (fun w => upperSource (spanChart U A w) ⟨j, c⟩) t₀ := by
        simp only [upperSource_spanChart]; exact analyticAt_affine_sum _ _ _
      simp only [complexChartField]
      exact ((analyticAt_unitExp hcoarse).mul analyticAt_const).mul (analyticAt_unitPart hM (Or.inl hre))
  refine ⟨⟨hball.norm_deviation_le, hF⟩, fun V => ?_⟩
  let T := complexifyField V; have hF0 := hF 0 (Nat.succ_pos _)
  have hplaq (p) (hp : p ∈ plaquettesOver S {z} 0) :
      AnalyticAt ℂ (fun w => complexPlaquetteTerm (complexChartField R (W w) 0) p) t₀ := by
    obtain ⟨b1, b2, b3, b4⟩ := ColdBelowTop.plaquette_edges_mem_innerBonds (plaquette_in_cellBall hodd hp)
    simp only [complexPlaquetteTerm, complexPlaquetteHolonomy_eq]
    have h₁ := hF0 (p.1, p.2.1) b1; have h₂ := hF0 (p.1 + unitStep 0 p.2.1, p.2.2) b2
    have h₃ := hF0 (p.1 + unitStep 0 p.2.2, p.2.1) b3; have h₄ := hF0 (p.1, p.2.2) b4
    exact analyticAt_const.sub (analyticAt_trace
      (((h₁.mul h₂).mul (analyticAt_adjugate h₃)).mul (analyticAt_adjugate h₄))).div_const
  refine ⟨hplaq, fun j hj c hc => ?_⟩
  have hcD : c ∈ innerBonds (cellBall S z 1) (j + 1) :=
    BlockLines.mem_innerBonds_cellBall_of_mem_bondsOver hodd S z (by omega) hc
  obtain ⟨hM, hre⟩ := analyticAt_chartMean hodd R ht hσ hτ hj hcD (hball.norm_deviation_le j hj) (href j hj c hcD) (hF j hj)
  refine ⟨?_, hM⟩; change AnalyticAt ℂ (fun w => complexBondTermOverTop R (W w) T j c) t₀
  simp only [fun U => complexBondTermOverTop_eq R U T hj c]
  refine analyticAt_complexBlockFit_comp hM (Or.inl hre) ?_
  by_cases htop : j + 1 = F.top
  · have hjt : j = F.depth := Nat.succ.inj htop; subst hjt
    simp only [complexChainOverTop_top]; exact analyticAt_const
  · have hlt := lt_of_le_of_ne hj htop
    simpa only [fun U => complexChainOverTop_of_lt R U T hlt] using! hF (j + 1) hlt c hcD
end YangMills.Construction.CellFirstVariation

open scoped Matrix.Norms.L2Operator
open Metric Filter
namespace YangMills.Construction.ComplexChartEstimates
section Nested
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
def dirDeriv (f : E → G) (a : E) : E → G := fun t => fderiv ℂ f t a
theorem analyticAt_dirDeriv [CompleteSpace E] [CompleteSpace G] {f : E → G} {t : E} (h : AnalyticAt ℂ f t) (a : E) :
    AnalyticAt ℂ (dirDeriv f a) t := ((ContinuousLinearMap.apply ℂ G a).analyticAt _).comp h.fderiv
end Nested
section Segments
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
theorem hasDerivAt_real_line {f : E → G} {e d : E} {x : ℝ} (h : DifferentiableAt ℂ f (e + (x : ℂ) • d)) :
    HasDerivAt (fun x' : ℝ => f (e + (x' : ℂ) • d)) (fderiv ℂ f (e + (x : ℂ) • d) d) x := by
  have h1 : HasDerivAt (fun x' : ℝ => e + (x' : ℂ) • d) d x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt : HasDerivAt (fun x' : ℝ => (x' : ℂ)) 1 x).smul_const d).const_add e
  exact (h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x h1
theorem norm_sub_sub_le_of_dirDeriv_le {f : E → G} {e d : E} {B : ℝ} (L : G)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℂ f (e + (x : ℂ) • d))
    (hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖dirDeriv f d (e + (x : ℂ) • d) - L‖ ≤ B) : ‖f (e + d) - f e - L‖ ≤ B := by
  have hd (x) (hx : x ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt (fun t : ℝ => f (e + (t : ℂ) • d) - t • L)
        (dirDeriv f d (e + (x : ℂ) • d) - L) x :=
    (hasDerivAt_real_line (hf x hx)).sub (by simpa using (hasDerivAt_id' x).smul_const L)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun x hx => (hd x hx).hasDerivWithinAt) (fun x hx => hB x (Set.Ico_subset_Icc_self hx))
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero, sub_zero] at h
  rwa [sub_right_comm] at h
end Segments
section Cells
open BlockAverages
variable {m : ℕ}
def spanNorm (S : Finset F.Cell) (R : F.FieldChain) (d : Fin m → ChainChart F) (z : F.Cell) (t : Fin m → ℂ) : ℝ :=
  ∑ l, ‖t l‖ * localNorm S R (d l) (constOneWeights F) z
theorem spanNorm_add_le (S : Finset F.Cell) (R : F.FieldChain) (d : Fin m → ChainChart F) (z : F.Cell)
    (t t' : Fin m → ℂ) : spanNorm S R d z (t + t') ≤ spanNorm S R d z t + spanNorm S R d z t' := by
  unfold spanNorm; rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun l _ => ?_
  rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)
theorem spanNorm_smul (S : Finset F.Cell) (R : F.FieldChain) (d : Fin m → ChainChart F) (z : F.Cell) (c : ℂ)
    (t : Fin m → ℂ) : spanNorm S R d z (c • t) = ‖c‖ * spanNorm S R d z t := by
  unfold spanNorm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul]; ring
theorem spanNorm_single (S : Finset F.Cell) (R : F.FieldChain) (d : Fin m → ChainChart F) (z : F.Cell) (l : Fin m) :
    spanNorm S R d z (Pi.single l 1) = localNorm S R (d l) (constOneWeights F) z := by
  rw [spanNorm, Fintype.sum_eq_single l]
  · simp
  · intro b hb; simp [Pi.single_eq_of_ne hb]
theorem spanLocalNorm_zeroChart (S : Finset F.Cell) (R : F.FieldChain) (d : Fin m → ChainChart F) (z : F.Cell)
    (t : Fin m → ℂ) : CellSpans.spanLocalNorm S R (zeroChart F) d t z = spanNorm S R d z t := by
  simp only [CellSpans.spanLocalNorm, spanNorm, CoordinateSeminorms.localNorm_zeroChart, zero_add]
abbrev cellTermsOnSpan (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (V : F.GaugeField F.top)
    (d : Fin m → ChainChart F) (z : F.Cell) : (Fin m → ℂ) → ℂ :=
  fun t => complexCellTerms a S R (CellSpans.spanChart (zeroChart F) d t) V z
theorem analyticAt_cellTermsOnSpan_of_sourceBounds (hodd : Odd F.blockSide) (a : ℝ) {S : Finset F.Cell} {z : F.Cell}
    {R : F.FieldChain} (V : F.GaugeField F.top) {C₀ s y : ℝ} (ctx : CellNormBounds.CellHypotheses S z R C₀ s y)
    (d : Fin m → ChainChart F) {t₀ : Fin m → ℂ} (hsz : CellNormBounds.SourceBounds S z R
    (CellSpans.spanChart (zeroChart F) d t₀) y) : AnalyticAt ℂ (cellTermsOnSpan a S R V d z) t₀ := by
  obtain ⟨hp, hb⟩ := (CellFirstVariation.analyticAt_span_fields hodd ctx (zeroChart F) d hsz).2 V
  refine (Finset.analyticAt_fun_sum _ hp).add (analyticAt_const.mul ?_)
  exact Finset.analyticAt_fun_sum _ fun j hj => Finset.analyticAt_fun_sum _ fun c hc =>
    (hb j (Finset.mem_range.mp hj) c hc).1
theorem analyticAt_cellTermsOnSpan
    (hodd : Odd F.blockSide) (a : ℝ) {S : Finset F.Cell} {z : F.Cell} {R : F.FieldChain} (V : F.GaugeField F.top)
    {C₀ s y : ℝ} (ctx : CellNormBounds.CellHypotheses S z R C₀ s y) (d : Fin m → ChainChart F) {t₀ : Fin m → ℂ}
    (h0 : spanNorm S R d z t₀ ≤ y) : AnalyticAt ℂ (cellTermsOnSpan a S R V d z) t₀ :=
  analyticAt_cellTermsOnSpan_of_sourceBounds hodd a V ctx d
    (CellSpans.sourceBounds_spanChart (S := S) (z := z) (y := y) hodd R (zeroChart F) d t₀
      (by rw [spanLocalNorm_zeroChart]; exact h0))
theorem sourceBounds_of_localNorm_pair (hodd : Odd F.blockSide) {S : Finset F.Cell} {z : F.Cell}
    (R : F.FieldChain) (W : ComplexChainChart F) {y : ℝ} (h : localNorm S R W.re (constOneWeights F) z +
    localNorm S R W.im (constOneWeights F) z ≤ y) : CellNormBounds.SourceBounds S z R W y := by
  have e : CellSpans.spanChart W.re ![W.im] ![Complex.I] = W := by
    simp [CellSpans.spanChart, chartShiftAlong, zeroChart]
  have h1 := CellSpans.sourceBounds_spanChart (S := S) (z := z) (y := y) hodd R W.re ![W.im] ![Complex.I] (by
    unfold CellSpans.spanLocalNorm
    simpa using h)
  rwa [e] at h1
def secondDiffBound (L : ℕ) (a del : ℝ) : ℝ :=
  CellBounds.cellSecondDiffConst (HullBounds.hullFactor L) (200000 * (L : ℝ) ^ 2) a * Real.exp (2 * del)
theorem secondDiffBound_nonneg {L : ℕ} (a del : ℝ) : 0 ≤ secondDiffBound L a del := by
  have hF := ComplexCells.hullFactor_nonneg L
  unfold secondDiffBound CellBounds.cellSecondDiffConst CellBounds.secondDiffConst; positivity
/-- Both local outputs are controlled by the same weighted second differences. -/
def CellReading {E : Type} [NormedAddCommGroup E] (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain)
    (V : F.GaugeField F.top) (z : F.Cell) (d : Fin m → ChainChart F) (G : (Fin m → ℂ) → E) : Prop :=
  let w := CellSpans.spanChart (zeroChart F) d
  ∀ t₀ t₁ t₂ t₃ M, CellBounds.CellOutputs a S R V z (w t₀) (w t₁) (w t₂) (w t₃) M → ‖G t₃ - G t₁ - G t₂ + G t₀‖ ≤ M

open CellSpans in
theorem norm_dirDeriv_two_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (hodd : Odd F.blockSide) (h2 : 2 ≤ F.blockSide)
    {a : ℝ} {S : Finset F.Cell} {z : F.Cell} {R : F.FieldChain} (V : F.GaugeField F.top) {C₀ s y : ℝ}
    (ctx : CellNormBounds.CellHypotheses S z R C₀ s y) (d : Fin m → ChainChart F) (l1 l2 : Fin m) {φ : F.Cell → ℝ}
    {del θ : ℝ} (hdel : 0 ≤ del) (hφ : ∀ y y', |φ y - φ y'| ≤ del * cellSupDist y y') (hθ : |θ| ≤ 1 / 8)
    (p : F.Site 0) {t : Fin m → ℂ} (ht : spanNorm S R d z t ≤ 3 * y / 4)
    {G : (Fin m → ℂ) → E} (han : AnalyticAt ℂ G t) (hread : CellReading a S R V z d G) :
    ‖dirDeriv (dirDeriv G (Pi.single l2 1)) (Pi.single l1 1) t‖ ≤
      secondDiffBound F.blockSide a del * localNorm S R (d l1) (classWeight F φ θ p) z *
        localNorm S R (d l2) (invertedWeights (classWeight F φ θ p)) z := by
  refine Analytic.mixedDerivativeOfSecondDifferences m G _ t (Pi.single l1 1) (Pi.single l2 1)
    (mul_nonneg (mul_nonneg (secondDiffBound_nonneg (L := F.blockSide) a del) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) han ?_
  have hy0 : 0 < y := ctx.small.pos
  set n1 := localNorm S R (d l1) (constOneWeights F) z with hn1
  set n2 := localNorm S R (d l2) (constOneWeights F) z with hn2
  have hn10 : 0 ≤ n1 := Real.sqrt_nonneg _; have hn20 : 0 ≤ n2 := Real.sqrt_nonneg _
  refine ⟨y / (8 * (n1 + n2 + 1)), by positivity, fun τ₁ τ₂ h₁ h₂ => ?_⟩
  have hδ {τ : ℂ} (hτ : ‖τ‖ < y / (8 * (n1 + n2 + 1))) : ‖τ‖ * (n1 + n2 + 1) ≤ y / 8 := by
    rw [lt_div_iff₀ (by positivity)] at hτ; linarith
  have hδ₁ : ‖τ₁‖ * n1 ≤ y / 8 := (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)).trans (hδ h₁)
  have hδ₂ : ‖τ₂‖ * n2 ≤ y / 8 := (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)).trans (hδ h₂)
  have s1 (t' : Fin m → ℂ) (τ : ℂ) (l : Fin m) : spanNorm S R d z (t' + τ • (Pi.single l 1 : Fin m → ℂ)) ≤
        spanNorm S R d z t' + ‖τ‖ * localNorm S R (d l) (constOneWeights F) z := by
    exact (spanNorm_add_le S R d z _ _).trans (by rw [spanNorm_smul, spanNorm_single])
  have m₁ := s1 t τ₁ l1; have m₂ := s1 t τ₂ l2
  have m₃ := s1 (t + τ₁ • (Pi.single l1 1 : Fin m → ℂ)) τ₂ l2
  have hsource (v : Fin m → ℂ) (hv : spanNorm S R d z v ≤ y) :=
    sourceBounds_spanChart (S := S) (z := z) (y := y) hodd R (zeroChart F) d v (by rwa [spanLocalNorm_zeroChart])
  have hpar := sourceParallelogram_spanChart (zeroChart F) d
    (t₀ := t) (t₁ := t + τ₁ • (Pi.single l1 1 : Fin m → ℂ)) (t₂ := t + τ₂ • (Pi.single l2 1 : Fin m → ℂ))
    (t₃ := t + τ₁ • (Pi.single l1 1 : Fin m → ℂ) + τ₂ • (Pi.single l2 1 : Fin m → ℂ)) (by abel)
  have hb := CellNormBounds.cellSecondDiff_of_sources hodd h2 a V hpar ctx
    (hsource _ (by linarith)) (hsource _ (by linarith)) (hsource _ (by linarith)) (hsource _ (by linarith)) hθ p
    (weightedSourceBounds_single hodd R (zeroChart F) d t τ₁ l1 (θ := θ) (w := classWeight F φ θ p)
      (κ := Real.exp (del - φ z) * ((F.blockSide : ℝ) ^ F.top) ^ (-θ)) p (by positivity)
      (fun j x hx => (scaleWeight_le_classWeight (S := S) hodd hdel hφ θ p z x hx).1))
    (weightedSourceBounds_single hodd R (zeroChart F) d t τ₂ l2 (θ := -θ) (w := invertedWeights (classWeight F φ θ p))
      (κ := Real.exp (del + φ z) * ((F.blockSide : ℝ) ^ F.top) ^ θ) p (by positivity)
      (fun j x hx => (scaleWeight_le_classWeight (S := S) hodd hdel hφ θ p z x hx).2))
  refine (hread _ _ _ _ _ hb).trans (le_of_eq ?_)
  have eN : ((F.blockSide : ℝ) ^ F.top) ^ (-θ) * ((F.blockSide : ℝ) ^ F.top) ^ θ = 1 := by
    rw [← Real.rpow_add (BlockAverages.blockScale_pos F hodd.pos)]; simp
  have eE : Real.exp (2 * del) = (Real.exp (del - φ z) * Real.exp (del + φ z)) *
        (((F.blockSide : ℝ) ^ F.top) ^ (-θ) * ((F.blockSide : ℝ) ^ F.top) ^ θ) := by
    rw [eN, mul_one, ← Real.exp_add]; congr 1; ring
  rw [secondDiffBound, eE]; ring
-- Mixed
variable {a : ℝ} {S : Finset F.Cell} {z : F.Cell} {R : F.FieldChain} {C₀ s y : ℝ}
def thirdDiffBound (L : ℕ) (a del y : ℝ) : ℝ := secondDiffBound L a del / (y / 8)
theorem thirdDiffBound_nonneg {L : ℕ} (a del : ℝ) {y : ℝ} (hy : 0 < y) : 0 ≤ thirdDiffBound L a del y :=
  div_nonneg (secondDiffBound_nonneg (L := L) a del) (by positivity)

/-- A bounded Hessian varies by at most its line estimate on the smaller ball.
This applies both to a real chart line and to a complex step. -/
private theorem cellHessian_sub_le (hodd : Odd F.blockSide)
    (V : F.GaugeField F.top) (ctx : CellNormBounds.CellHypotheses S z R C₀ s y)
    (d : Fin m → ChainChart F) (u v : Fin m → ℂ) {del X Y N : ℝ} {t : Fin m → ℂ}
    (ht : spanNorm S R d z t ≤ N) (hN : N ≤ y / 2)
    (hB : ∀ x, spanNorm S R d z x ≤ 3 * y / 4 → AnalyticAt ℂ (cellTermsOnSpan a S R V d z) x →
      ‖dirDeriv (dirDeriv (cellTermsOnSpan a S R V d z) v) u x‖ ≤ secondDiffBound F.blockSide a del * X * Y) :
    ‖dirDeriv (dirDeriv (cellTermsOnSpan a S R V d z) v) u t -
      dirDeriv (dirDeriv (cellTermsOnSpan a S R V d z) v) u 0‖ ≤ thirdDiffBound F.blockSide a del y * N * X * Y := by
  have hy := ctx.small.pos
  have ha (x) (hx : spanNorm S R d z x ≤ 3 * y / 4) :=
    analyticAt_cellTermsOnSpan hodd a V ctx d (hx.trans (by linarith))
  let H := dirDeriv (dirDeriv (cellTermsOnSpan a S R V d z) v) u
  have hb (x) (hx : spanNorm S R d z x ≤ 3 * y / 4) := hB x hx (ha x hx)
  have hM := (norm_nonneg _).trans (hb t (ht.trans (by linarith)))
  have h := ComplexRemainders.norm_sub_le_of_bound_on_lines
    (spanNorm_add_le S R d z) (spanNorm_smul S R d z) (G := H) (ε := 3 * y / 4) 0 t
    (fun w hw => by
      have hH : DifferentiableAt ℂ H (0 + w • t) :=
        (analyticAt_dirDeriv (analyticAt_dirDeriv (ha _ hw.le) v) u).differentiableAt
      exact hH.comp w (show DifferentiableAt ℂ (fun q : ℂ => 0 + q • t) w by fun_prop))
    (fun _ hw => hb _ hw.le) (y / 8) (by positivity)
    (by simp [spanNorm]; linarith) (by rw [zero_add]; linarith)
  rw [zero_add] at h; refine (h.trans (mul_le_mul_of_nonneg_left ht (div_nonneg hM (by positivity)))).trans_eq ?_
  unfold thirdDiffBound; ring
end Cells
section Sums
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem dirDeriv_sum {ι : Type} (T : Finset ι) (f : ι → E → ℂ) {t : E} (a : E) (h : ∀ i ∈ T,
    DifferentiableAt ℂ (f i) t) : dirDeriv (fun t => ∑ i ∈ T, f i t) a t = ∑ i ∈ T, dirDeriv (f i) a t := by
  unfold dirDeriv; simp [fderiv_fun_sum h]
theorem dirDeriv_two_sum {ι : Type} (T : Finset ι) (f : ι → E → ℂ) {t : E} (a b : E) (h : ∀ i ∈ T, AnalyticAt ℂ
    (f i) t) : dirDeriv (dirDeriv (fun t => ∑ i ∈ T, f i t) a) b t = ∑ i ∈ T, dirDeriv (dirDeriv (f i) a) b t := by
  have h1 : ∀ᶠ t' in 𝓝 t, ∀ i ∈ T, AnalyticAt ℂ (f i) t' :=
    (Filter.eventually_all_finset T).2 fun i hi => (h i hi).eventually_analyticAt
  have h2 : dirDeriv (fun t => ∑ i ∈ T, f i t) a =ᶠ[𝓝 t] fun t => ∑ i ∈ T, dirDeriv (f i) a t :=
    Filter.Eventually.mono h1 fun t' ht' => dirDeriv_sum T f a fun i hi => (ht' i hi).differentiableAt
  show fderiv ℂ _ t b = _; rw [h2.fderiv_eq]
  exact dirDeriv_sum T (fun i => dirDeriv (f i) a) b fun i hi => (analyticAt_dirDeriv (h i hi) a).differentiableAt
end Sums
-- Real Form
section Family
open BlockAverages
variable {m : ℕ}
def totalOnSpan (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (V : F.GaugeField F.top) (d : Fin m → ChainChart F) :
    (Fin m → ℂ) → ℂ := fun t => complexTotalOverTop a S R (CellSpans.spanChart (zeroChart F) d t) (complexifyField V)
theorem totalOnSpan_eq_sum (hodd : Odd F.blockSide) (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (V : F.GaugeField F.top)
    (d : Fin m → ChainChart F) :
    totalOnSpan a S R V d = fun t => ∑ z ∈ S, cellTermsOnSpan a S R V d z t := funext fun t =>
  CellFirstVariation.complexTotalOverTop_eq_sum_cellTerms hodd a S R (complexifyField V) _
private theorem analyticAt_totalOnSpan (hodd : Odd F.blockSide) {a : ℝ} {S : Finset F.Cell}
    {R : F.FieldChain} {V : F.GaugeField F.top} {d : Fin m → ChainChart F} {t : Fin m → ℂ}
    (h : ∀ z ∈ S, AnalyticAt ℂ (cellTermsOnSpan a S R V d z) t) : AnalyticAt ℂ (totalOnSpan a S R V d) t := by
  rw [totalOnSpan_eq_sum hodd]; exact Finset.analyticAt_fun_sum _ h
abbrev basisVec (l : Fin m) : Fin m → ℂ := Pi.single l 1
theorem spanChart_two_real (d : Fin m → ChainChart F) (l1 l2 : Fin m) (τ σ : ℝ) :
    CellSpans.spanChart (zeroChart F) d ((τ : ℂ) • basisVec l1 + (σ : ℂ) • basisVec l2) =
      realChart (chartMove (chartMove ⟨fun _ _ => 0, fun _ _ _ => 0⟩ (d l1) τ) (d l2) σ) := by
  have coeff (l) : ((τ : ℂ) • basisVec l1 + (σ : ℂ) • basisVec l2 : Fin m → ℂ) l =
      (((if l = l1 then τ else 0) + (if l = l2 then σ else 0) : ℝ) : ℂ) := by
    simp only [basisVec, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  simp only [CellSpans.spanChart, realChart, chartShiftAlong, zeroChart, chartMove, coeff,
    Complex.ofReal_re, Complex.ofReal_im, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_add, Finset.sum_const_zero]
private theorem deriv_real_line {f : (Fin m → ℂ) → ℂ} {g : ℝ → ℝ} {p v : Fin m → ℂ} {x : ℝ}
    (hf : AnalyticAt ℂ f (p + (x : ℂ) • v)) (he : ∀ᶠ y : ℝ in 𝓝 x, (g y : ℂ) = f (p + (y : ℂ) • v)) :
    ((deriv g x : ℝ) : ℂ) = dirDeriv f v (p + (x : ℂ) • v) := by
  have hk := (hasDerivAt_real_line hf.differentiableAt).congr_of_eventuallyEq he
  have hr : HasDerivAt g (dirDeriv f v (p + (x : ℂ) • v)).re x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hk
  simpa only [hr.deriv] using! hr.ofReal_comp.unique hk
private theorem deriv_zero_real_line {f : (Fin m → ℂ) → ℂ} {g : ℝ → ℝ} {p v : Fin m → ℂ} (hf : AnalyticAt ℂ f p)
    (he : ∀ᶠ x : ℝ in 𝓝 0, (g x : ℂ) = f (p + (x : ℂ) • v)) : ((deriv g 0 : ℝ) : ℂ) = dirDeriv f v p := by
  simpa using deriv_real_line (p := p) (v := v) (by simpa using hf) he
theorem dirDeriv_two_totalOnSpan_zero {a : ℝ} {S : Finset F.Cell} {R : F.FieldChain} {V : F.GaugeField F.top}
    (d : Fin m → ChainChart F) (l1 l2 : Fin m) (hg : AnalyticAt ℂ (totalOnSpan a S R V d) 0) : dirDeriv (dirDeriv
    (totalOnSpan a S R V d) (basisVec l2)) (basisVec l1) 0 = (referenceSecondDeriv a S R V (d l1) (d l2) : ℂ) := by
  set g := totalOnSpan a S R V d
  symm; unfold referenceSecondDeriv
  refine deriv_zero_real_line (analyticAt_dirDeriv hg (basisVec l2)) ?_
  have hcont : ContinuousAt (fun τ : ℝ => (τ : ℂ) • basisVec l1) 0 := by fun_prop
  have hnear : ∀ᶠ τ : ℝ in 𝓝 0, AnalyticAt ℂ g ((τ : ℂ) • basisVec l1) :=
    hcont.eventually (by simpa using hg.eventually_analyticAt)
  filter_upwards [hnear] with τ hτ
  rw [zero_add]; refine deriv_zero_real_line hτ (Filter.Eventually.of_forall fun σ => ?_)
  unfold g totalOnSpan
  rw [spanChart_two_real]; exact (ComplexChartCoordinates.complexTotalOverTop_realChart a R _ V).symm
end Family
section Five
open BlockAverages
def fiveDirections (W W' : ComplexChainChart F) (A : ChainChart F) : Fin 5 → ChainChart F :=
  ![W'.re, W'.im, (complexChartSub W W').re, (complexChartSub W W').im, A]
def basePoint : Fin 5 → ℂ := basisVec 0 + Complex.I • basisVec 1
def stepVector : Fin 5 → ℂ := basisVec 2 + Complex.I • basisVec 3
theorem spanChart_basePoint (W W' : ComplexChainChart F) (A : ChainChart F) (τ : ℂ) : CellSpans.spanChart
    (zeroChart F) (fiveDirections W W' A) (basePoint + τ • basisVec 4) = complexChartMove W' A τ := by
  simp [CellSpans.spanChart, complexChartMove, chartShiftAlong, zeroChart, chartMove,
    Fin.sum_univ_five, fiveDirections, basePoint, basisVec]
theorem spanChart_basePoint_add_step (W W' : ComplexChainChart F) (A : ChainChart F) (τ : ℂ) : CellSpans.spanChart
    (zeroChart F) (fiveDirections W W' A) (basePoint + stepVector + τ • basisVec 4) = complexChartMove W A τ := by
  simp [CellSpans.spanChart, complexChartMove, chartShiftAlong, zeroChart, chartMove,
    Fin.sum_univ_five, fiveDirections, basePoint, basisVec, stepVector, complexChartSub]
variable {a : ℝ} {S : Finset F.Cell} {R : F.FieldChain} {C₀ s y : ℝ}
def pairLocalSize (S : Finset F.Cell) (R : F.FieldChain) (W W' : ComplexChainChart F) (z : F.Cell) : ℝ :=
  localNorm S R W'.re (constOneWeights F) z + localNorm S R W'.im (constOneWeights F) z + localNorm S R
    (complexChartSub W W').re (constOneWeights F) z + localNorm S R (complexChartSub W W').im (constOneWeights F) z
theorem spanNorm_segment_le (W W' : ComplexChainChart F) (A : ChainChart F) (z : F.Cell) {u x : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) : spanNorm S R (fiveDirections W W' A) z
    ((u : ℂ) • (basePoint + (x : ℂ) • stepVector)) ≤ pairLocalSize S R W W' z := by
  let d := fiveDirections W W' A
  have shrink {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : Fin 5 → ℂ) :
      spanNorm S R d z ((t : ℂ) • v) ≤ spanNorm S R d z v := by
    rw [spanNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ht.2
  refine (shrink hu _).trans ((spanNorm_add_le _ _ _ _ _ _).trans ?_)
  rw [pairLocalSize, add_assoc]; refine add_le_add ?_ ((shrink hx _).trans ?_)
  all_goals
    refine (spanNorm_add_le _ _ _ _ _ _).trans ?_
    rw [spanNorm_smul, spanNorm_single, spanNorm_single]; simp [d, fiveDirections]
theorem spanNorm_line_le (W W' : ComplexChainChart F) (A : ChainChart F) (z : F.Cell) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    spanNorm S R (fiveDirections W W' A) z (basePoint + (x : ℂ) • stepVector) ≤ pairLocalSize S R W W' z := by
  simpa using spanNorm_segment_le (S := S) (R := R) W W' A z (u := 1) (by simp) hx
theorem dirDeriv_stepVector {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (G : (Fin 5 → ℂ) → E) (t : Fin 5 → ℂ) :
    dirDeriv G stepVector t = dirDeriv G (basisVec 2) t + Complex.I • dirDeriv G (basisVec 3) t := by
  simp [dirDeriv, stepVector]
theorem norm_dirDeriv_two_stepVector_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (hodd : Odd F.blockSide)
    (h2 : 2 ≤ F.blockSide) (V : F.GaugeField F.top) {z : F.Cell} (ctx : CellNormBounds.CellHypotheses S z R C₀ s y)
    (W W' : ComplexChainChart F) (A : ChainChart F) {φ : F.Cell → ℝ} {del θ : ℝ} (hdel : 0 ≤ del)
    (hφ : ∀ y y', |φ y - φ y'| ≤ del * cellSupDist y y') (hθ : |θ| ≤ 1 / 8) (p : F.Site 0) {p₀ : Fin 5 → ℂ}
    (hp : spanNorm S R (fiveDirections W W' A) z p₀ ≤ 3 * y / 4)
    {G : (Fin 5 → ℂ) → E} (han : AnalyticAt ℂ G p₀) (hread : CellReading a S R V z (fiveDirections W W' A) G) :
    ‖dirDeriv (dirDeriv G (basisVec 4)) stepVector p₀‖ ≤ secondDiffBound F.blockSide a del *
        (localNorm S R (complexChartSub W W').re (classWeight F φ θ p) z +
          localNorm S R (complexChartSub W W').im (classWeight F φ θ p) z) *
        localNorm S R A (invertedWeights (classWeight F φ θ p)) z := by
  rw [dirDeriv_stepVector]
  have b2 := norm_dirDeriv_two_le (a := a) hodd h2 V ctx (fiveDirections W W' A) 2 4 hdel hφ hθ p hp han hread
  have b3 := norm_dirDeriv_two_le (a := a) hodd h2 V ctx (fiveDirections W W' A) 3 4 hdel hφ hθ p hp han hread
  refine (norm_add_le _ _).trans ?_
  simpa only [norm_smul, Complex.norm_I, one_mul, mul_add, add_mul] using! add_le_add b2 b3
-- Total
theorem complexFirstVariation_eq_dirDeriv {V : F.GaugeField F.top} {X : ComplexChainChart F}
    {d : Fin 5 → ChainChart F} {A : ChainChart F} {t : Fin 5 → ℂ} (he : ∀ τ, CellSpans.spanChart (zeroChart F) d
    (t + τ • basisVec 4) = complexChartMove X A τ) (h : AnalyticAt ℂ (totalOnSpan a S R V d) t) :
    complexFirstVariation a S R X (complexifyField V) A = dirDeriv (totalOnSpan a S R V d) (basisVec 4) t := by
  have hd : HasDerivAt (fun τ : ℂ => totalOnSpan a S R V d (t + τ • basisVec 4))
    (dirDeriv (totalOnSpan a S R V d) (basisVec 4) t) 0 := h.differentiableAt.hasFDerivAt.hasLineDerivAt _
  simpa only [complexFirstVariation, totalOnSpan, he] using hd.deriv
theorem dirDeriv_two_stepVector_eq_referenceForm {V : F.GaugeField F.top} (W W' : ComplexChainChart F)
    (A : ChainChart F) (hg : AnalyticAt ℂ (totalOnSpan a S R V (fiveDirections W W' A)) 0) :
    dirDeriv (dirDeriv (totalOnSpan a S R V (fiveDirections W W' A)) (basisVec 4)) stepVector 0 =
    complexReferenceSecondDeriv a S R V (complexChartSub W W') A := by
  have h2 := dirDeriv_two_totalOnSpan_zero (fiveDirections W W' A) 2 4 hg
  rw [dirDeriv_stepVector, h2, dirDeriv_two_totalOnSpan_zero (fiveDirections W W' A) 3 4 hg, smul_eq_mul]; rfl
theorem norm_total_firstVariation_sub_le (hodd : Odd F.blockSide) (h2 : 2 ≤ F.blockSide) (V : F.GaugeField F.top)
    (hctx : ∀ z ∈ S, CellNormBounds.CellHypotheses S z R C₀ s y) (hy : 0 < y)
    (W W' : ComplexChainChart F) (A : ChainChart F) {φ : F.Cell → ℝ} {del θ : ℝ} (hdel : 0 ≤ del)
    (hφ : ∀ y y', |φ y - φ y'| ≤ del * cellSupDist y y') (hθ : |θ| ≤ 1 / 8) (p : F.Site 0) {Ns : ℝ}
    (hNs0 : 0 ≤ Ns) (hNs : ∀ z ∈ S, pairLocalSize S R W W' z ≤ Ns) (hsm : Ns ≤ y / 2) :
    ‖complexFirstVariation a S R W (complexifyField V) A - complexFirstVariation a S R W' (complexifyField V) A -
        complexReferenceSecondDeriv a S R V (complexChartSub W W') A‖ ≤
      thirdDiffBound F.blockSide a del y * Ns * complexWeightedNorm S R (complexChartSub W W') (classWeight F φ θ p) *
        weightedNorm S R A (invertedWeights (classWeight F φ θ p)) := by
  let d := fiveDirections W W' A
  have hpt : ∀ z ∈ S, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      AnalyticAt ℂ (cellTermsOnSpan a S R V d z) ((u : ℂ) • (basePoint + (x : ℂ) • stepVector)) := fun z hz u hu x hx =>
    analyticAt_cellTermsOnSpan hodd a V (hctx z hz) d
      (((spanNorm_segment_le W W' A z hu hx).trans (hNs z hz)).trans (by linarith))
  have h11 : ∀ z ∈ S, AnalyticAt ℂ (cellTermsOnSpan a S R V d z) (basePoint + stepVector) := fun z hz => by
    simpa using hpt z hz 1 (by simp) 1 (by simp)
  have h10 : ∀ z ∈ S, AnalyticAt ℂ (cellTermsOnSpan a S R V d z) basePoint := fun z hz => by
    simpa using hpt z hz 1 (by simp) 0 (by simp)
  have h00 : ∀ z ∈ S, AnalyticAt ℂ (cellTermsOnSpan a S R V d z) 0 := fun z hz => by
    simpa using hpt z hz 0 (by simp) 0 (by simp)
  rw [complexFirstVariation_eq_dirDeriv (spanChart_basePoint_add_step W W' A) (analyticAt_totalOnSpan hodd h11),
    complexFirstVariation_eq_dirDeriv (spanChart_basePoint W W' A) (analyticAt_totalOnSpan hodd h10),
    ← dirDeriv_two_stepVector_eq_referenceForm W W' A (analyticAt_totalOnSpan hodd h00), totalOnSpan_eq_sum hodd,
    dirDeriv_sum S _ _ fun z hz => (h11 z hz).differentiableAt, dirDeriv_sum S _ _ fun z hz =>
    (h10 z hz).differentiableAt, dirDeriv_two_sum S _ _ _ h00, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  set w := classWeight F φ θ p; set wi := invertedWeights w
  set X := (complexChartSub W W').re; set Y := (complexChartSub W W').im
  have hthird := thirdDiffBound_nonneg (L := F.blockSide) a del hy
  have cs (Z : ChainChart F) : ∑ z ∈ S, localNorm S R Z w z * localNorm S R A wi z ≤
    weightedNorm S R Z w * weightedNorm S R A wi := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  change _ ≤ thirdDiffBound F.blockSide a del y * Ns * (weightedNorm S R X w + weightedNorm S R Y w) *
    weightedNorm S R A wi
  rw [mul_assoc _ (_ + _), add_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (cs X) (cs Y)) (mul_nonneg hthird hNs0))
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_; rw [← add_mul, ← mul_assoc]
  refine norm_sub_sub_le_of_dirDeriv_le (f := dirDeriv (cellTermsOnSpan a S R V d z) (basisVec 4))
    (e := basePoint) (d := stepVector) _ ?_ ?_
  · intro x hx
    have han : AnalyticAt ℂ (cellTermsOnSpan a S R V d z) (basePoint + (x : ℂ) • stepVector) := by
      simpa using hpt z hz 1 (by simp) x hx
    exact (analyticAt_dirDeriv han _).differentiableAt
  · intro x hx
    refine cellHessian_sub_le hodd V (hctx z hz) d stepVector (basisVec 4)
      ((spanNorm_line_le W W' A z hx).trans (hNs z hz)) hsm ?_
    exact fun w hw han => norm_dirDeriv_two_stepVector_le (a := a)
      hodd h2 V (hctx z hz) W W' A hdel hφ hθ p hw han (fun _ _ _ _ _ h => h.1)
theorem norm_topBondAverageVelocity_sub_le (hodd : Odd F.blockSide)
    (h2 : 2 ≤ F.blockSide) (V : F.GaugeField F.top) {z : F.Cell} (ctx : CellNormBounds.CellHypotheses S z R C₀ s y)
    {b : F.Site F.top × Fin 4} (hb : b ∈ bondsOver S {z} F.top) (W W' : ComplexChainChart F) (A : ChainChart F)
    {φ : F.Cell → ℝ} {del θ : ℝ} (hdel : 0 ≤ del) (hφ : ∀ y y', |φ y - φ y'| ≤ del * cellSupDist y y')
    (hθ : |θ| ≤ 1 / 8) (p : F.Site 0) (hs : pairLocalSize S R W W' z ≤ y / 2) :
    ‖topBondAverageVelocity R W A b - topBondAverageVelocity R W' A b‖ ≤ secondDiffBound F.blockSide a del *
        (localNorm S R (complexChartSub W W').re (classWeight F φ θ p) z +
          localNorm S R (complexChartSub W W').im (classWeight F φ θ p) z) *
        localNorm S R A (invertedWeights (classWeight F φ θ p)) z := by
  have hy0 : 0 < y := ctx.small.pos
  set d := fiveDirections W W' A
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, spanNorm S R d z (basePoint + (x : ℂ) • stepVector) ≤ y / 2 := fun x hx =>
    (spanNorm_line_le W W' A z hx).trans hs
  let G := fun t => topBondGaugedAverage R (CellSpans.spanChart (zeroChart F) d t) b
  have hcell (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : AnalyticAt ℂ G (basePoint + (x : ℂ) • stepVector) := by
    have hs := CellSpans.sourceBounds_spanChart (S := S) (z := z) (y := y) hodd R (zeroChart F) d
      (basePoint + (x : ℂ) • stepVector) (by rw [spanLocalNorm_zeroChart]; linarith only [hpt x hx, hy0])
    exact (((CellFirstVariation.analyticAt_span_fields hodd ctx (zeroChart F) d hs).2 V).2
      F.depth (Nat.lt_succ_self _) b hb).2
  have velocity (X : ComplexChainChart F) (t : Fin 5 → ℂ)
      (he : ∀ τ, CellSpans.spanChart (zeroChart F) d (t + τ • basisVec 4) = complexChartMove X A τ)
      (ht : AnalyticAt ℂ G t) : topBondAverageVelocity R X A b = dirDeriv G (basisVec 4) t := by
    have h : HasDerivAt (fun τ : ℂ => G (t + τ • basisVec 4)) (dirDeriv G (basisVec 4) t) 0 :=
      ht.differentiableAt.hasFDerivAt.hasLineDerivAt _
    simpa only [topBondAverageVelocity, G, he] using h.deriv
  rw [velocity W (basePoint + stepVector) (spanChart_basePoint_add_step W W' A)
        (by simpa using hcell 1 (by simp)),
      velocity W' basePoint (spanChart_basePoint W W' A) (by simpa using hcell 0 (by simp))]
  rw [← sub_zero (dirDeriv G _ _ - dirDeriv G _ _)]
  refine norm_sub_sub_le_of_dirDeriv_le (f := dirDeriv G (basisVec 4)) (e := basePoint) (d := stepVector) 0
    (fun x hx => (analyticAt_dirDeriv (hcell x hx) _).differentiableAt) (@fun x hx => ?_)
  rw [sub_zero]
  exact norm_dirDeriv_two_stepVector_le (a := a) (p₀ := basePoint + (x : ℂ) • stepVector)
    hodd h2 V ctx W W' A hdel hφ hθ p ((hpt x hx).trans (by linarith))
    (hcell x hx) (fun _ _ _ _ _ h => h.2 b hb)
end Five
section Assembly
open BlockAverages
variable {m : ℕ}
/-- Restrict a complex second derivative to a real chart line. -/
private theorem secondDeriv_real_line {f : (Fin m → ℂ) → ℂ} {g : ℝ → ℝ} {p v : Fin m → ℂ}
    (hf : AnalyticAt ℂ f p) (he : ∀ᶠ x : ℝ in 𝓝 0, (g x : ℂ) = f (p + (x : ℂ) • v)) :
    ((deriv (deriv g) 0 : ℝ) : ℂ) = dirDeriv (dirDeriv f v) v p := by
  have han : ∀ᶠ x : ℝ in 𝓝 0, AnalyticAt ℂ f (p + (x : ℂ) • v) := by
    have hc : ContinuousAt (fun x : ℝ => p + (x : ℂ) • v) 0 := by fun_prop
    exact hc.eventually (by simpa using hf.eventually_analyticAt)
  refine deriv_zero_real_line (analyticAt_dirDeriv hf v) ?_
  filter_upwards [han, he.eventually_nhds] with x hx hxe
  exact deriv_real_line hx hxe

private theorem sum_of_local_bounds {S : Finset F.Cell} {R : F.FieldChain} {w w' : F.SiteWeights}
    {X A : ChainChart F} {g : F.Cell → ℂ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ z ∈ S, ‖g z‖ ≤ K * localNorm S R X w z *
    localNorm S R A w' z) : ‖∑ z ∈ S, g z‖ ≤ K * weightedNorm S R X w * weightedNorm S R A w' := by
  rw [mul_assoc]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt S (localNorm S R X w) (localNorm S R A w')) hK))
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun z hz => (h z hz).trans_eq (mul_assoc _ _ _)
def chartBoundConst (L : ℕ) (a del y : ℝ) : ℝ := 4 * thirdDiffBound L a del y + secondDiffBound L a del + 1
theorem chartBoundConst_pos {L : ℕ} (a : ℝ) {del y : ℝ} (hy : 0 < y) : 0 < chartBoundConst L a del y := by
  have h3 := thirdDiffBound_nonneg (L := L) a del hy
  have h4 := secondDiffBound_nonneg (L := L) a del
  unfold chartBoundConst; positivity
theorem complexChartBounds_of_cellHypotheses (hodd : Odd F.blockSide)
    (h2 : 2 ≤ F.blockSide) (a : ℝ) {θ del c C₀ s y : ℝ} (hθ0 : 0 ≤ θ) (hθ8 : θ ≤ 1 / 8)
    (hdel : 0 < del) (hd8 : del ≤ 1 / 8) {S : Finset F.Cell} {V : F.GaugeField F.top}
    (hctx : ∀ z ∈ S, CellNormBounds.CellHypotheses S z (referenceFieldChain S V) C₀ s y) (hy : 0 < y)
    (hreg : ∀ U : ChainChart F, supWeightedNorm S del (referenceFieldChain S V) U ≤ c →
      ChartIsRegular S (referenceFieldChain S V) U)
    (hc0 : 0 < c) (hcy : 32 * c ≤ y) : ComplexChartBounds a θ del c (chartBoundConst F.blockSide a del y) S V := by
  set R := referenceFieldChain S V with hR
  have nS (U : ChainChart F) : 0 ≤ supWeightedNorm S del R U := CoordinateSeminorms.supWeightedNorm_nonneg _ _ _ _
  have nC (W : ComplexChainChart F) : 0 ≤ complexSupWeightedNorm S del R W := add_nonneg (nS _) (nS _)
  have nearP (U : ChainChart F) := CoordinateSeminorms.localNorm_le_twice_supWeightedNorm S R U hdel.le hd8
  have pairNear (W : ComplexChainChart F) (z : F.Cell) : localNorm S R W.re (constOneWeights F) z +
    localNorm S R W.im (constOneWeights F) z ≤ 2 * complexSupWeightedNorm S del R W := by
    rw [complexSupWeightedNorm, mul_add]; exact add_le_add (nearP _ z) (nearP _ z)
  have sizeAt {W : ComplexChainChart F} {z : F.Cell} (hz : z ∈ S) (hW : complexSupWeightedNorm S del R W ≤ c) :
      CellNormBounds.SourceBounds S z R W y :=
    sourceBounds_of_localNorm_pair hodd R _ ((pairNear W z).trans (by linarith))
  have hbond (b) (hbS : b ∈ innerBonds S F.top) : enclosingCell b.1 ∈ S ∧ b ∈ bondsOver S {enclosingCell b.1} F.top :=
    ⟨CoordinateSeminorms.enclosingCell_mem hodd (ChartCoordinates.innerBonds_ends hbS).1,
      CoordinateSeminorms.mem_bondsOver.2 ⟨hbS, by simp⟩⟩
  have hsize2 (W W' : ComplexChainChart F) (z : F.Cell) :
      pairLocalSize S R W W' z ≤ 4 * (complexSupWeightedNorm S del R W + complexSupWeightedNorm S del R W') := by
    have sub (U A : ChainChart F) : localNorm S R (chartMove U A (-1)) (constOneWeights F) z ≤
          localNorm S R U (constOneWeights F) z + localNorm S R A (constOneWeights F) z := by
      simpa using CoordinateSeminorms.localNorm_chartMove_le S R U A (-1) (constOneWeights F) (fun _ _ => zero_le_one) z
    simp only [pairLocalSize, complexChartSub]
    linarith only [nC W, pairNear W z, pairNear W' z, sub W.re W'.re, sub W.im W'.im]
  have hsum4 : ∀ (W W' : ComplexChainChart F), complexSupWeightedNorm S del R W ≤ c →
      complexSupWeightedNorm S del R W' ≤ c →
      4 * (complexSupWeightedNorm S del R W + complexSupWeightedNorm S del R W') ≤ y / 2 := fun W W' hW hW' => by
    linarith
  have hthird := thirdDiffBound_nonneg (L := F.blockSide) a del hy
  have weight_bound {t : ℝ} (ht : t = θ ∨ t = 0 ∨ t = -θ) : |t| ≤ 1 / 8 := by
    rcases ht with rfl | rfl | rfl
    · rwa [abs_of_nonneg hθ0]
    · norm_num
    · rwa [abs_neg, abs_of_nonneg hθ0]
  have hsecond := secondDiffBound_nonneg (L := F.blockSide) a del
  refine ⟨?_, ?_, ?_, ?_, hreg, ?_, ?_⟩
  · intro k A t hW
    refine analyticAt_totalOnSpan hodd (a := a) (S := S) (R := R) (V := V) (d := A) fun z hz => ?_
    exact analyticAt_cellTermsOnSpan_of_sourceBounds hodd a V (hctx z hz) A (sizeAt hz hW)
  · intro b hbS k A t hW; obtain ⟨hz, h1⟩ := hbond b hbS
    have hm := (CellFirstVariation.analyticAt_span_fields hodd (hctx _ hz) (zeroChart F) A (sizeAt hz hW)).2 V
    exact (hm.2 F.depth (Nat.lt_succ_self _) b h1).2
  · intro W W' hW hW' φ θ' p hθ' hφ A
    have habs := weight_bound hθ'; have hs := add_nonneg (nC W) (nC W')
    have hl := norm_total_firstVariation_sub_le (a := a) hodd h2 V hctx hy W W' A hdel.le hφ habs p
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hs) (fun z _ => hsize2 W W' z) (hsum4 W W' hW hW')
    refine hl.trans ?_
    have hX : 0 ≤ complexWeightedNorm S R (complexChartSub W W') (classWeight F φ θ' p) :=
      add_nonneg (CoordinateSeminorms.weightedNorm_nonneg _ _ _ _) (CoordinateSeminorms.weightedNorm_nonneg _ _ _ _)
    have hA := CoordinateSeminorms.weightedNorm_nonneg S R A (invertedWeights (classWeight F φ θ' p))
    have hCb : 4 * thirdDiffBound F.blockSide a del y ≤ chartBoundConst F.blockSide a del y := by
      unfold chartBoundConst; linarith
    rw [← mul_assoc _ (4 : ℝ), mul_comm _ (4 : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCb hs) hX) hA
  · intro b hbS W W' hW hW' φ θ' p hθ' hφ A; obtain ⟨hz, h1⟩ := hbond b hbS
    have habs := weight_bound hθ'
    have hl := norm_topBondAverageVelocity_sub_le (a := a) hodd h2 V (hctx _ hz) h1 W W' A hdel.le hφ habs p
      ((hsize2 W W' _).trans (hsum4 W W' hW hW'))
    refine hl.trans ?_
    have hconst : secondDiffBound F.blockSide a del ≤ chartBoundConst F.blockSide a del y := by
      unfold chartBoundConst; linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
  · intro φ θ' p hθ' hφ X A; let d : Fin 2 → ChainChart F := ![X, A]
    have h0 (z : F.Cell) : spanNorm S R d z 0 ≤ y / 2 := by simpa [spanNorm] using (half_pos hy).le
    have hcell (z) (hz : z ∈ S) := analyticAt_cellTermsOnSpan hodd a V (hctx z hz) d ((h0 z).trans (by linarith))
    have hx := dirDeriv_two_totalOnSpan_zero d 0 1 (analyticAt_totalOnSpan hodd hcell)
    have habs := weight_bound hθ'; change |referenceSecondDeriv a S R V (d 0) (d 1)| ≤ _
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hx, totalOnSpan_eq_sum hodd,
      dirDeriv_two_sum S (cellTermsOnSpan a S R V d) _ _ hcell]
    refine sum_of_local_bounds (chartBoundConst_pos (L := F.blockSide) a hy).le fun z hz => ?_
    refine (norm_dirDeriv_two_le (a := a) hodd h2 V (hctx z hz) d 0 1 hdel.le hφ habs p
      ((h0 z).trans (by linarith)) (hcell z hz) (fun _ _ _ _ _ h => h.1)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold chartBoundConst; linarith)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · intro U A hU; let d : Fin 2 → ChainChart F := ![U, A]
    let v := basisVec (0 : Fin 2); let b := basisVec (1 : Fin 2)
    set N := supWeightedNorm S del R U; have hN := nS U
    have hspan (z) (hz : z ∈ S) : spanNorm S R d z v ≤ 2 * N := by
      rw [show v = Pi.single 0 1 by rfl, spanNorm_single]; exact nearP U z
    have h₀ (z) (hz : z ∈ S) : AnalyticAt ℂ (cellTermsOnSpan a S R V d z) 0 :=
      analyticAt_cellTermsOnSpan hodd a V (hctx z hz) d (by simpa [spanNorm] using hy.le)
    have h₁ (z) (hz : z ∈ S) : AnalyticAt ℂ (cellTermsOnSpan a S R V d z) v :=
      analyticAt_cellTermsOnSpan hodd a V (hctx z hz) d ((hspan z hz).trans (by linarith))
    have e₀ := dirDeriv_two_totalOnSpan_zero d 1 1 (analyticAt_totalOnSpan hodd h₀)
    have e₁ : ((deriv (deriv fun τ : ℝ => chartAction a S R (chartMove U A τ) V) 0 : ℝ) : ℂ) =
        dirDeriv (dirDeriv (totalOnSpan a S R V d) b) b v := by
      refine secondDeriv_real_line (analyticAt_totalOnSpan hodd h₁) ?_
      refine Filter.Eventually.of_forall fun x => ?_
      have e := spanChart_two_real d 0 1 1 x; rw [Complex.ofReal_one, one_smul] at e
      have e' : chartMove (zeroChart F) U 1 = U := by cases U; simp [chartMove, zeroChart]
      change _ = realChart (chartMove (chartMove (zeroChart F) U 1) A x) at e
      rw [e'] at e; unfold totalOnSpan
      rw [show v = basisVec 0 by rfl, show b = basisVec 1 by rfl, e,
        ComplexChartCoordinates.complexTotalOverTop_realChart a R _ V]
    change |deriv (deriv fun τ : ℝ => chartAction a S R (chartMove U A τ) V) 0 -
      referenceSecondDeriv a S R V (d 1) (d 1)| ≤ _
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, e₁, ← e₀, totalOnSpan_eq_sum hodd,
      dirDeriv_two_sum S (cellTermsOnSpan a S R V d) _ _ h₁, dirDeriv_two_sum S (cellTermsOnSpan a S R V d) _ _ h₀,
      ← Finset.sum_sub_distrib, sq, ← mul_assoc]
    refine sum_of_local_bounds (mul_nonneg (chartBoundConst_pos (L := F.blockSide) a hy).le hN) (@fun z hz => ?_)
    have hφ (i j : F.Cell) : |(0 : ℝ) - 0| ≤ del * cellSupDist i j := by simp only [sub_self, abs_zero]; positivity
    let M := localNorm S R A (oneSiteWeights F) z
    have h : ‖dirDeriv (dirDeriv (cellTermsOnSpan a S R V d z) b) b v - dirDeriv
      (dirDeriv (cellTermsOnSpan a S R V d z) b) b 0‖ ≤ thirdDiffBound F.blockSide a del y * (2 * N) * M * M := by
      refine cellHessian_sub_le hodd V (hctx z hz) d b b (hspan z hz) (by linarith) fun t ht han => ?_
      have hB := norm_dirDeriv_two_le (a := a) (φ := fun _ => 0) (θ := 0)
        hodd h2 V (hctx z hz) d 1 1 hdel.le hφ (by norm_num) 0 ht han (fun _ _ _ _ _ h => h.1)
      rwa [CoordinateSeminorms.classWeight_zero, CoordinateSeminorms.invertedWeights_one] at hB
    have hC : 2 * thirdDiffBound F.blockSide a del y ≤ chartBoundConst F.blockSide a del y := by
      unfold chartBoundConst; linarith
    rw [← mul_assoc _ (2 : ℝ), mul_comm _ (2 : ℝ)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC hN) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
end Assembly
open BlockAverages in
theorem complexChartBounds_holds (hbd : referenceBoundsStatement)
    (hsm : smallChartIsRegularStatement) : complexChartBoundsStatement := by
  obtain ⟨C, L1, hC, hctx⟩ := CellContexts.cellHypotheses_of_referenceBounds hbd
  obtain ⟨Lr, hregL⟩ := hsm; refine ⟨max (max L1 Lr) 5, ?_⟩
  intro L a θ del hodd hL ha hθ0 hθ8 hd0 hd8
  obtain ⟨⟨hL1, hLr⟩, h5⟩ := (max_le_iff.mp hL).imp max_le_iff.mp id
  obtain ⟨c₁, y₀, hc₁, hy₀, hc⟩ := hctx L hodd hL1 h5; obtain ⟨c₂, hc₂, hr⟩ := hregL L hodd hLr del hd0 hd8
  set c := min (min c₁ c₂) (min (y₀ / 32) (y₀ / (26 * C))) with hcd
  have hc0 : 0 < c := lt_min (lt_min hc₁ (by positivity)) (lt_min (by positivity) (by positivity))
  obtain ⟨⟨hc_c₁, hc_c₂⟩, ⟨hc_y, hc_s⟩⟩ := (le_min_iff.mp (le_rfl : c ≤ c)).imp le_min_iff.mp le_min_iff.mp
  refine ⟨c, chartBoundConst L a del y₀, hc0, chartBoundConst_pos (L := L) a hy₀, ?_⟩
  intro F m S hFL hamb hm hreg s V hs hsc hcold
  have h26 : 26 * C * s ≤ y₀ := (le_div_iff₀' (by positivity)).mp (hsc.trans hc_s)
  have h2F : 2 ≤ F.blockSide := by omega
  have hreg' (W) (hW : supWeightedNorm S del (referenceFieldChain S V) W ≤ c) :=
    (hr F m S hFL hamb hm hreg s V hs (hsc.trans hc_c₂) hcold W (hW.trans hc_c₂)).1
  have hct : ∀ z ∈ S, CellNormBounds.CellHypotheses S z (referenceFieldChain S V) C s y₀ := fun z _ =>
    hc F m S hFL hamb hm hreg s V hs (hsc.trans hc_c₁) hcold z y₀ h26 le_rfl
  have := complexChartBounds_of_cellHypotheses (hFL ▸ hodd) h2F a hθ0 hθ8 hd0 hd8 hct hy₀ hreg' hc0 (by linarith)
  rwa [hFL] at this
end YangMills.Construction.ComplexChartEstimates

namespace YangMills.Construction.NearbyCellTerms
open BlockAverages ComplexifiedQuaternions LevelRecursion CellSpans CellSources CellNormBounds ComplexLevels
  ComplexCells ComplexChainStep ComplexRemainders ComplexContours CellBounds ComplexBondTerms
  ComplexPlaquettes PlaquettesNearCell ComplexDifferences HullBounds
variable {k : ℕ}
-- Boxes
variable {S : Finset F.Cell} {Y z : F.Cell}
theorem sourceBounds_spanChart (hL : Odd F.blockSide) (hz : cellSupDist Y z ≤ 1) (R : F.FieldChain) (U : ChainChart F)
    (A : Fin k → ChainChart F) (t : Fin k → ℂ) {y : ℝ} (hy : spanLocalNorm S R U A t Y ≤ y) :
    SourceBounds S z R (spanChart U A t) y := by
  refine CellSpans.sourceBounds_spanChart_of_subset hL (hz.trans (by decide)) ?_ R U A t hy
  intro j b hb
  obtain ⟨hc, hd⟩ := Finset.mem_filter.1 (BlockLines.enclosingCell_mem hL (ChartCoordinates.innerBonds_ends hb).1)
  exact Finset.mem_filter.2 ⟨BlockLines.innerBonds_mono (BlockLines.cellBall_subset S z 1) j hb,
    Finset.mem_filter.2 ⟨hc, (PatchLocality.cellSupDist_triangle Y z _).trans ((Nat.add_le_add hz hd).trans (by decide))⟩⟩
end YangMills.Construction.NearbyCellTerms
namespace YangMills.Construction.CellFirstVariation
open BlockAverages ComplexifiedQuaternions ComplexDifferences CellSpans ComplexCells ComplexContours ComplexChainStep
  ComplexRemainders ComplexLevels CellNormBounds ComplexPlaquettes ComplexAnalyticity ComplexBondTerms LevelRecursion
  CellContexts PlaquettesNearCell CellSources
variable {j : ℕ}
noncomputable def plaquetteConstant : ℝ := 38 ^ 2 / 2
theorem sum_norm_complexPlaquetteTerm_le (hodd : Odd F.blockSide) {S : Finset F.Cell}
    {z : F.Cell} {R : F.FieldChain} {C₀ s y : ℝ} (ctx : CellNormBounds.CellHypotheses S z R C₀ s y) {W : ComplexChainChart F}
    (hz : SourceBounds S z R W y) :
    ∑ q ∈ plaquettesOver S {z} 0, ‖complexPlaquetteTerm (complexChartField R W 0) q‖ ≤ plaquetteConstant * y ^ 2 := by
  have hg := (plaquetteBounds_of_sources hodd ctx.small (mul_pos ctx.const_pos ctx.scale_pos)
    ctx.const_mul_scale_le ctx.plaquette_le) hz
  have hpt (q) (_ : q ∈ plaquettesOver S {z} 0) :
      ‖complexPlaquetteTerm (complexChartField R W 0) q‖ ≤ ‖plaquetteGap (R 0) q (baseSource W)‖ ^ 2 / 2 := by
    rw [CellSources.complexChartField_zero, complexPlaquetteTerm_expField_eq, norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (norm_det_le _) (by norm_num)
  refine (Finset.sum_le_sum hpt).trans ?_; rw [← Finset.sum_div, sum_sq_eq_finsetLpNorm_two_sq]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (finsetLpNorm_nonneg _ _ _) hg 2) zero_le_two).trans ?_
  unfold plaquetteConstant; exact le_of_eq (by ring)
theorem sum_norm_complexBondTerm_lowerBonds_le (hodd : Odd F.blockSide) {S : Finset F.Cell} {z : F.Cell}
    {R : F.FieldChain} (V : F.GaugeField F.top) {C₀ s y : ℝ} (ctx : CellNormBounds.CellHypotheses S z R C₀ s y)
    {W : ComplexChainChart F} (hball : DeviationBall R (cellBall S z 1) W (8 * y))
    (href : ∀ j, j + 1 ≤ F.top → ∀ c ∈ innerBonds (cellBall S z 1) (j + 1), ContoursCloseAt (R j) c y) :
    ∑ x ∈ lowerBonds (cellBall S z 1), ‖complexBondTerm R W V x.1 x.2‖ ≤ 9 * y ^ 2 := by
  rw [show 9 * y ^ 2 = (3 * y) ^ 2 by ring]
  refine le_trans ?_ (pow_le_pow_left₀ (finsetLpNorm_nonneg _ _ _) (lpNorm_lowerGap_le hball ctx.defect_le) 2)
  rw [← sum_sq_eq_finsetLpNorm_two_sq]; refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨hxn, hxb⟩ := ComplexCells.mem_lowerBonds hx; have hj : x.1 < F.top := by omega
  have hn := hball.bondHullNorm_le hodd (by positivity [ctx.small.pos]) hj hxb
  obtain ⟨he, hr⟩ := lowerBond_factor hodd hxn R W V (by linarith [ctx.small.le_bound])
    (href x.1 hj x.2 hxb) ((mul_le_mul_of_nonneg_left hn (by positivity)).trans (ctx.small.hull_scale_le hodd))
  rw [he, mul_comm]; exact norm_scalar_half_det_le hr le_rfl
end YangMills.Construction.CellFirstVariation
end
