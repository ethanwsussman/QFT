import YangMills.Polymers.Chains.CriticalForAllVariationsProof
import YangMills.Polymers.Contours.PlaquettesUnderGaugesAndMoves
open scoped Quaternion Classical
noncomputable section
namespace YangMills.Construction.PlaquetteLinearization
open BlockAverages QuaternionLog
theorem adjointAction_re (g : UnitQuaternion) (a : ℍ[ℝ]) : (adjointAction g a).re = a.re := by apply GaugedCriticality.re_conj_unit
theorem _root_.YangMills.Construction.GaugeDirectionKernel.re_covariantDiff {F : BlockFrame}
    (R : F.GaugeField 0) (ξ : F.Site 0 → imaginaryQuaternions) (x : F.Site 0)
    (i : Fin 4) : (covariantDiff R (fun x => (ξ x : ℍ[ℝ])) x i).re = 0 := by
  rw [covariantDiff, Quaternion.re_sub, adjointAction_re]
  exact sub_eq_zero.mpr ((ξ (x + unitStep 0 i)).2.trans (ξ x).2.symm)
theorem curl_covariantDiff {F : BlockFrame} (R : F.GaugeField 0) (ξ : F.Site 0 → ℍ[ℝ])
    (v : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (hv : ∀ x i, ((v x i : imaginaryQuaternions) : ℍ[ℝ]) = covariantDiff R ξ x i) (q : F.Site 0 × Fin 4 × Fin 4) :
    linearizedCurl R v q = adjointAction (plaquetteHolonomy R q) (ξ q.1) - ξ q.1 := by
  obtain ⟨x, μ, ν⟩ := q
  simp only [linearizedCurl, hv, covariantDiff, plaquetteHolonomy_eq_four_edges,
    BlockAverages.adjointAction_sub, ← BlockAverages.adjointAction_mul, inv_mul_cancel_right]
  rw [add_right_comm x (unitStep 0 ν) (unitStep 0 μ)]; abel
end YangMills.Construction.PlaquetteLinearization

namespace YangMills.Construction.CellPoincare
open BlockAverages GaugeMap LatticeFractionalIntegration PatchPoints PatchFrames LatticePaths
variable {F : BlockFrame} {S : Finset F.Cell} {y : F.Cell}
-- Chart
theorem mem_cellOffsets_iff {x : Lattice4} : x ∈ cellOffsets F ↔ ∀ i, 0 ≤ x i ∧ x i < cellSideLength F := by
  simp [cellOffsets, Fintype.mem_piFinset]
theorem bound {Cs CH K : ℝ} {V : F.GaugeField F.top} {ξ : F.Site 0 → ℍ[ℝ]} {M Lf Sr : (F.Site 0 → ℝ) → F.Cell → ℝ}
    {σ : F.Cell → ℝ} (hp : PatchPotentials.PotentialSetting S V Cs CH) (hK : 0 < K)
    (hsmall : 4 * (36 * CH * (K ^ 2 + K ^ 5)) * Cs ≤ 1) (hNo : CellNormFamily S M Lf Sr σ K) (hξ : CellMeanFree S V ξ)
    (hy : y ∈ S) : M (PatchDifferences.sectionNormOn S ξ) y ≤ 2 * (36 * CH * (K ^ 2 + K ^ 5)) *
    (cellSideLength F : ℝ) * M (PatchDifferences.formNormOn S (covariantDiff (referenceFieldChain S V 0) ξ)) y := by
  have hCH := hp.kernelConst_nonneg
  set C4 : ℝ := 36 * CH * (K ^ 2 + K ^ 5) with hC4d; change 4 * C4 * Cs ≤ 1 at hsmall
  have hodd := hp.odd_side; have hL := hodd.pos
  have hNp := hp.cellSideLength_pos; have hR := hp.frames y hy
  have hl : ((F.blockSide ^ F.top : ℕ) : ℤ) = cellSideLength F := by simp [cellSideLength]
  have hcube : cornerCube (F.blockSide ^ F.top) (0 : Lattice4) = cellOffsets F := by
    simp [cornerCube, cellOffsets, cellSideLength]
  have hfill : IsFilledToward (F.blockSide ^ F.top) (0 : Lattice4) (cellOffsets F) := by
    rw [IsFilledToward, hcube]; refine ⟨fun _ => id, fun x hx i => ?_, fun x hx q hq w hw => ?_⟩
    · have h1 := mem_cellOffsets_iff.1 hx i; simp only [Pi.zero_apply, sub_zero]
      rw [abs_of_nonneg h1.1, hl]; omega
    · refine mem_cellOffsets_iff.2 fun i => ?_
      have h1 := mem_cellOffsets_iff.1 hx i
      have h2 := mem_cellOffsets_iff.1 hq i; have h3 := hw i
      exact ⟨le_trans (le_min h1.1 h2.1) h3.1, lt_of_le_of_lt h3.2 (max_lt h1.2 h2.2)⟩
  obtain ⟨Hk, G, hk⟩ := hp.homotopy (F.blockSide ^ F.top) 0 (cellOffsets F) (Nat.one_le_pow _ _ hL) hfill
  have hCs := hp.coldness_nonneg
  set κ : ℝ := 2 * (Cs / (cellSideLength F : ℝ)) with hκd; have hκ : 0 ≤ κ := by positivity
  let g := PatchDifferences.sectionNormOn S ξ
  let f := PatchDifferences.formNormOn S (covariantDiff (referenceFieldChain S V 0) ξ)
  have hM := hNo.isSeminorm_base; let H := fun t => f t + κ * g t
  -- Restrict the source to one cell before estimating its kernel.
  let A := fun t : F.Site 0 => if enclosingCell t = y then H t else 0
  have hA (t) : 0 ≤ A t := by
    unfold A; split
    · exact add_nonneg (PatchDifferences.formNormOn_nonneg _ _)
        (mul_nonneg hκ (PatchDifferences.sectionNormOn_nonneg _ _))
    · exact le_rfl
  let φ := PatchDifferences.localSection S V y ξ
  have hsum : ∑ x ∈ cellBall S y 20, M A x ≤ M H y := by
    have hyb : y ∈ cellBall S y 20 := Finset.mem_filter.2 ⟨hy, by rw [BlockLines.cellSupDist_self]; omega⟩
    rw [Finset.sum_eq_single_of_mem y hyb]
    · refine hM.mono_abs _ _ _ fun t ht => ?_; simp [A, (Finset.mem_filter.mp ht).2]
    · refine @fun x _ hxy => PatchDifferences.cellSeminorm_eq_zero_of_vanish hM fun t ht => ?_
      simp only [A, (Finset.mem_filter.mp ht).2, if_neg hxy]
  have hg {x : Lattice4} (hx : x ∈ cellOffsets F) : g (patchSite S y x) = ‖ξ (patchSite S y x)‖ :=
    if_pos (Finset.mem_filter.mp (GaugeRemainderBounds.patchSite_mem_cellSites hodd hy hx)).1
  have hstep (x) (hx : x ∈ cellOffsets F) (i) (hx' : x + basisVector i ∈ cellOffsets F) :
      ‖φ (x + basisVector i) - φ x‖ ≤ A (patchSite S y x) + A (patchSite S y (x + basisVector i)) := by
    obtain ⟨p, e⟩ := Finset.mem_filter.mp (GaugeRemainderBounds.patchSite_mem_cellSites hodd hy hx)
    obtain ⟨p', e'⟩ := Finset.mem_filter.mp (GaugeRemainderBounds.patchSite_mem_cellSites hodd hy hx')
    simp only [A, if_pos e, if_pos e', H, hg hx, hg hx']
    refine (PatchDifferences.norm_latticeDifference_localSection_le_of_mem hR (S := S) (z := y) ξ
      (BondShares.mem_patchDomain_of_mem_cellOffsets hy hL hx)
      (BondShares.mem_patchDomain_of_mem_cellOffsets hy hL hx') p p').trans ?_
    rw [add_assoc, add_assoc]; exact add_le_add le_rfl (le_add_of_nonneg_left (mul_nonneg hκ (norm_nonneg _)))
  have hpt (t) (ht : t ∈ cellSites S y) : g t = 0 ∨
      ∃ a ∈ cellOffsets F, patchSite S y a = t ∧ |g t| ≤ ‖φ a - PatchDifferences.cellMean F φ‖ + 0 := by
    obtain ⟨_, v, hv, rfl⟩ := mem_cellSites_iff_exists hodd ht
    let x : Lattice4 := fun k => closedOrthant S y k * v k + (cellSideLength F - 1) / 2
    have hx : x ∈ cellOffsets F := PatchPotentials.signedOffset_mem_cellOffsets (S := S) (z := y) hodd hv
    have e : patchSite S y x = cellCentre 0 y + siteOfCoords 0 v := by
      simp only [patchSite, x, add_sub_cancel_right, ← mul_assoc, closedOrthant_mul_self, one_mul]
    refine e ▸ .inr ⟨x, hx, rfl, ?_⟩; have hmean : PatchDifferences.cellMean F φ = 0 := hξ y hy
    rw [hmean, sub_zero, add_zero, abs_of_nonneg (show 0 ≤ g (patchSite S y x) from PatchDifferences.sectionNormOn_nonneg ξ _)]
    rw [hg hx, show ‖φ x‖ = ‖ξ (patchSite S y x)‖ from PatchDifferences.norm_localSection (S := S) (V := V) (z := y) ξ x]
  have hbound : M g y ≤ C4 * (cellSideLength F : ℝ) * M H y := by
    refine (hNo.base_le_target g y).trans ?_
    have hpt' := PatchPotentials.target_kernel_and_mean_le hp.ambient hodd hK.le hNo hy hk hCH
      (fun _ hx => BondShares.mem_patchDomain_of_mem_cellOffsets hy hodd.pos hx)
      (Finset.Subset.refl _) φ (latticeDifference φ) (endpointMean (F.blockSide ^ F.top) 0 φ)
      (fun x hx => by rw [hk.endpoint_formula φ x hx, norm_neg])
      A hA hstep hsum (le_refl 0) (y := y)
      (by rw [BlockLines.cellSupDist_self]; omega) g hpt
    simpa only [mul_zero, add_zero, hC4d] using hpt'
  have hsrc := hM.add_le f (fun t => κ * g t) y; rw [hM.smul, abs_of_nonneg hκ] at hsrc
  have ht : C4 * (cellSideLength F : ℝ) * (κ * M g y) ≤ 1 / 2 * M g y := by
    calc _ = (2 * C4 * Cs) * M g y := by rw [hκd]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hM.nonneg g y)
  change M g y ≤ 2 * C4 * (cellSideLength F : ℝ) * M f y
  linarith only [ht, hbound.trans (mul_le_mul_of_nonneg_left hsrc (by positivity))]
end YangMills.Construction.CellPoincare

set_option linter.style.haveILetI false
namespace YangMills.Construction.GaugeMotions
open BlockAverages BlockAverages.ChartCoordinates LatticePaths QuaternionLog PlaquetteLinearization
variable {F : BlockFrame}
variable {j : ℕ} in
def liftGauge (X R : F.GaugeField j) (γ : F.Site j → UnitQuaternion) (y : F.Site (j + 1)) : UnitQuaternion :=
  balancingGauge (gaugeTransform γ X) R y * γ (refineSite y) * (balancingGauge X R y)⁻¹
section Levels
variable (R : F.FieldChain) (U : ChainChart F) (ξ : F.Site 0 → imaginaryQuaternions)
def gaugeAtLevel : (j : ℕ) → ℝ → F.Site j → UnitQuaternion
  | 0, τ, x => expUnit (τ • ξ x)
  | j + 1, τ, y => liftGauge (chartField R U j) (R j) (gaugeAtLevel j τ) y
theorem gaugeAtLevel_zero : ∀ (j : ℕ) (y : F.Site j), gaugeAtLevel R U ξ j 0 y = 1 := fun j => by
  induction j with
  | zero => intro y; simp [gaugeAtLevel, BlockAverages.expUnit_at_zero]
  | succ j ih =>
    intro y; have h1 : gaugeAtLevel R U ξ j 0 = fun _ => 1 := funext ih
    simp [gaugeAtLevel, liftGauge, h1, GaugedCriticality.gaugeTransform_one]
def pureComponentCLM : ℍ[ℝ] →L[ℝ] imaginaryQuaternions := GaugedCriticality.imaginaryPartCLM
def bottomBondElement (τ : ℝ) (x : F.Site 0) (i : Fin 4) : UnitQuaternion := gaugeAtLevel R U ξ 0 τ x *
    expUnit (U.fine x i) * R 0 x i * (gaugeAtLevel R U ξ 0 τ (x + unitStep 0 i))⁻¹ * (R 0 x i)⁻¹
def fieldsAlongGauge (τ : ℝ) : F.FieldChain := gaugedChainFields (chartField R U) (fun j => gaugeAtLevel R U ξ j τ)
def gaugedChart (S : Finset F.Cell) (τ : ℝ) : ChainChart F := GaugedCriticality.chartOf S R U (fieldsAlongGauge R U ξ τ)
end Levels
-- Curve
theorem star_coe_imaginary (w : imaginaryQuaternions) : star ((w : imaginaryQuaternions) : ℍ[ℝ]) = - (w : ℍ[ℝ]) :=
  star_eq_neg_of_re_eq_zero w.2
open BlockAverages.RotatedTopAction in
theorem gaugeAtLevel_curve {S : Finset F.Cell} (hodd : Odd F.blockSide) (R : F.FieldChain)
    (U : ChainChart F) (ξ : F.Site 0 → imaginaryQuaternions)
    (hreg : ChartIsRegular S R U) : ∀ j, j ≤ F.top → ∀ y ∈ sitesOfCells S j,
    AnalyticAt ℝ (fun τ => (gaugeAtLevel R U ξ j τ y : ℍ[ℝ])) 0 ∧
    HasDerivAt (fun τ => ((gaugeAtLevel R U ξ j τ y : UnitQuaternion) : ℍ[ℝ]))
      (gaugeGeneratorAtLevel R U ξ j y) 0 := fun j => by
  induction j with
  | zero =>
    exact @fun _ y _ => ⟨analyticAt_expUnit_of_analyticAt (w := fun τ : ℝ => τ • ξ y)
      (analyticAt_id.smul analyticAt_const), GaugedCriticality.hasDerivAt_expUnit_smul (ξ y)⟩
  | succ j ih =>
    intro hj y hy; have hj' : j ≤ F.top := by omega
    have hjn : j < F.top := by omega
    set X := chartField R U j with hX
    set P : ℝ → ℍ[ℝ] := fun τ => gaugedPathAverage (gaugeAtLevel R U ξ j τ) X (R j) y with hP
    have hP0 : P 0 = relativePathAverage X (R j) y := by
      simp [hP, gaugedPathAverage, relativePathAverage, gaugeAtLevel_zero]
    have hne0 : P 0 ≠ 0 := by rw [hP0]; exact (hreg j hjn).1 y hy
    have hg (h) (hh : h ∈ centredCube F.blockSide) :=
      ih hj' _ (LocalQuarticNorms.refineSite_add_mem_sitesOfCells hodd hj hy hh)
    have haP : AnalyticAt ℝ P 0 := by
      simp only [hP, gaugedPathAverage]
      refine analyticAt_const.fun_smul (Finset.analyticAt_fun_sum _ fun h hh =>
        Finset.analyticAt_fun_sum _ fun π _ => ?_)
      exact analyticAt_mul_unit (analyticAt_mul_unit analyticAt_const
        (analyticAt_inv_unit (hg h hh).1)) analyticAt_const
    set M : ℍ[ℝ] := (1 / (24 * (F.blockSide : ℝ) ^ 4)) • ∑ h ∈ centredCube F.blockSide,
      ∑ π : Equiv.Perm (Fin 4), ((pathHolonomy X (refineSite y) (axisPath h π) : UnitQuaternion) : ℍ[ℝ]) *
          gaugeGeneratorAtLevel R U ξ j (refineSite y + siteOfCoords j h) *
          (((pathHolonomy (R j) (refineSite y) (axisPath h π))⁻¹ : UnitQuaternion) : ℍ[ℝ]) with hM
    have hdP : HasDerivAt P (-M) 0 := by
      simp only [hP, gaugedPathAverage, hM, ← smul_neg, ← Finset.sum_neg_distrib]
      apply HasDerivAt.fun_const_smul
      refine HasDerivAt.fun_sum fun h hh => HasDerivAt.fun_sum fun π _ => ?_
      have d' := GaugedCriticality.hasDerivAt_quaternion_star (hg h hh).2
      rw [star_eq_neg_of_re_eq_zero (GeneratorMeans.re_gaugeGeneratorAtLevel _ _ _ _ _)] at d'
      simp only [Submonoid.coe_mul, coe_unitQuaternion_inv]
      rw [← neg_mul, ← mul_neg]; exact (d'.const_mul _).mul_const _
    have hc := GaugedCriticality.hasDerivAt_polarUnit_inv_mul hdP hne0
    have hev : (fun τ => ((gaugeAtLevel R U ξ (j + 1) τ y : UnitQuaternion) : ℍ[ℝ])) =ᶠ[nhds 0]
        fun τ => (((polarUnit (P τ))⁻¹ * polarUnit (P 0) : UnitQuaternion) : ℍ[ℝ]) := by
      filter_upwards [hdP.continuousAt.eventually_ne hne0] with τ hτ
      have e1 : balancingGauge (gaugeTransform (gaugeAtLevel R U ξ j τ) X) (R j) y =
          (polarUnit (P τ))⁻¹ * (gaugeAtLevel R U ξ j τ (refineSite y))⁻¹ := by
        unfold balancingGauge
        rw [relativePathAverage_gaugeTransform, polarUnit_mul (coe_unitQuaternion_ne_zero _) hτ, BlockLines.polarUnit_coe,
          mul_inv_rev]
      have e2 : (balancingGauge X (R j) y)⁻¹ = polarUnit (P 0) := by rw [balancingGauge, inv_inv, hP0]
      simp only [gaugeAtLevel, liftGauge]; rw [e1, e2]; simp [mul_assoc]
    have ha : AnalyticAt ℝ (fun τ => (((polarUnit (P τ))⁻¹ * polarUnit (P 0) : UnitQuaternion) : ℍ[ℝ])) 0 :=
      analyticAt_mul_unit (analyticAt_inv_unit (RunningCouplingSlope.analyticAt_normalize haP hne0)) analyticAt_const
    refine ⟨ha.congr hev.symm, ?_⟩; have := hc.congr_of_eventuallyEq hev
    suffices hval : ‖P 0‖⁻¹ • pureComponent ((((polarUnit (P 0))⁻¹ : UnitQuaternion) : ℍ[ℝ]) * (- -M)) =
        gaugeGeneratorAtLevel R U ξ (j + 1) y by rwa [hval] at this
    simp only [gaugeGeneratorAtLevel, neg_neg]; rw [hP0]; rfl
-- Along
variable {S : Finset F.Cell} (R : F.FieldChain) (U : ChainChart F) (ξ : F.Site 0 → imaginaryQuaternions)
theorem bottomBondElement_zero (x : F.Site 0) (i : Fin 4) :
    bottomBondElement R U ξ 0 x i = expUnit (U.fine x i) := by simp [bottomBondElement, gaugeAtLevel_zero]
theorem hasDerivAt_bottomBondElement (b : F.Site 0 × Fin 4) : HasDerivAt
    (fun τ => ((bottomBondElement R U ξ τ b.1 b.2 : UnitQuaternion) : ℍ[ℝ])) ((ξ b.1 : ℍ[ℝ]) *
    ((expUnit (U.fine b.1 b.2) : UnitQuaternion) : ℍ[ℝ]) - ((expUnit (U.fine b.1 b.2) : UnitQuaternion) : ℍ[ℝ]) *
    adjointAction (R 0 b.1 b.2) (ξ (b.1 + unitStep 0 b.2))) 0 := by
  have d₁ := GaugedCriticality.hasDerivAt_expUnit_smul (ξ b.1)
  have d₂ := GaugedCriticality.hasDerivAt_quaternion_star
    (GaugedCriticality.hasDerivAt_expUnit_smul (ξ (b.1 + unitStep 0 b.2)))
  rw [star_coe_imaginary] at d₂
  let E := (expUnit (U.fine b.1 b.2) : ℍ[ℝ]); let r := (R 0 b.1 b.2 : ℍ[ℝ])
  have rr : r * star r = 1 := mul_star_self_of_norm_eq_one (norm_coe_unitQuaternion _)
  simp only [bottomBondElement, gaugeAtLevel, Submonoid.coe_mul, coe_unitQuaternion_inv]
  refine ((((d₁.mul_const E).mul_const r).mul d₂).mul_const (star r)).congr_deriv ?_
  simp only [zero_smul, expUnit_at_zero, Submonoid.coe_one, star_one, mul_one, one_mul,
    add_mul, mul_neg, neg_mul, sub_eq_add_neg, mul_assoc, rr, adjointAction, coe_unitQuaternion_inv]
  rfl
theorem wilsonAction_gaugeTransform (γ : F.Site 0 → UnitQuaternion) (X : F.GaugeField 0) :
    wilsonAction S (gaugeTransform γ X) = wilsonAction S X := by
  exact Finset.sum_congr rfl fun p _ => by rw [ColdInduction.re_plaquette_gauge]
theorem chartAction_gaugedChart (hodd : Odd F.blockSide) (a : ℝ) (S : Finset F.Cell)
    (W : F.GaugeField F.top) (τ : ℝ) : chartAction a S R (gaugedChart R U ξ S τ) W =
      chartAction a S R U (gaugeTransform (fun x => (gaugeAtLevel R U ξ F.top τ x)⁻¹) W) := by
  let Γ : F.SiteGauge := fun j => gaugeAtLevel R U ξ j τ
  let W' := gaugeTransform (fun x => (Γ F.top x)⁻¹) W
  have hab := GaugedCriticality.chartField_chartOf (S := S) hodd R U (fieldsAlongGauge R U ξ τ)
  refine Eq.trans ?_ (GaugedCriticality.gaugedChainAction_gaugeTransform (S := S) a (chartChain R U W') (chartGauge R U) Γ)
  refine GaugedCriticality.gaugedChainAction_congr hodd a (fun j hj => ?_) (fun j hj y hy => ?_)
  · unfold gaugedChainFields; rcases hj.eq_or_lt with h | h
    · subst j; rw [chartChain_top, chartChain_top]
      intro x i _ _; simp [W', gaugeTransform, mul_assoc]
    · rw [chartChain_of_lt _ _ _ h, chartChain_of_lt _ _ _ h]; exact hab j h
  · change balancingGauge (chartField R (gaugedChart R U ξ S τ) j) (R j) y = gaugedLink (chartGauge R U) Γ j y
    rw [gaugedChart, balancingGauge_congr hodd hj (gaugeAgree_self S (R j)) (hab j hj) hy]
    simp only [gaugedLink, Γ, gaugeAtLevel, chartGauge, liftGauge, fieldsAlongGauge, gaugedChainFields,
      inv_mul_cancel_right, mul_inv_cancel_right]

theorem hasDerivAt_chartAction_gaugedChart (hodd : Odd F.blockSide) (hreg : ChartIsRegular S R U)
    (a : ℝ) (W : F.GaugeField F.top) (htop : ∀ y ∈ S, gaugeGeneratorAtLevel R U ξ F.top y = 0) :
    HasDerivAt (fun τ => chartAction a S R (gaugedChart R U ξ S τ) W) 0 0 := by
  let V := fun τ => gaugeTransform (fun x => (gaugeAtLevel R U ξ F.top τ x)⁻¹) W
  have hv (c) (hc : c ∈ innerBonds S F.top) :
      HasDerivAt (fun τ => (((V τ c.1 c.2)⁻¹ : UnitQuaternion) : ℍ[ℝ])) 0 0 := by
    have h (x) (hx : x ∈ sitesOfCells S F.top) := (gaugeAtLevel_curve hodd R U ξ hreg F.top le_rfl x hx).2
    have d1 := h _ (innerBonds_ends hc).1
    have d2 := h _ (innerBonds_ends hc).2
    rw [htop _ (mem_sitesOfCells_top.1 (innerBonds_ends hc).1)] at d1
    rw [htop _ (mem_sitesOfCells_top.1 (innerBonds_ends hc).2)] at d2
    have d := GaugedCriticality.hasDerivAt_quaternion_star
      (((GaugedCriticality.hasDerivAt_quaternion_star d1).mul_const (W c.1 c.2 : ℍ[ℝ])).mul d2)
    simpa only [V, gaugeTransform, inv_inv, coe_unitQuaternion_inv, Submonoid.coe_mul, Pi.mul_apply,
      star_zero, zero_mul, mul_zero, zero_add] using d
  have hterm (j) (hj : j ∈ Finset.range F.top) (c) (hc : c ∈ innerBonds S (j + 1)) : HasDerivAt (fun τ =>
    gaugedBlockFit (chartChain R U (V τ) j) (chartGauge R U (j + 1)) (chartChain R U (V τ) (j + 1)) c) 0 0 := by
    simp only [chartChain_of_lt _ _ _ (Finset.mem_range.1 hj)]
    by_cases h' : j + 1 < F.top
    · simp only [chartChain_of_lt _ _ _ h']; exact hasDerivAt_const _ _
    · obtain rfl : j = F.depth := by
        have h := Finset.mem_range.mp hj; unfold BlockFrame.top at h h'; omega
      let Q := gaugedContourAverage (chartField R U F.depth) (chartGauge R U F.top) c
      have d := (hasDerivAt_const (0 : ℝ) ‖Q‖).sub (reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hv c hc).const_mul Q))
      simp only [chartChain_top]; exact d.congr_deriv (by simp)
  simp_rw [chartAction_gaugedChart R U ξ hodd]
  simp only [chartAction, gaugedChainAction, chartChain_of_lt _ _ _ (Nat.succ_pos _ : 0 < F.top)]
  simpa only [Finset.sum_const_zero, mul_zero] using
    ((HasDerivAt.fun_sum fun j hj => HasDerivAt.fun_sum (hterm j hj)).const_mul a).const_add
      (wilsonAction S (chartField R U 0))
end YangMills.Construction.GaugeMotions
end
