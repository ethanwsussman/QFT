import YangMills.Polymers.Chains.RestrictedAction
import YangMills.Polymers.Chains.CompositeMeanOfTheGeneratorsProof
import YangMills.Minimizers.Chains.LogarithmNearOne
open scoped Quaternion Classical
noncomputable section

namespace YangMills.Construction.GaugeMotions
open BlockAverages LatticePaths
variable {F : BlockFrame} {j : ℕ}
theorem _root_.YangMills.Construction.RunningCouplingSlope.IsAnalyticFieldFamily.analyticAt_path
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → F.GaugeField j} {e : E}
    (h : RunningCouplingSlope.IsAnalyticFieldFamily φ e)
    (l : List PathStep) : ∀ x, AnalyticAt ℝ (fun y => ((pathHolonomy (φ y) x l : UnitQuaternion) : ℍ[ℝ])) e := by
  intro x; refine RotatedTopAction.analyticAt_pathHolonomy_of_bonds (X := φ) ?_
  induction l generalizing x with
  | nil => trivial
  | cons st r ih => exact ⟨h _ _, ih _⟩
theorem pathHolonomy_gaugeTransform_of_base (γ : F.Site j → UnitQuaternion) (X : F.GaugeField j)
    (x0 : F.Site j) (l : List PathStep) : pathHolonomy (gaugeTransform γ X) x0 l =
      γ x0 * pathHolonomy X x0 l * (γ (x0 + siteOfCoords j (endpoint 0 l)))⁻¹ := by
  rw [GaugeFixing.pathHolonomy_gaugeTransform, ChartOverTop.siteOfCoords_endpoint,
    GaugeFixing.siteOfCoords_zero, zero_add]
def gaugedPathAverage (γ : F.Site j → UnitQuaternion) (X R : F.GaugeField j) (y : F.Site (j + 1)) : ℍ[ℝ] :=
  (1 / (24 * (F.blockSide : ℝ) ^ 4)) • ∑ h ∈ centredCube F.blockSide, ∑ π : Equiv.Perm (Fin 4),
    ((pathHolonomy X (refineSite y) (axisPath h π) * (γ (refineSite y + siteOfCoords j h))⁻¹ *
      (pathHolonomy R (refineSite y) (axisPath h π))⁻¹ : UnitQuaternion) : ℍ[ℝ])
theorem relativePathAverage_gaugeTransform (γ : F.Site j → UnitQuaternion) (X R : F.GaugeField j) (y : F.Site (j + 1)) :
    relativePathAverage (gaugeTransform γ X) R y = (γ (refineSite y) : ℍ[ℝ]) * gaugedPathAverage γ X R y := by
  unfold relativePathAverage gaugedPathAverage; rw [mul_smul_comm, Finset.mul_sum]
  apply congrArg (fun z : ℍ[ℝ] => (1 / (24 * (F.blockSide : ℝ) ^ 4)) • z)
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ => ?_
  simp only [pathHolonomy_gaugeTransform_of_base, (axisPath_spec h π).2, Submonoid.coe_mul, mul_assoc]
end YangMills.Construction.GaugeMotions

namespace YangMills.Construction.GaugedCriticality
open YangMills.Construction.BlockAverages YangMills.Construction.BlockAverages.ChartCoordinates YangMills.Construction.LatticePaths
variable {F : BlockFrame} {S : Finset F.Cell}
theorem gaugedChainAction_congr (hodd : Odd F.blockSide) (a : ℝ) {X X' : F.FieldChain} {k k' : F.SiteGauge}
    (hX : ∀ j, j ≤ F.top → GaugeAgreeOnBonds S j (X j) (X' j)) (hk : ∀ j, j < F.top → ∀ y ∈ sitesOfCells S
    (j + 1), k (j + 1) y = k' (j + 1) y) : gaugedChainAction a S X k = gaugedChainAction a S X' k' := by
  unfold gaugedChainAction; rw [wilsonAction_congr (hX 0 (Nat.zero_le _))]
  refine congrArg (fun r => _ + a * r) (Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun c hc => ?_)
  have hjn : j < F.top := Finset.mem_range.1 hj
  unfold gaugedBlockFit gaugedContourAverage
  rw [contourAverage_congr hodd hjn (hX j hjn.le) hc, hk j hjn _ (innerBonds_ends hc).1,
    hk j hjn _ (innerBonds_ends hc).2, hX (j + 1) hjn c.1 c.2 (innerBonds_ends hc).1 (innerBonds_ends hc).2]
-- Gauge Invariance
theorem re_conj_unit (A : UnitQuaternion) (q : ℍ[ℝ]) :
    ((A : ℍ[ℝ]) * q * ((A⁻¹ : UnitQuaternion) : ℍ[ℝ])).re = q.re := by
  rw [GaugedChains.quaternion_re_mul_comm, ← mul_assoc, GaugeFixing.coe_inv_mul_coe, one_mul]
def gaugedLinks (k Γ : F.SiteGauge) : F.SiteGauge
  | 0 => k 0
  | j + 1 => gaugedLink k Γ j
theorem gaugedChainAction_gaugeTransform (a : ℝ) (X : F.FieldChain) (k Γ : F.SiteGauge) :
    gaugedChainAction a S (gaugedChainFields X Γ) (gaugedLinks k Γ) = gaugedChainAction a S X k := by
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => by rw [gaugedChainFields, ColdInduction.re_plaquette_gauge])
    (congrArg (a * ·) (Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun b _ =>
      ColdInduction.gaugedBlockFit_gaugeTransform (Finset.mem_range.mp hj) (Γ j) (Γ (j+1)) (X j) (k (j+1)) (X (j+1)) b))
-- Logarithm
open LumpContours (minimalLog)
def logRadius : ℝ := min Real.pi (min QuaternionLog.rightRadius (QuaternionLog.leftRadius / 2))
theorem logRadius_pos : 0 < logRadius :=
  lt_min Real.pi_pos (lt_min QuaternionLog.qlogRadii_spec.right_pos (half_pos QuaternionLog.qlogRadii_spec.left_pos))
def imaginaryPartCLM : ℍ[ℝ] →L[ℝ] imaginaryQuaternions := LinearMap.toContinuousLinearMap
    { toFun := fun q => ⟨pureComponent q, by show (pureComponent q).re = 0; simp [pureComponent]⟩
      map_add' := fun a b => Subtype.ext (pureComponent_add a b)
      map_smul' := fun r a => Subtype.ext (pureComponent_smul r a) }
theorem hasDerivAt_minimalLog {g : ℝ → UnitQuaternion} {dg : ℍ[ℝ]} (hd : HasDerivAt
    (fun τ => ((g τ : UnitQuaternion) : ℍ[ℝ])) dg 0) (h0 : ‖((g 0 : UnitQuaternion) : ℍ[ℝ]) - 1‖ < logRadius) :
    HasDerivAt (fun τ => minimalLog (g τ)) (imaginaryPartCLM (fderiv ℝ QuaternionLog.qlog (g 0 : ℍ[ℝ]) dg)) 0 := by
  have hev : ∀ᶠ τ in nhds (0 : ℝ), ‖((g τ : UnitQuaternion) : ℍ[ℝ]) - 1‖ < logRadius := by
    exact (show ContinuousAt (fun τ => ‖((g τ : UnitQuaternion) : ℍ[ℝ]) - 1‖) 0 from
      (hd.continuousAt.sub continuousAt_const).norm).eventually_lt continuousAt_const h0
  have e : (fun τ => minimalLog (g τ)) =ᶠ[nhds 0]
      fun τ => imaginaryPartCLM (QuaternionLog.qlog ((g τ : UnitQuaternion) : ℍ[ℝ])) := by
    filter_upwards [hev] with τ hτ
    have hn : ‖(minimalLog (g τ) : ℍ[ℝ])‖ < QuaternionLog.leftRadius := by
      linarith [GaugeFixing.norm_minimalLog_le (g τ), (lt_min_iff.mp (lt_min_iff.mp hτ).2).2]
    have h := QuaternionLog.qlogRadii_spec.qlog_exp _ hn
    rw [← GaugeFixing.coe_expUnit, GaugeFixing.expUnit_minimalLog] at h
    rw [h]; exact Subtype.ext (pureComponent_of_re_eq_zero (minimalLog (g τ)).2).symm
  have hq := QuaternionLog.qlogRadii_spec.contDiffAt (g 0 : ℍ[ℝ]) (lt_min_iff.mp (lt_min_iff.mp h0).2).1
  exact (imaginaryPartCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hq.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hd)).congr_of_eventuallyEq e
theorem differentiableAt_minimalLog {g : ℝ → UnitQuaternion} (hd : DifferentiableAt ℝ
    (fun τ => ((g τ : UnitQuaternion) : ℍ[ℝ])) 0) (h0 : ‖((g 0 : UnitQuaternion) : ℍ[ℝ]) - 1‖ < logRadius) :
    DifferentiableAt ℝ (fun τ => minimalLog (g τ)) 0 := (hasDerivAt_minimalLog hd.hasDerivAt h0).differentiableAt
theorem norm_expUnit_sub_one_lt {w : imaginaryQuaternions} (h : ‖(w : ℍ[ℝ])‖ < logRadius) :
    ‖((expUnit w : UnitQuaternion) : ℍ[ℝ]) - 1‖ < logRadius := lt_of_le_of_lt (norm_exp_sub_one_le w.2) h
-- Chart
def balancingLinks (R X : F.FieldChain) : F.SiteGauge
  | 0 => fun _ => 1
  | j + 1 => balancingGauge (X j) (R j)
def chartOf (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) (X : F.FieldChain) : ChainChart F :=
  ⟨fun x i => if (x, i) ∈ innerBonds S 0 then minimalLog (X 0 x i * (R 0 x i)⁻¹) else U.fine x i,
    fun j y i => if j + 1 < F.top ∧ (y, i) ∈ innerBonds S (j + 1) then
      minimalLog (X (j + 1) y i * (polarUnit (gaugedContourAverage (X j) (balancingGauge (X j) (R j)) (y, i)))⁻¹ *
        (referenceDefect R j (y, i))⁻¹)
      else U.coarse j y i⟩
theorem chartField_chartOf (hodd : Odd F.blockSide) (R : F.FieldChain) (U : ChainChart F) (X : F.FieldChain) :
    ∀ j, j < F.top → GaugeAgreeOnBonds S j (chartField R (chartOf S R U X) j) (X j) := fun j => by
  induction j with
  | zero =>
    intro _ x i hx hx'; have hb := mem_innerBonds hx hx'
    simp only [chartField, chartOf, if_pos hb, GaugeFixing.expUnit_minimalLog, inv_mul_cancel_right]
  | succ j ih =>
    intro hj x i hx hx'; have hb := mem_innerBonds hx hx'
    simp only [chartField]
    rw [(gaugedContourAverage_congr hodd (by omega) (gaugeAgree_self S (R j)) (ih (by omega)) hb)]; simp only [chartOf]
    rw [if_pos ⟨hj, hb⟩, GaugeFixing.expUnit_minimalLog]; simp [mul_assoc]
theorem chartAction_chartOf (hodd : Odd F.blockSide) (a : ℝ) (R : F.FieldChain) (U : ChainChart F)
    (X : F.FieldChain) (V : F.GaugeField F.top) (htop : GaugeAgreeOnBonds S F.top (X F.top) V) :
    chartAction a S R (chartOf S R U X) V = gaugedChainAction a S X (balancingLinks R X) := by
  refine gaugedChainAction_congr hodd a (fun j hj x i hx hx' => ?_) (fun j hj y hy => ?_)
  · by_cases h : j < F.top
    · rw [chartChain_of_lt R _ V h]; exact chartField_chartOf hodd R U X j h x i hx hx'
    · obtain rfl : j = F.top := by omega
      rw [chartChain_top R _ V]; exact (htop x i hx hx').symm
  · exact balancingGauge_congr hodd hj (gaugeAgree_self S (R j)) (chartField_chartOf hodd R U X j hj) hy
theorem mul_inv_reference_eq_expUnit_fine (R : F.FieldChain) (U : ChainChart F) {X₀ : F.FieldChain}
    (h0 : GaugeAgreeOnBonds S 0 (X₀ 0) (chartField R U 0)) {b : F.Site 0 × Fin 4} (hb : b ∈ innerBonds S 0) :
    X₀ 0 b.1 b.2 * (R 0 b.1 b.2)⁻¹ = expUnit (U.fine b.1 b.2) := by
  rw [h0 b.1 b.2 (innerBonds_ends hb).1 (innerBonds_ends hb).2]; simp only [chartField, mul_inv_cancel_right]
theorem coarse_ratio_eq_expUnit (hodd : Odd F.blockSide) (R : F.FieldChain) (U : ChainChart F) {X₀ : F.FieldChain}
    {j : ℕ} (hj : j + 1 < F.top) (h0 : ∀ j, j < F.top → GaugeAgreeOnBonds S j (X₀ j) (chartField R U j))
    {c : F.Site (j + 1) × Fin 4} (hc : c ∈ innerBonds S (j + 1)) : X₀ (j + 1) c.1 c.2 *
    (polarUnit (gaugedContourAverage (X₀ j) (balancingGauge (X₀ j) (R j)) c))⁻¹ *
    (referenceDefect R j c)⁻¹ = expUnit (U.coarse j c.1 c.2) := by
  have e := gaugedContourAverage_congr hodd (by omega) (gaugeAgree_self S (R j)) (h0 j (by omega)) hc
  rw [h0 (j + 1) hj c.1 c.2 (innerBonds_ends hc).1 (innerBonds_ends hc).2, e]
  simp only [chartField]; simp [mul_assoc]
theorem chartOf_agreeOn (hodd : Odd F.blockSide) (R : F.FieldChain) (U : ChainChart F) {X₀ : F.FieldChain}
    (h0 : ∀ j, j < F.top → GaugeAgreeOnBonds S j (X₀ j) (chartField R U j))
    (hu : ∀ b ∈ innerBonds S 0, ‖((U.fine b.1 b.2 : imaginaryQuaternions) : ℍ[ℝ])‖ < Real.pi)
    (hmu : ∀ j, j + 1 < F.top → ∀ c ∈ innerBonds S (j + 1),
    ‖((U.coarse j c.1 c.2 : imaginaryQuaternions) : ℍ[ℝ])‖ < Real.pi) : ChartEqOnBonds S (chartOf S R U X₀) U := by
  refine ⟨fun b hb => ?_, fun j hj c hc => ?_⟩
  · have hb' : (b.1, b.2) ∈ innerBonds S 0 := hb; simp only [chartOf]
    rw [if_pos hb', mul_inv_reference_eq_expUnit_fine R U (h0 0 (Nat.succ_pos _)) hb, GaugeFixing.minimalLog_expUnit _ (hu b hb)]
  · have hc' : (c.1, c.2) ∈ innerBonds S (j + 1) := hc
    simp only [chartOf]; rw [if_pos ⟨hj, hc'⟩]
    have := coarse_ratio_eq_expUnit hodd R U hj h0 hc
    simp only [Prod.mk.eta]; rw [this, GaugeFixing.minimalLog_expUnit _ (hmu j hj c hc)]
theorem isChartCurve_chartMove (S : Finset F.Cell) (U A : ChainChart F) : IsChartCurve S (chartMove U A) U A := by
  refine ⟨⟨fun b _ => by simp [chartMove], fun j _ b _ => by simp [chartMove]⟩, fun b _ => ?_, fun j _ b _ => ?_⟩
  · have h := ((hasDerivAt_id (0 : ℝ)).smul_const (A.fine b.1 b.2)).const_add (U.fine b.1 b.2)
    simpa [chartMove] using h
  · have h := ((hasDerivAt_id (0 : ℝ)).smul_const (A.coarse j b.1 b.2)).const_add (U.coarse j b.1 b.2)
    simpa [chartMove] using h
open BlockAverages.RotatedTopAction
theorem exists_isChartCurve_chartOf (hodd : Odd F.blockSide) (R : F.FieldChain) (U : ChainChart F)
    (hreg : ChartIsRegular S R U)
    (hu : ∀ b ∈ innerBonds S 0, ‖((U.fine b.1 b.2 : imaginaryQuaternions) : ℍ[ℝ])‖ < logRadius)
    (hmu : ∀ j, j + 1 < F.top → ∀ c ∈ innerBonds S (j + 1),
      ‖((U.coarse j c.1 c.2 : imaginaryQuaternions) : ℍ[ℝ])‖ < logRadius)
    {X : ℝ → F.FieldChain}
    (hX : ∀ j, j < F.top → AnalyticOnBonds (fun τ => X τ j) 0 (sitesOfCells S j : Set (F.Site j)))
    (h0 : ∀ j, j < F.top → GaugeAgreeOnBonds S j (X 0 j) (chartField R U j)) :
    ∃ A, IsChartCurve S (fun τ => chartOf S R U (X τ)) U A := by
  set C : ℝ → ChainChart F := fun τ => chartOf S R U (X τ) with hC
  have hdu (b) (hb : b ∈ innerBonds S 0) : DifferentiableAt ℝ (fun τ => (C τ).fine b.1 b.2) 0 := by
    simp only [hC, chartOf, Prod.mk.eta, if_pos hb]
    refine differentiableAt_minimalLog (analyticAt_mul_unit
      (hX 0 (Nat.succ_pos _) _ _ (innerBonds_ends hb).1 (innerBonds_ends hb).2) analyticAt_const).differentiableAt ?_
    rw [mul_inv_reference_eq_expUnit_fine R U (h0 0 (Nat.succ_pos _)) hb]
    exact norm_expUnit_sub_one_lt (hu b hb)
  have hdmu (j) (hj : j + 1 < F.top) (c) (hc : c ∈ innerBonds S (j + 1)) :
      DifferentiableAt ℝ (fun τ => (C τ).coarse j c.1 c.2) 0 := by
    simp only [hC, chartOf, Prod.mk.eta, if_pos (And.intro hj hc)]
    have hj' : j < F.top := by omega
    have hrel (x) (hx : x ∈ sitesOfCells S (j + 1)) : relativePathAverage (X 0 j) (R j) x ≠ 0 := by
      rw [relativePathAverage_congr hodd hj' (gaugeAgree_self S (R j)) (h0 j hj') hx]; exact (hreg j hj').1 x hx
    have l3 : gaugedContourAverage (X 0 j) (balancingGauge (X 0 j) (R j)) c ≠ 0 := by
      rw [gaugedContourAverage_congr hodd hj' (gaugeAgree_self S (R j)) (h0 j hj') hc]; exact (hreg j hj').2 _ hc
    have hfr := analyticAt_gaugedContourAverage hodd hj' (R j) (hX j hj') hc
      (hrel _ (innerBonds_ends hc).1) (hrel _ (innerBonds_ends hc).2)
    refine differentiableAt_minimalLog (analyticAt_mul_unit (analyticAt_mul_unit
      (hX (j + 1) hj _ _ (innerBonds_ends hc).1 (innerBonds_ends hc).2)
      (analyticAt_inv_unit (RunningCouplingSlope.analyticAt_normalize hfr l3))) analyticAt_const).differentiableAt ?_
    simpa only [coarse_ratio_eq_expUnit hodd R U hj h0 hc] using norm_expUnit_sub_one_lt (hmu j hj c hc)
  set A : ChainChart F := ⟨fun x i => deriv (fun τ => (C τ).fine x i) 0,
    fun j y i => deriv (fun τ => (C τ).coarse j y i) 0⟩ with hA
  exact ⟨A, ⟨chartOf_agreeOn hodd R U h0 (fun b hb => (hu b hb).trans_le (min_le_left _ _))
      (fun j hj c hc => (hmu j hj c hc).trans_le (min_le_left _ _)),
      fun b hb => (hdu b hb).hasDerivAt, fun j hj c hc => (hdmu j hj c hc).hasDerivAt⟩⟩
-- Algebra
theorem hasDerivAt_quaternion_star {f : ℝ → ℍ[ℝ]} {f' : ℍ[ℝ]} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun τ => star (f τ)) (star f') x := ChartCoordinates.starCLM.hasFDerivAt.comp_hasDerivAt x h
theorem hasDerivAt_polarUnit_inv_mul {Q : ℝ → ℍ[ℝ]} {p : ℍ[ℝ]} (hQ : HasDerivAt Q p 0) (h0 : Q 0 ≠ 0) :
    HasDerivAt (fun τ => (((polarUnit (Q τ))⁻¹ * polarUnit (Q 0) : UnitQuaternion) : ℍ[ℝ]))
      (‖Q 0‖⁻¹ • pureComponent ((((polarUnit (Q 0))⁻¹ : UnitQuaternion) : ℍ[ℝ]) * (-p))) 0 := by
  have hN := (hQ.differentiableAt.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)
  have hv := hN.hasDerivAt.smul (hasDerivAt_quaternion_star hQ)
  have hcurve : HasDerivAt (fun τ => (((polarUnit (Q τ))⁻¹ : UnitQuaternion) : ℍ[ℝ]))
      (‖Q 0‖⁻¹ • star p + deriv (fun τ => ‖Q τ‖⁻¹) 0 • star (Q 0)) 0 := hv.congr_of_eventuallyEq (by
    filter_upwards [hQ.continuousAt.eventually_ne h0] with τ hτ
    rw [coe_unitQuaternion_inv, coe_polarUnit hτ, quaternion_star_real_smul]
    rfl)
  refine (hcurve.mul_const (polarUnit (Q 0) : ℍ[ℝ])).congr_deriv ?_
  have hn := hcurve.norm_sq; simp only [norm_coe_unitQuaternion, one_pow] at hn
  have ht := hn.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  rw [real_inner_comm, Quaternion.inner_def, coe_unitQuaternion_inv, star_star] at ht
  replace ht := (mul_eq_zero.mp ht).resolve_left two_ne_zero
  rw [← pureComponent_of_re_eq_zero ht, add_mul, pureComponent_add, smul_mul_assoc, smul_mul_assoc,
    pureComponent_smul, pureComponent_smul]
  have hz : pureComponent (star (Q 0) * ((polarUnit (Q 0) : UnitQuaternion) : ℍ[ℝ])) = 0 := by
    rw [coe_polarUnit h0, mul_smul_comm, pureComponent_smul, Quaternion.star_mul_self, pureComponent_coe, smul_zero]
  rw [hz, smul_zero, add_zero, show star p * (polarUnit (Q 0) : ℍ[ℝ]) =
    star ((((polarUnit (Q 0))⁻¹ : UnitQuaternion) : ℍ[ℝ]) * p) by
      rw [star_mul, coe_unitQuaternion_inv, star_star], pureComponent_star, mul_neg]
  exact congrArg (‖Q 0‖⁻¹ • ·) (pureComponentHom.map_neg _).symm
theorem hasDerivAt_expUnit_smul (ζ : imaginaryQuaternions) :
    HasDerivAt (fun τ : ℝ => ((expUnit (τ • ζ) : UnitQuaternion) : ℍ[ℝ])) (ζ : ℍ[ℝ]) 0 := by
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using! hasDerivAt_exp_smul_const (𝕂 := ℝ) (ζ : ℍ[ℝ]) (0 : ℝ)
-- Blocks
theorem eq_zero_of_refineSite_add (hodd : Odd F.blockSide) {j : ℕ} (hj : j < F.top) {y y' : F.Site (j + 1)}
    {h : LatticeFractionalIntegration.Lattice4}
    (hh : h ∈ centredCube F.blockSide) (he : refineSite y + siteOfCoords j h = refineSite y') : h = 0 := by
  exact (centeredSite_injective hodd.pos (period_eq_succ_mul j hj) (y := y) (y' := y') hh
    (GaugeFixing.zero_mem_centredCube hodd) (by rw [siteOfCoords_zero, add_zero]; exact he)).2
theorem relativePathAverage_gaugeTransform (hodd : Odd F.blockSide) {j : ℕ} {γ : F.Site j → UnitQuaternion}
    (X R : F.GaugeField j) (y : F.Site (j + 1))
    (hγ : ∀ h ∈ centredCube F.blockSide, h ≠ 0 → γ (refineSite y + siteOfCoords j h) = 1) :
    relativePathAverage (gaugeTransform γ X) R y = (γ (refineSite y) : ℍ[ℝ]) * (relativePathAverage X R y +
        ((F.blockSide : ℝ) ^ 4)⁻¹ • ((((γ (refineSite y))⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1)) := by
  set E : ℍ[ℝ] := (((γ (refineSite y))⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1 with hE
  rw [GaugeMotions.relativePathAverage_gaugeTransform]
  refine congrArg ((γ (refineSite y) : ℍ[ℝ]) * ·) ?_
  have hterm (h) (hh : h ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) :
      ((pathHolonomy X (refineSite y) (axisPath h π) * (γ (refineSite y + siteOfCoords j h))⁻¹ *
        (pathHolonomy R (refineSite y) (axisPath h π))⁻¹ : UnitQuaternion) : ℍ[ℝ]) =
      ((pathHolonomy X (refineSite y) (axisPath h π) *
        (pathHolonomy R (refineSite y) (axisPath h π))⁻¹ : UnitQuaternion) : ℍ[ℝ]) +
          if h = 0 then E else 0 := by
    by_cases h0 : h = 0
    · subst h; simp [GaugeFixing.axisPath_zero, pathHolonomy, siteOfCoords_zero, hE]
    · simp [hγ h hh h0, h0]
  have hs : NearBlockMean.cubePermMean F.blockSide (fun h _ => if h = 0 then E else 0) =
      ((F.blockSide : ℝ) ^ 4)⁻¹ • E := by
    rw [NearBlockMean.mean_of_offset, Finset.sum_ite_eq' _ 0 (fun _ => E)]
    simp [GaugeFixing.zero_mem_centredCube hodd, one_div]
  unfold GaugeMotions.gaugedPathAverage
  rw [Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun π _ => hterm h hh π]
  simp only [Finset.sum_add_distrib]
  rw [smul_add, ← hs] <;> rfl
structure CriticalSetting (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F)
    (V : F.GaugeField F.top) : Prop where
  odd : Odd F.blockSide
  regular : ChartIsRegular S R U
  critical : ∀ A, IsStationaryAlong a S R V U A
  fine_lt : ∀ b ∈ innerBonds S 0, ‖((U.fine b.1 b.2 : imaginaryQuaternions) : ℍ[ℝ])‖ < logRadius
  coarse_lt : ∀ j, j + 1 < F.top → ∀ c ∈ innerBonds S (j + 1),
    ‖((U.coarse j c.1 c.2 : imaginaryQuaternions) : ℍ[ℝ])‖ < logRadius
  re_pos : ∀ j, j < F.top → ∀ y ∈ sitesOfCells S (j + 1), 0 < (relativePathAverage (chartField R U j) (R j) y).re
/-- Solve the gauge equation at one centre. Its contribution to the average is
`a • (g⁻¹ - 1)`. The desired ray meets the sphere of radius `a` transversely
because the initial average has positive real part. -/
private theorem exists_centre_rotation {a : ℝ} (ha : 0 < a) {Q : ℝ → ℍ[ℝ]} {T : ℝ → UnitQuaternion}
    (hQ : AnalyticAt ℝ Q 0) (hT : AnalyticAt ℝ (fun u => (T u : ℍ[ℝ])) 0)
    (hre : 0 < (Q 0).re) (hT0 : T 0 = polarUnit (Q 0)) :
    ∃ γ : ℝ → UnitQuaternion, γ 0 = 1 ∧ AnalyticAt ℝ (fun u => (γ u : ℍ[ℝ])) 0 ∧
      ∀ᶠ u in nhds (0 : ℝ), let A := Q u + a • ((((γ u)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1)
                            A ≠ 0 ∧ polarUnit A = T u := by
  let X := fun u => Q u - a • (1 : ℍ[ℝ])
  let B := fun u => inner ℝ (T u : ℍ[ℝ]) (X u)
  let D := fun u => (B u)^2 + a^2 - ‖X u‖^2
  let n := ‖Q 0‖; let v := n - B 0
  have hq : Q 0 ≠ 0 := fun h => hre.ne' (by rw [h]; rfl)
  have hn : n • (T 0 : ℍ[ℝ]) - X 0 = a • (1 : ℍ[ℝ]) := by
    rw [hT0, show n • ((polarUnit (Q 0) : UnitQuaternion) : ℍ[ℝ]) = Q 0 from ChartFits.norm_smul_polarUnit _]
    exact sub_sub_cancel _ _
  have hv : 0 < v := by
    have h := congrArg (inner ℝ (T 0 : ℍ[ℝ])) hn
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_coe_unitQuaternion,
      one_pow, mul_one, real_inner_smul_right, Quaternion.inner_def _ 1, star_one, mul_one] at h
    change v = a * (T 0 : ℍ[ℝ]).re at h
    rw [h, hT0, coe_polarUnit hq]; exact mul_pos ha (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hq)) hre)
  have hdist (u r : ℝ) : ‖r • (T u : ℍ[ℝ]) - X u‖^2 = (r - B u)^2 + a^2 - D u := by
    rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, norm_coe_unitQuaternion, mul_one, Real.norm_eq_abs, sq_abs]
    unfold D B; ring
  have hD0 : D 0 = v^2 := by
    have h := hdist 0 n; rw [hn, norm_smul, norm_one, mul_one, Real.norm_eq_abs, sq_abs] at h
    unfold v; linarith
  let r := fun u => B u + Real.sqrt (D u)
  have hX : AnalyticAt ℝ X 0 := hQ.sub analyticAt_const
  have hB : AnalyticAt ℝ B 0 :=
    RunningCouplingSlope.analyticAt_quat_re (hT.mul (RunningCouplingSlope.analyticAt_quat_star hX))
  have hSq : AnalyticAt ℝ (fun u => ‖X u‖^2) 0 := by
    simpa only [Pi.mul_apply, Quaternion.self_mul_star, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self, sq]
      using RunningCouplingSlope.analyticAt_quat_re (hX.mul (RunningCouplingSlope.analyticAt_quat_star hX))
  have hD : AnalyticAt ℝ D 0 := ((hB.pow 2).add analyticAt_const).sub hSq
  have hpos : 0 < D 0 := hD0.symm ▸ sq_pos_of_pos hv
  have hr : AnalyticAt ℝ r 0 := by
    have hs : AnalyticAt ℝ (fun u => Real.exp (Real.log (D u) * (1 / 2))) 0 :=
      ((hD.log hpos).mul analyticAt_const).rexp'
    refine (hB.add hs).congr ?_
    filter_upwards [hD.continuousAt.eventually (lt_mem_nhds hpos)] with u hu
    simp only [Pi.add_apply, r, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hu]
  have hr0 : r 0 = n := by simp only [r, hD0, Real.sqrt_sq hv.le, v]; ring
  let P := fun u => r u • (T u : ℍ[ℝ]) - X u
  have hp0 : P 0 = a • (1 : ℍ[ℝ]) := by unfold P; rw [hr0, hn]
  have hp : P 0 ≠ 0 := by rw [hp0]; exact smul_ne_zero ha.ne' one_ne_zero
  have hpolar {c : ℝ} (hc : 0 < c) (g : UnitQuaternion) : polarUnit (c • (g : ℍ[ℝ])) = g := by
    apply Subtype.ext
    rw [coe_polarUnit (smul_ne_zero hc.ne' (coe_unitQuaternion_ne_zero _)), norm_smul,
      norm_coe_unitQuaternion, mul_one, Real.norm_eq_abs, abs_of_pos hc, inv_smul_smul₀ hc.ne']
  refine ⟨fun u => (polarUnit (P u))⁻¹, ?_,
    analyticAt_inv_unit (RunningCouplingSlope.analyticAt_normalize ((hr.smul hT).sub hX) hp), ?_⟩
  · change (polarUnit (P 0))⁻¹ = 1; rw [hp0, show polarUnit (a • (1 : ℍ[ℝ])) = 1 from hpolar ha 1, inv_one]
  filter_upwards [hr.continuousAt.eventually (lt_mem_nhds (show 0 < r 0 by rw [hr0]; exact norm_pos_iff.mpr hq)),
    hD.continuousAt.eventually (lt_mem_nhds hpos)] with u hu hd
  have hnorm : ‖P u‖ = a := by
    have h : (r u - B u)^2 = D u := by
      rw [show r u - B u = Real.sqrt (D u) from add_sub_cancel_left _ _, Real.sq_sqrt hd.le]
    have he := hdist u (r u); change ‖P u‖^2 = _ at he
    rw [h] at he; nlinarith [norm_nonneg (P u)]
  have he : a • ((polarUnit (P u) : UnitQuaternion) : ℍ[ℝ]) = P u := hnorm ▸ ChartFits.norm_smul_polarUnit (P u)
  dsimp only
  rw [inv_inv, smul_sub, he, show Q u + (P u - a • (1 : ℍ[ℝ])) = r u • (T u : ℍ[ℝ]) by
    unfold P X; abel]
  exact ⟨smul_ne_zero hu.ne' (coe_unitQuaternion_ne_zero _), hpolar hu _⟩

section Recentring
variable {a : ℝ} {R : F.FieldChain} {U : ChainChart F} {V : F.GaugeField F.top}

private theorem exists_lower_gauge (st : CriticalSetting a S R U V) {j : ℕ} (hj : j < F.top)
    (Y : ℝ → F.GaugeField j) (hy : Y 0 = chartField R U j)
    (hd : AnalyticOnBonds Y 0 (sitesOfCells S j : Set (F.Site j))) (γ : ℝ → F.Site (j + 1) → UnitQuaternion)
    (hg0 : ∀ y, γ 0 y = 1) (hgd : ∀ y, AnalyticAt ℝ (fun u => (γ u y : ℍ[ℝ])) 0) :
    ∃ g : ℝ → F.Site j → UnitQuaternion, (∀ x, g 0 x = 1) ∧ (∀ x, AnalyticAt ℝ (fun u => (g u x : ℍ[ℝ])) 0) ∧
      ∀ y ∈ sitesOfCells S (j + 1), ∀ᶠ u in nhds (0 : ℝ), balancingGauge (gaugeTransform (g u) (Y u)) (R j) y =
          γ u y * chartGauge R U (j + 1) y * (g u (refineSite y))⁻¹ := by
  let c := ((F.blockSide : ℝ)^4)⁻¹
  have hc : 0 < c := by unfold c; positivity [st.odd.pos]
  let Q := fun y u => relativePathAverage (Y u) (R j) y
  let T := fun y u => (γ u y * chartGauge R U (j + 1) y)⁻¹
  have solve (y : F.Site (j + 1)) : ∃ f : ℝ → UnitQuaternion, f 0 = 1 ∧ AnalyticAt ℝ (fun u => (f u : ℍ[ℝ])) 0 ∧
      (y ∈ sitesOfCells S (j + 1) → ∀ᶠ u in nhds (0 : ℝ),
        let A := Q y u + c • ((((f u)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1)
        A ≠ 0 ∧ polarUnit A = T y u) := by
    by_cases h : y ∈ sitesOfCells S (j + 1)
    · have hdq := analyticAt_relativePathAverage st.odd hj (R j) hd h
      have hdt : AnalyticAt ℝ (fun u => (T y u : ℍ[ℝ])) 0 :=
        analyticAt_inv_unit (analyticAt_mul_unit (hgd y) analyticAt_const)
      have hq : 0 < (Q y 0).re := by unfold Q; rw [hy]; exact st.re_pos j hj y h
      have ht : T y 0 = polarUnit (Q y 0) := by simp [T, Q, hg0, chartGauge, hy, balancingGauge]
      obtain ⟨f, h0, hf, he⟩ := exists_centre_rotation hc hdq hdt hq ht; exact ⟨f, h0, hf, fun _ => he⟩
    · exact ⟨fun _ => 1, rfl, analyticAt_const, fun h' => (h h').elim⟩
  choose f hf0 hfd he using solve
  let g := fun u => Function.extend (refineSite (F := F) (j := j)) (fun y => f y u) (fun _ => 1)
  have hg (u y) : g u (refineSite y) = f y u :=
    (GaugeCovariance.refineSite_injective j hj st.odd.pos).extend_apply _ _ y
  have off (x : F.Site j) (h : ¬ ∃ y, refineSite y = x) (u) : g u x = 1 := Function.extend_apply' _ _ _ h
  have hgd' (x) : g 0 x = 1 ∧ AnalyticAt ℝ (fun u => (g u x : ℍ[ℝ])) 0 := by
    by_cases h : ∃ y, refineSite y = x
    · obtain ⟨y, rfl⟩ := h
      simp only [hg, hf0]; exact ⟨trivial, hfd y⟩
    · simp only [off x h]; exact ⟨trivial, analyticAt_const⟩
  refine ⟨g, fun x => (hgd' x).1, fun x => (hgd' x).2, fun y hy => ?_⟩
  filter_upwards [he y hy] with u hu
  obtain ⟨h₁, h₂⟩ := hu
  have hγ : ∀ b ∈ centredCube F.blockSide, b ≠ 0 → g u (refineSite y + siteOfCoords j b) = 1 :=
    fun b hb h0 => off _ (fun ⟨_, h⟩ => h0 (eq_zero_of_refineSite_add st.odd hj hb h.symm)) _
  unfold balancingGauge
  rw [relativePathAverage_gaugeTransform st.odd (Y u) (R j) y hγ, hg,
    polarUnit_mul (coe_unitQuaternion_ne_zero _) h₁, BlockLines.polarUnit_coe, h₂, mul_inv_rev]
  simp only [T, inv_inv]

/-- Starting at the fixed top, choose matching link gauges down the chain. -/
private theorem exists_matching_gauge (st : CriticalSetting a S R U V)
    (X : ℝ → F.FieldChain) (hx : X 0 = chartChain R U V) (hd : ∀ j x i, AnalyticAt ℝ (fun u => (X u j x i : ℍ[ℝ])) 0)
    (n : ℕ) (hn : n ≤ F.top) (γ : ℝ → F.Site n → UnitQuaternion) (hg0 : ∀ x, γ 0 x = 1)
    (hgd : ∀ x, AnalyticAt ℝ (fun u => (γ u x : ℍ[ℝ])) 0) : ∃ Γ : ℝ → F.SiteGauge, (∀ u, Γ u n = γ u) ∧ ∀ j, j < n →
      (∀ x, Γ 0 j x = 1) ∧ (∀ x, AnalyticAt ℝ (fun u => (Γ u j x : ℍ[ℝ])) 0) ∧
      ∀ y ∈ sitesOfCells S (j + 1), ∀ᶠ u in nhds (0 : ℝ),
        balancingGauge (gaugeTransform (Γ u j) (X u j)) (R j) y = gaugedLink (chartGauge R U) (Γ u) j y := by
  induction n with
  | zero =>
    exact ⟨fun u => Function.update (fun _ _ => 1) 0 (γ u), fun _ => Function.update_self _ _ _,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ j ih =>
    obtain ⟨g, h0, hdg, he⟩ := exists_lower_gauge st hn (fun u => X u j)
      (by rw [hx, chartChain_of_lt R U V hn]) (fun x i _ _ => hd j x i) γ hg0 hgd
    obtain ⟨Γ, hΓ, hbelow⟩ := ih (Nat.le_of_succ_le hn) g h0 hdg
    refine ⟨fun u => Function.update (Γ u) (j + 1) (γ u), fun _ => Function.update_self _ _ _, fun i hi => ?_⟩
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hl
    · simp only [gaugedLink, Function.update_self, Function.update_of_ne hi.ne, hΓ]; exact ⟨h0, hdg, he⟩
    · simp only [gaugedLink, Function.update_of_ne hi.ne, Function.update_of_ne (Nat.succ_lt_succ hl).ne]
      exact hbelow i hl

theorem hasDerivAt_zero_of_critical (st : CriticalSetting a S R U V) (X : ℝ → F.FieldChain)
    (hx : X 0 = chartChain R U V) (ht : ∀ u, X u F.top = chartChain R U V F.top) (hd : ∀ j x i, AnalyticAt ℝ
    (fun u => (X u j x i : ℍ[ℝ])) 0) : HasDerivAt (fun u => gaugedChainAction a S (X u) (chartGauge R U)) 0 0 := by
  obtain ⟨Γ, htop, hΓ⟩ := exists_matching_gauge st X hx hd F.top le_rfl (fun _ _ => 1)
    (fun _ => rfl) (fun _ => analyticAt_const)
  let Y := fun u => gaugedChainFields (X u) (Γ u)
  have he : (fun u => gaugedChainAction a S (X u) (chartGauge R U)) =ᶠ[nhds 0]
      fun u => gaugedChainAction a S (Y u) (balancingLinks R (Y u)) := by
    have hh := (Filter.eventually_all_finset (Finset.range F.top)).2 fun j hj =>
      (Filter.eventually_all_finset _).2 (hΓ j (Finset.mem_range.mp hj)).2.2
    filter_upwards [hh] with u hu
    rw [← gaugedChainAction_gaugeTransform a (X u) (chartGauge R U) (Γ u)]
    exact gaugedChainAction_congr st.odd a (fun _ _ _ _ _ _ => rfl)
      (fun j hj y hy => (hu j (Finset.mem_range.mpr hj) y hy).symm)
  have hY (j) (hj : j < F.top) : GaugeAgreeOnBonds S j (Y 0 j) (chartField R U j) := by
    intro x i _ _; simp [Y, gaugedChainFields, gaugeTransform, (hΓ j hj).1, hx, chartChain_of_lt R U V hj]
  obtain ⟨A, hcv⟩ := exists_isChartCurve_chartOf st.odd R U st.regular st.fine_lt st.coarse_lt (X := Y)
    (fun j hj x i _ _ => analyticAt_mul_unit (analyticAt_mul_unit ((hΓ j hj).2.1 x) (hd j x i))
      (analyticAt_inv_unit ((hΓ j hj).2.1 _))) hY
  obtain ⟨D, -, hcur⟩ := regularChainFirstVariation F a S R U V st.odd st.regular
  have hfin := hcur (fun u => chartOf S R U (Y u)) A hcv
  rw [(hcur _ A (isChartCurve_chartMove S U A)).unique (st.critical A)] at hfin
  refine hfin.congr_of_eventuallyEq (he.trans (Filter.Eventually.of_forall fun u => ?_))
  refine (chartAction_chartOf st.odd a R U (Y u) V (@fun x i _ _ => ?_)).symm
  simp [Y, gaugedChainFields, gaugeTransform, htop, ht, chartChain_top]
end Recentring
-- Sizes
theorem norm_coe_sub_coe (g h : UnitQuaternion) : ‖(g : ℍ[ℝ]) - h‖ = ‖((g * h⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ :=
  Eq.symm (_root_.YangMills.Construction.GaugeFixing.norm_mul_inv_sub_one g h)
theorem norm_relativePathAverage_sub_one_le (hodd : Odd F.blockSide) {j : ℕ} (hj : j + 1 ≤ F.top)
    {X R : F.GaugeField j} {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ b ∈ innerBonds S j, ‖((X b.1 b.2 * (R b.1 b.2)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ ε)
    {y : F.Site (j + 1)} (hy : y ∈ sitesOfCells S (j + 1)) : ‖relativePathAverage X R y - 1‖ ≤ 5 * F.blockSide * ε := by
  refine BlockAverages.GaugeChange.norm_relativePathAverage_sub_one_le hodd X R y fun a ha π => ?_
  exact (GaugeChange.normSubOne_axisPath_of_bonds hodd hj X R hy hε hb ha π).trans
    (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) F.blockSide]) hε)
theorem norm_contourAverage_sub_le (hodd : Odd F.blockSide) {j : ℕ} (hj : j + 1 ≤ F.top)
    {X R : F.GaugeField j} {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ b ∈ innerBonds S j,
    ‖((X b.1 b.2 * (R b.1 b.2)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ ε) {c : F.Site (j + 1) × Fin 4}
    (hc : c ∈ innerBonds S (j + 1)) : ‖contourAverage X c - contourAverage R c‖ ≤ 5 * F.blockSide * ε := by
  refine NearBlockMean.norm_contour_sub_contour_le hodd X R c fun a ha π =>
    ChartOverTop.bondContour_dist_le hε hodd hj (fun b h => ?_) hc ha π
  simpa only [norm_coe_sub_coe] using hb b h
theorem decayWeights_enclosingCell (del : ℝ) (p : F.Site 0) {j : ℕ} (x : F.Site j) :
    decayWeights F del 0 p (enclosingCell x) j x = 1 := by simp [decayWeights, BlockLines.cellSupDist_self]
theorem norm_fine_le (hodd : Odd F.blockSide) {R : F.FieldChain} (A : ChainChart F) (del : ℝ) (p : F.Site 0)
    {b : F.Site 0 × Fin 4} (hb : b ∈ innerBonds S 0) :
    ‖A.fine b.1 b.2‖ ≤ weightedNorm S R A (decayWeights F del 0 p (enclosingCell b.1)) := by
  have hz : enclosingCell b.1 ∈ S := LocalPartition.enclosingCell_mem hodd (innerBonds_ends hb).1
  have hw := (decayWeights_enclosingCell del p b.1).symm.le
  exact (BlockWeights.fine_norm_le_localNorm R A _ hb hz hw).trans (CoordinateSeminorms.localNorm_le_weightedNorm _ _ _ _ _)
theorem norm_coarse_le (hodd : Odd F.blockSide) {R : F.FieldChain} (A : ChainChart F) (del : ℝ) (p : F.Site 0)
    {j : ℕ} (hj : j + 1 < F.top) {c : F.Site (j + 1) × Fin 4} (hc : c ∈ innerBonds S (j + 1)) :
    ‖A.coarse j c.1 c.2‖ ≤ weightedNorm S R A (decayWeights F del 0 p (enclosingCell c.1)) := by
  have hz : enclosingCell c.1 ∈ S := LocalPartition.enclosingCell_mem hodd (innerBonds_ends hc).1
  have hw := (decayWeights_enclosingCell del p c.1).symm.le
  exact (BlockWeights.coarse_norm_le_localNorm R A _ hj hc hz hw).trans (CoordinateSeminorms.localNorm_le_weightedNorm _ _ _ _ _)
-- Smallness
theorem re_ge_of_norm_sub_one_le {q : ℍ[ℝ]} (h : ‖q - 1‖ ≤ 1 / 8) : 7 / 8 ≤ q.re := by
  have h1 := quaternion_re_le_norm (1 - q)
  rw [Quaternion.re_sub, Quaternion.re_one, norm_sub_rev] at h1; linarith
end YangMills.Construction.GaugedCriticality

namespace YangMills.Construction.BlockAverages.CriticalShare
variable {F : BlockFrame}
theorem norm_coe_sub_one_sq (g : UnitQuaternion) : ‖(g : ℍ[ℝ]) - 1‖ ^ 2 = 2 - 2 * ((g : ℍ[ℝ])).re := by apply GaugeFixing.norm_coe_sub_one_sq
theorem norm_sub_re_mul_inv_le (M : ℍ[ℝ]) (hM : ‖M‖ ≤ 1) (g : UnitQuaternion) :
    ‖M‖ - (M * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])).re ≤ normSubOne (g * (polarUnit M)⁻¹) ^ 2 / 2 := by
  have hre : ((polarUnit M * g⁻¹ : UnitQuaternion) : ℍ[ℝ]).re = ((g * (polarUnit M)⁻¹ : UnitQuaternion) : ℍ[ℝ]).re := by
    rw [← show ((polarUnit M * g⁻¹)⁻¹ : UnitQuaternion) = g * (polarUnit M)⁻¹ by group,
      coe_unitQuaternion_inv, Quaternion.re_star]
  rw [ChartFits.re_mul_unit_inv, hre]; unfold normSubOne
  have h := sq_nonneg (‖((g * (polarUnit M)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖)
  rw [norm_coe_sub_one_sq] at h ⊢; nlinarith
theorem norm_gaugedContourAverage_le (hodd : Odd F.blockSide) {j : ℕ} (X : F.GaugeField j)
    (k : F.Site (j + 1) → UnitQuaternion) (c : F.Site (j + 1) × Fin 4) : ‖gaugedContourAverage X k c‖ ≤ 1 := by
  rw [gaugedContourAverage, norm_mul, norm_mul, norm_coe_unitQuaternion, norm_coe_unitQuaternion, one_mul, mul_one]
  exact NearBlockMean.norm_contour_le hodd X c
end YangMills.Construction.BlockAverages.CriticalShare
end
