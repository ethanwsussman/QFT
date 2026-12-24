import YangMills.Polymers.Chains.ChartOverAnotherTopProof
import YangMills.Minimizers.FiniteBondPerturbations
import YangMills.Minimizers.Chains.PlaquettesInAnyOrientation
import YangMills.Minimizers.Chains.PlaquettesNearAPoint
noncomputable section
open scoped Quaternion
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.BlockAverages
open GaugeFixing (pathDisplacement pathDisplacement_append pathDisplacement_reversePath
  pathHolonomy_gaugeTransform)
namespace GaugeCovariance
theorem pathDisplacement_replicate (j L : ℕ) (μ : Fin 4) :
    pathDisplacement (F := F) j (List.replicate L (μ, true)) = L • unitStep j μ := by
  simp [pathDisplacement, stepDisplacement, List.map_replicate, List.sum_replicate]
theorem pathDisplacement_bondContour (j L : ℕ) (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) (μ : Fin 4) :
    pathDisplacement (F := F) j (bondContour L h π μ) = L • unitStep j μ := by
  unfold bondContour
  rw [pathDisplacement_append, pathDisplacement_append, pathDisplacement_reversePath, pathDisplacement_replicate]
  abel
theorem refineSite_add_unitStep (j : ℕ) (hj : j < F.top) (y : F.Site (j + 1)) (μ : Fin 4) :
    refineSite (y + unitStep (j + 1) μ) = refineSite y + F.blockSide • unitStep j μ := by
  rw [LumpContours.BlockLevels.refineSite_add j hj, LumpContours.BlockLevels.refineSite_unitStep j hj]
theorem refineSite_injective (j : ℕ) (hj : j < F.top) (hL : 0 < F.blockSide) :
    Function.Injective (refineSite (F := F) (j := j)) := fun ⦃y⦄ ⦃y'⦄ h => by
  have hz := centredCube_origin hL
  exact (centeredSite_injective hL (period_eq_succ_mul j hj) (y := y) (y' := y') hz hz
    (congrArg (· + siteOfCoords j 0) h)).1
theorem contourAverage_gaugeTransform (j : ℕ) (hj : j < F.top) (g : F.Site j → UnitQuaternion) (A : F.GaugeField j)
    (c : F.Site (j + 1) × Fin 4) : contourAverage (gaugeTransform g A) c = (g (refineSite c.1) : ℍ[ℝ]) *
    contourAverage A c * (((g (refineSite (c.1 + unitStep (j + 1) c.2)))⁻¹ : UnitQuaternion) : ℍ[ℝ]) := by
  unfold contourAverage
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]; congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun π _ => ?_
  rw [pathHolonomy_gaugeTransform, pathDisplacement_bondContour, ← refineSite_add_unitStep j hj]
  simp only [Submonoid.coe_mul]
theorem plaquetteHolonomy_gaugeTransform (j : ℕ) (g : F.Site j → UnitQuaternion) (A : F.GaugeField j)
    (p : F.Site j × Fin 4 × Fin 4) :
    plaquetteHolonomy (gaugeTransform g A) p = g p.1 * plaquetteHolonomy A p * (g p.1)⁻¹ := by
  unfold plaquetteHolonomy
  rw [GaugeFixing.pathHolonomy_gaugeTransform, GaugeFixing.pathDisplacement_plaquette, add_zero]
theorem blockFit_gaugeTransform (j : ℕ) (hj : j < F.top) (g : F.Site j → UnitQuaternion)
    (g' : F.Site (j + 1) → UnitQuaternion) (A : F.GaugeField j) (A' : F.GaugeField (j + 1)) (c : F.Site
    (j + 1) × Fin 4) (h1 : g (refineSite c.1) = g' c.1) (h2 : g (refineSite (c.1 + unitStep (j + 1) c.2)) =
    g' (c.1 + unitStep (j + 1) c.2)) : blockFit (gaugeTransform g A) (gaugeTransform g' A') c = blockFit A A' c := by
  unfold blockFit; rw [contourAverage_gaugeTransform j hj, h1, h2]
  exact GaugedChains.norm_sub_re_conj _ _ _ _
end GaugeCovariance
theorem gaugeCovarianceStatement_holds : gaugeCovarianceStatement := fun F j hj hL =>
  ⟨GaugeCovariance.refineSite_injective j hj hL,
    fun g A c => GaugeCovariance.contourAverage_gaugeTransform j hj g A c,
    fun g A p => GaugeCovariance.plaquetteHolonomy_gaugeTransform j g A p,
    fun g g' A A' c h1 h2 => GaugeCovariance.blockFit_gaugeTransform j hj g g' A A' c h1 h2⟩
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.BlockAverages.ColdInduction
def Safe (t r : ℝ) (S : Finset F.Cell) (j : ℕ) (X : F.FieldChain) : Prop := ∀ i, i < j → IsCold S i t (X i) ∧
    ∀ b ∈ innerBonds S (i + 1), blockFit (X i) (X (i + 1)) b < r ^ 2
def value (a t r : ℝ) (S : Finset F.Cell) (j : ℕ) (V : F.GaugeField j) : ℝ :=
  ⨅ X : {X : F.FieldChain // X j = V ∧ Safe t r S j X}, cost a S j X.1
def energy (a t r : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) : ℝ :=
  value a t r S F.depth (chartedField w V) + a * ∑ b ∈ innerBonds S F.top, blockFit (chartedField w V) V b
def Floor (a t r ρ κ : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) : Prop := ∀ w dw, SupportedOnChords S w →
    SupportedOnChords S dw → (∀ b ∈ chordBonds S, ‖w b.1 b.2‖ ≤ ρ) → IsCold S F.depth t (chartedField w V) →
    AnalyticAt ℝ (fun τ : ℝ => energy a t r S V (chartLineShift w dw τ)) 0 ∧
    κ * chordSqNorm S dw ≤ deriv (deriv fun τ : ℝ => energy a t r S V (chartLineShift w dw τ)) 0

/-- Testing analytic curves suffices for the coordinate lines in the minimization step. -/
def Stationary (a : ℝ) (S : Finset F.Cell) (j : ℕ) (X : F.FieldChain) : Prop :=
  ∀ Y : ℝ → F.FieldChain, Y 0 = X → (∀ u, ∀ i, j ≤ i → Y u i = X i) →
    (∀ i x l, AnalyticAt ℝ (fun u => (Y u i x l : ℍ[ℝ])) 0) → HasDerivAt (fun u => cost a S j (Y u)) 0 0
def EqualTerms (S : Finset F.Cell) (j : ℕ) (X Y : F.FieldChain) : Prop :=
  (∀ p ∈ innerPlaquettes S 0, ((plaquetteHolonomy (X 0) p : UnitQuaternion) : ℍ[ℝ]).re =
    ((plaquetteHolonomy (Y 0) p : UnitQuaternion) : ℍ[ℝ]).re) ∧
  ∀ i, i < j → ∀ b ∈ innerBonds S (i+1), blockFit (X i) (X (i+1)) b = blockFit (Y i) (Y (i+1)) b
def IsLeast (a t r : ℝ) (S : Finset F.Cell) (j : ℕ) (X : F.FieldChain) : Prop := value a t r S j (X j) = cost a S j X ∧
  ∀ Y : F.FieldChain, Y j = X j → Safe t r S j Y → cost a S j Y ≤ cost a S j X →
    EqualTerms S j X Y ∧ ∀ i, j = i + 1 → ∃ γ : F.Site i → UnitQuaternion,
      (∀ z ∈ sitesOfCells S (i+1), γ (refineSite z) = 1) ∧ AgreeOnBonds S i (Y i) (gaugeTransform γ (X i))
def Coordinates (t r ρ : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) : Prop :=
  ∀ W : F.GaugeField F.depth, IsCold S F.depth t W → (∀ b ∈ innerBonds S F.top, blockFit W V b < r ^ 2) →
    ∃ (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (γ : F.Site F.depth → UnitQuaternion),
      SupportedOnChords S w ∧ (∀ b ∈ chordBonds S, ‖w b.1 b.2‖ ≤ ρ) ∧ (∀ z ∈ S, γ (cellCentre F.depth z) = 1) ∧
      AgreeOnBonds S F.depth (chartedField w V) (gaugeTransform γ W)

theorem liftGauge (hL : 0 < F.blockSide) (k : F.SiteGauge) (j : ℕ) (hj : j ≤ F.top) (γ : F.Site j → UnitQuaternion) :
    ∃ Γ : F.SiteGauge, Γ j = γ ∧ ∀ i, i < j → ∀ z, Γ i (refineSite z) = Γ (i+1) z * k (i+1) z := by
  induction j with
  | zero => exact ⟨Function.update (fun _ _ => 1) 0 γ, Function.update_self .., fun i hi => by omega⟩
  | succ j ih =>
    let g := fun z => γ z * k (j+1) z
    obtain ⟨Γ, h1, h2⟩ := ih (by omega) (Function.extend (refineSite (F := F) (j := j)) g (fun _ => 1))
    refine ⟨Function.update Γ (j+1) γ, Function.update_self .., fun i hi z => ?_⟩
    rw [Function.update_of_ne (by omega : i ≠ j + 1)]; by_cases he : i = j
    · subst i; rw [Function.update_self, h1]
      exact (GaugeCovariance.refineSite_injective j hj hL).extend_apply _ _ z
    · rw [Function.update_of_ne (by omega : i + 1 ≠ j + 1)]; exact h2 _ (by omega) z

theorem gaugedBlockFit_gaugeTransform {j : ℕ} (hj : j < F.top) (γ : F.Site j → UnitQuaternion)
    (γ' : F.Site (j + 1) → UnitQuaternion) (X : F.GaugeField j) (k : F.Site (j + 1) → UnitQuaternion)
    (X' : F.GaugeField (j + 1)) (c : F.Site (j + 1) × Fin 4) : gaugedBlockFit (gaugeTransform γ X)
    (fun y => γ' y * k y * (γ (refineSite y))⁻¹) (gaugeTransform γ' X') c = gaugedBlockFit X k X' c := by
  unfold gaugedBlockFit gaugedContourAverage; rw [GaugeCovariance.contourAverage_gaugeTransform j hj]
  simpa only [gaugedContourAverage, gaugeTransform, mul_inv_rev, inv_inv, Submonoid.coe_mul, mul_assoc,
    GaugedChains.coe_inv_mul_coe_mul] using!
    GaugedChains.norm_sub_re_conj (γ' c.1) (γ' (c.1 + unitStep (j + 1) c.2)) (gaugedContourAverage X k c) (X' c.1 c.2)

theorem liftFit {k Γ : F.SiteGauge} {i : ℕ} (hi : i < F.top) (hΓ : ∀ z, Γ i (refineSite z) = Γ (i+1) z * k (i+1) z)
    (X : F.FieldChain) (b : F.Site (i+1) × Fin 4) : blockFit (gaugeTransform (Γ i) (X i))
    (gaugeTransform (Γ (i+1)) (X (i+1))) b = gaugedBlockFit (X i) (k (i+1)) (X (i+1)) b := by
  have h := gaugedBlockFit_gaugeTransform hi (Γ i) (Γ (i+1)) (X i) (k (i+1)) (X (i+1)) b
  have he : (fun y => Γ (i+1) y * k (i+1) y * (Γ i (refineSite y))⁻¹) = fun _ => 1 :=
    funext fun y => by rw [hΓ, mul_inv_cancel]
  rw [he] at h; simpa [gaugedBlockFit, gaugedContourAverage, blockFit] using h

theorem re_plaquette_gauge (γ : F.Site 0 → UnitQuaternion) (U : F.GaugeField 0)
    (p : F.Site 0 × Fin 4 × Fin 4) : ((plaquetteHolonomy (gaugeTransform γ U) p : UnitQuaternion) : ℍ[ℝ]).re =
      ((plaquetteHolonomy U p : UnitQuaternion) : ℍ[ℝ]).re := by
  rw [GaugeCovariance.plaquetteHolonomy_gaugeTransform]; simp only [Submonoid.coe_mul]
  rw [mul_assoc, GaugedChains.quaternion_re_mul_comm, mul_assoc, GaugeFixing.coe_inv_mul_coe, mul_one]

theorem cost_lift (a : ℝ) (S : Finset F.Cell) (X : F.FieldChain) (k Γ : F.SiteGauge) (hγ : ∀ j, j < F.top → ∀ z, Γ j
    (refineSite z) = Γ (j+1) z * k (j+1) z) : cost a S F.top (gaugedChainFields X Γ) = gaugedChainAction a S X k := by
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => by rw [gaugedChainFields, re_plaquette_gauge])
    (congrArg (a * ·) (Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun b _ =>
      liftFit (Finset.mem_range.mp hj) (hγ j (Finset.mem_range.mp hj)) X b))
theorem lift_chart_terms (hL : 0 < F.blockSide) (a : ℝ) (X : F.FieldChain) (k : F.SiteGauge) :
    ∃ Y : F.FieldChain, Y F.top = X F.top ∧ ∀ D : Finset F.Cell, chainAction a D Y = gaugedChainAction a D X k := by
  obtain ⟨Γ,hΓ,hk⟩ := liftGauge hL k F.top le_rfl (fun _ => 1)
  refine ⟨gaugedChainFields X Γ, ?_, fun D => cost_lift a D X k Γ hk⟩
  rw [gaugedChainFields, hΓ, GaugedCriticality.gaugeTransform_one]

theorem gaugedChainLowerBound : gaugedChainLowerBoundStatement := fun F a S _ hL => by
  refine ⟨fun X k => ?_, MinimalCellShareSum.gaugedChainAction_one a S⟩
  obtain ⟨Y,hy,he⟩ := lift_chart_terms hL a X k
  simpa only [← hy, ← he S] using! MinimalChain.minimalAction_le_partialChainAction a S Y F.top

theorem EqualTerms.cost_eq {S : Finset F.Cell} {j : ℕ} {X Y : F.FieldChain}
    (h : EqualTerms S j X Y) (a : ℝ) : cost a S j X = cost a S j Y := by
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun p hp => by rw [h.1 p hp])
    (congrArg (a * ·) (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (h.2 i (Finset.mem_range.mp hi))))

variable (hodd : Odd F.blockSide) (a t r : ℝ) (S : Finset F.Cell) (j : ℕ) (hj : j ≤ F.top)
include hodd hj
theorem liftChain (X : F.FieldChain) (hX : Safe t r S j X) (V : F.GaugeField j) (γ : F.Site j → UnitQuaternion)
    (hγ : AgreeOnBonds S j V (gaugeTransform γ (X j))) :
    ∃ Y : F.FieldChain, Y j = V ∧ Safe t r S j Y ∧ cost a S j Y = cost a S j X ∧ EqualTerms S j Y X := by
  obtain ⟨Γ, hΓ, hc⟩ := liftGauge hodd.pos (fun _ _ => 1) j hj γ
  let Y := Function.update (fun i => gaugeTransform (Γ i) (X i)) j V
  have hY : Y j = V := Function.update_self ..
  have he (i) (hi : i < j) : Y i = gaugeTransform (Γ i) (X i) := Function.update_of_ne hi.ne _ _
  have hagree (i) (hi : i ≤ j) : AgreeOnBonds S i (Y i) (gaugeTransform (Γ i) (X i)) := by
    rcases hi.eq_or_lt with rfl | hi
    · rw [hY, hΓ]; exact hγ
    · rw [he i hi]; exact fun _ _ => rfl
  have hterms : EqualTerms S j Y X := by
    refine ⟨@fun p hp => ?_, @fun i hi b hb => ?_⟩
    · rw [ChartOverTop.plaquetteHolonomy_congr S _ _ (hagree 0 (Nat.zero_le j)) _ hp, re_plaquette_gauge]
    · rw [he i hi]; have hg (z) : Γ i (refineSite z) = Γ (i+1) z := by simpa using hc i hi z
      refine Eq.trans ?_ ((gaugeCovarianceStatement_holds F i (hi.trans_le hj) hodd.pos).2.2.2 (Γ i) (Γ (i+1))
        (X i) (X (i+1)) b (hg _) (hg _))
      simp only [blockFit, hagree (i+1) hi b hb]
  refine ⟨Y, hY, ?_, hterms.cost_eq a, hterms⟩; refine @fun i hi => ⟨@fun p hp => ?_, @fun b hb => ?_⟩
  · simpa only [he i hi, GaugeFixing.plaquetteDefect_gaugeTransform] using (hX i hi).1 p hp
  · simpa only [hterms.2 i hi b hb] using (hX i hi).2 b hb

theorem value_of_agree_gauge {V W : F.GaugeField j} (γ : F.Site j → UnitQuaternion)
    (h : AgreeOnBonds S j V (gaugeTransform γ W)) : value a t r S j V = value a t r S j W := by
  have sub {A B : F.GaugeField j} (g : F.Site j → UnitQuaternion) (hg : AgreeOnBonds S j A (gaugeTransform g B)) :
      Set.range (fun X : {X : F.FieldChain // X j = B ∧ Safe t r S j X} => cost a S j X.1) ⊆
      Set.range (fun X : {X : F.FieldChain // X j = A ∧ Safe t r S j X} => cost a S j X.1) := by
    rintro _ ⟨⟨X, he, hx⟩, rfl⟩; subst B
    obtain ⟨Y, h1, h2, h3, -⟩ := liftChain hodd a t r S j hj X hx A g hg; exact ⟨⟨Y, h1, h2⟩, h3⟩
  have hi : AgreeOnBonds S j W (gaugeTransform (fun z => (γ z)⁻¹) V) := by
    intro b hb
    simp only [gaugeTransform, h b hb, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  unfold value iInf; rw [Set.Subset.antisymm (sub _ hi) (sub _ h)]

theorem value_congr {V W : F.GaugeField j} (h : AgreeOnBonds S j V W) : value a t r S j V = value a t r S j W :=
  value_of_agree_gauge hodd a t r S j hj (fun _ => 1) fun b hb => by simp [gaugeTransform, h b hb]

end YangMills.Construction.BlockAverages.ColdInduction

namespace YangMills.Construction.BlockAverages.ColdFieldSecondVariation
open scoped Classical
abbrev frameAbove (L t : ℕ) (side : Fin 4 → ℕ) : BlockFrame := ⟨L, t + 1, side⟩
abbrev frameBelow (L t : ℕ) (side : Fin 4 → ℕ) : BlockFrame := ⟨L, t, fun i => side i * L⟩
variable {L t : ℕ} {side : Fin 4 → ℕ}
theorem period_frameAbove_eq {j : ℕ} (hj : j ≤ t + 1) (i : Fin 4) :
    (frameAbove L t side).period j i = (frameBelow L t side).period j i := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
  have e1 : t + 1 + 1 - j = k + 1 := by omega
  simp only [BlockFrame.period, BlockFrame.top, e1, (show t + 1 - j = k from by omega), pow_succ]; ring

open FrameTransfer FrameTorusAction ColdStepAtMirrorFrames

-- Removing the top changes the names of the lower levels, not their periods.
-- Use the same coordinate map for the chain, the admissible region and its shares.
def siteEquivBelow {j : ℕ} (hj : j ≤ t + 1) : (frameAbove L t side).Site j ≃+ (frameBelow L t side).Site j where
  toFun := transferSite _ _
  invFun := transferSite _ _
  left_inv := transferSite_transferSite (period_frameAbove_eq hj)
  right_inv := transferSite_transferSite' (period_frameAbove_eq hj)
  map_add' := transferSite_add (period_frameAbove_eq hj)
theorem siteEquivBelow_siteOfCoords {j : ℕ} (hj : j ≤ t + 1) (z : Fin 4 → ℤ) :
    siteEquivBelow hj (siteOfCoords (F := frameAbove L t side) j z) = siteOfCoords (F := frameBelow L t side) j z :=
  transferSite_siteOfCoords (period_frameAbove_eq hj) z
theorem siteCoords_siteEquivBelow {j : ℕ} (hj : j ≤ t + 1) (x : (frameAbove L t side).Site j) :
    siteCoords (siteEquivBelow hj x) = siteCoords x := siteCoords_transferSite (period_frameAbove_eq hj) x
theorem siteEquivBelow_unitStep {j : ℕ} (hj : j ≤ t + 1) (i : Fin 4) : siteEquivBelow hj (unitStep
    (F := frameAbove L t side) j i) = unitStep (F := frameBelow L t side) j i := siteEquivBelow_siteOfCoords hj _
theorem siteEquivBelow_refineSite {j : ℕ} (hj : j + 1 ≤ t + 1) (y : (frameAbove L t side).Site (j + 1)) :
    siteEquivBelow (Nat.le_of_succ_le hj) (refineSite y) = refineSite (siteEquivBelow hj y) := by
  simp only [refineSite, siteEquivBelow_siteOfCoords, siteCoords_siteEquivBelow]
def fieldBelow {j : ℕ} (hj : j ≤ t + 1) (W : (frameAbove L t side).GaugeField j) : (frameBelow L t side).GaugeField j :=
  fun x i => W ((siteEquivBelow hj).symm x) i
theorem fieldBelow_apply {j : ℕ} (hj : j ≤ t + 1) (W : (frameAbove L t side).GaugeField j)
    (x : (frameAbove L t side).Site j) (i : Fin 4) : fieldBelow hj W (siteEquivBelow hj x) i = W x i := by
  simp [fieldBelow]
def fieldEquivBelow {j : ℕ} (hj : j ≤ t + 1) :
    (frameAbove L t side).GaugeField j ≃ (frameBelow L t side).GaugeField j where
  toFun := fieldBelow hj
  invFun := fun W x i => W (siteEquivBelow hj x) i
  left_inv := fun W => funext fun x => funext fun i => by simp [fieldBelow]
  right_inv := fun W => funext fun x => funext fun i => by simp [fieldBelow]

theorem plaquetteHolonomy_fieldBelow {j : ℕ} (hj : j ≤ t + 1) (W : (frameAbove L t side).GaugeField j)
    (p : (frameAbove L t side).Site j × Fin 4 × Fin 4) :
    plaquetteHolonomy (fieldBelow hj W) (siteEquivBelow hj p.1, p.2) = plaquetteHolonomy W p := by
  have hp := period_frameAbove_eq (L := L) (side := side) hj
  exact (pathHolonomy_transferField (fun i => (hp i).symm) W _ (siteEquivBelow hj p.1)).trans
    (congrArg (fun x => pathHolonomy W x _) ((siteEquivBelow hj).symm_apply_apply p.1))
theorem blockFit_fieldBelow {j : ℕ} (hj : j + 1 ≤ t + 1) (W : (frameAbove L t side).GaugeField j)
    (V : (frameAbove L t side).GaugeField (j + 1)) (c : (frameAbove L t side).Site (j + 1) × Fin 4) :
    blockFit (fieldBelow (Nat.le_of_succ_le hj) W) (fieldBelow hj V) (siteEquivBelow hj c.1, c.2) = blockFit W V c := by
  have hp := period_frameAbove_eq (L := L) (side := side) hj
  have hq := period_frameAbove_eq (L := L) (side := side) (Nat.le_of_succ_le hj)
  exact (blockFit_transferField (F := frameBelow L t side) (F' := frameAbove L t side) (j := j) (j' := j)
    rfl (fun i => (hq i).symm) (fun i => (hp i).symm) W V
    (siteEquivBelow hj c.1, c.2)).trans
    (congrArg (fun x => blockFit W V (x, c.2)) ((siteEquivBelow hj).symm_apply_apply c.1))
def cellsBelow (S : Finset (frameAbove L t side).Cell) : Finset (frameBelow L t side).Cell := by
  classical exact (sitesOfCells S (t + 1)).image (siteEquivBelow le_rfl)

theorem mem_cellsBelow_iff (hodd : Odd L) (S : Finset (frameAbove L t side).Cell) (x : (frameAbove L t side).Site
    (t + 1)) : siteEquivBelow (le_refl (t + 1)) x ∈ cellsBelow S ↔ enclosingCell x ∈ S := by
  simp only [cellsBelow, Finset.mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right,
    BlockLines.sitesOfCells_iff_enclosingCell_mem (F := frameAbove L t side) hodd]
theorem enclosingCell_below {j : ℕ} (hj : j ≤ t + 1) (x : (frameAbove L t side).Site j) :
    enclosingCell (siteEquivBelow hj x) = siteEquivBelow (le_refl (t + 1)) (ancestorSite (t + 1) x) := by
  unfold enclosingCell ancestorSite; rw [siteCoords_siteEquivBelow, siteEquivBelow_siteOfCoords]
theorem mem_sitesOfCells_below_iff (hodd : Odd L) {j : ℕ} (hj : j ≤ t + 1)
    (S : Finset (frameAbove L t side).Cell) (x : (frameAbove L t side).Site j) :
    x ∈ sitesOfCells S j ↔ siteEquivBelow hj x ∈ sitesOfCells (cellsBelow S) j := by
  rw [BlockLines.sitesOfCells_iff_enclosingCell_mem (F := frameBelow L t side) hodd, enclosingCell_below,
    mem_cellsBelow_iff hodd, BlockLines.sitesOfCells_iff_enclosingCell_mem (F := frameAbove L t side) hodd]
  exact iff_of_eq (congrArg (· ∈ S) (MinimizingChart.enclosingCell_ancestorSite (F := frameAbove L t side) hodd hj x).symm)
theorem mem_innerBonds_below_iff (hodd : Odd L) {j : ℕ} (hj : j ≤ t + 1)
    (S : Finset (frameAbove L t side).Cell) (b : (frameAbove L t side).Site j × Fin 4) :
    b ∈ innerBonds S j ↔ (siteEquivBelow hj b.1, b.2) ∈ innerBonds (cellsBelow S) j := by
  simp only [innerBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
  rw [mem_sitesOfCells_below_iff hodd hj S, mem_sitesOfCells_below_iff hodd hj S, map_add, siteEquivBelow_unitStep]
theorem mem_innerPlaquettes_below_iff (hodd : Odd L) {j : ℕ} (hj : j ≤ t + 1)
    (S : Finset (frameAbove L t side).Cell) (p : (frameAbove L t side).Site j × Fin 4 × Fin 4) :
    p ∈ innerPlaquettes S j ↔ (siteEquivBelow hj p.1, p.2) ∈ innerPlaquettes (cellsBelow S) j := by
  simp only [innerPlaquettes, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
    plaquetteCorners, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    mem_sitesOfCells_below_iff hodd hj S, map_add, siteEquivBelow_unitStep]
def bondEquivBelow {j : ℕ} (hj : j ≤ t + 1) : (frameAbove L t side).Site j × Fin 4 ≃
    (frameBelow L t side).Site j × Fin 4 := Equiv.prodCongr (siteEquivBelow hj).toEquiv (Equiv.refl _)
def plaquetteEquivBelow {j : ℕ} (hj : j ≤ t + 1) : (frameAbove L t side).Site j × Fin 4 × Fin 4 ≃
    (frameBelow L t side).Site j × Fin 4 × Fin 4 := Equiv.prodCongr (siteEquivBelow hj).toEquiv (Equiv.refl _)
theorem isAdmissibleAmbient_below (hL : 0 < L) (h : IsAdmissibleAmbient (frameAbove L t side)) :
    IsAdmissibleAmbient (frameBelow L t side) := by
  rcases h with h | h
  · left; intro i
    show side i * L = 0; rw [show side i = 0 from h i, zero_mul]
  · right; intro i
    show 64 ≤ side i * L; exact (show 64 ≤ side i from h i).trans (Nat.le_mul_of_pos_right _ hL)
theorem isCold_below (hodd : Odd L) (S : Finset (frameAbove L t side).Cell) {σ : ℝ}
    {W : (frameAbove L t side).GaugeField (t + 1)} (h : IsCold S (t + 1) σ W) :
    IsCold (cellsBelow S) (frameBelow L t side).top σ (fieldBelow (le_refl (t + 1)) W) := fun p hp => by
  obtain ⟨x, d⟩ := p
  obtain ⟨y, rfl⟩ := (siteEquivBelow (L := L) (side := side) (le_refl (t + 1))).surjective x
  have hdef : plaquetteDefect (fieldBelow (le_refl (t + 1)) W)
      (siteEquivBelow (le_refl (t + 1)) y, d) = plaquetteDefect W (y, d) :=
    congrArg (fun q : UnitQuaternion => ‖(q : ℍ[ℝ]) - 1‖) (plaquetteHolonomy_fieldBelow (le_refl (t + 1)) W (y, d))
  exact hdef.trans_lt (h (y, d) ((mem_innerPlaquettes_below_iff hodd (le_refl (t + 1)) S (y, d)).2 hp))
end YangMills.Construction.BlockAverages.ColdFieldSecondVariation

namespace YangMills.Construction.BlockAverages.ColdInduction
open ColdFieldSecondVariation
theorem value_zero {F : BlockFrame} (a t r : ℝ) (S : Finset F.Cell) (V : F.GaugeField 0) :
    value a t r S 0 V = wilsonAction S V := by
  let X : F.FieldChain := Function.update (fun _ _ _ => 1) 0 V
  let _ : Nonempty {Y : F.FieldChain // Y 0 = V ∧ Safe t r S 0 Y} := ⟨X, Function.update_self .., fun i hi => by omega⟩
  refine Eq.trans (iInf_congr (g := fun _ => wilsonAction S V) ?_) ciInf_const
  exact fun Y => by simp [cost, Y.2.1]
variable {L n j : ℕ} {side : Fin 4 → ℕ} {a t r : ℝ}
    {S : Finset (frameAbove L n side).Cell} {X Y : (frameAbove L n side).FieldChain}
def chainBelow (X : (frameAbove L n side).FieldChain) : (frameBelow L n side).FieldChain :=
  fun i => FrameTransfer.transferField _ i (X i)
def extendAbove (X : (frameAbove L n side).FieldChain)
    (Y : (frameBelow L n side).FieldChain) : (frameAbove L n side).FieldChain :=
  fun i => if h : i ≤ n+1 then (fieldEquivBelow h).symm (Y i) else X i
theorem chainBelow_apply (X : (frameAbove L n side).FieldChain) (hj : j ≤ n+1) :
    chainBelow X j = fieldBelow hj (X j) := rfl
theorem extendAbove_apply (X : (frameAbove L n side).FieldChain)
    (Y : (frameBelow L n side).FieldChain) (hj : j ≤ n+1) : chainBelow (extendAbove X Y) j = Y j := by
  rw [chainBelow_apply _ hj, extendAbove, dif_pos hj]
  exact (fieldEquivBelow (L := L) (side := side) hj).apply_symm_apply _
theorem fit_below (X : (frameAbove L n side).FieldChain) (hj : j+1 ≤ n+1)
    (b : (frameAbove L n side).Site (j+1) × Fin 4) :
    blockFit (chainBelow X j) (chainBelow X (j+1)) (siteEquivBelow hj b.1,b.2) = blockFit (X j) (X (j+1)) b := by
  rw [chainBelow_apply X hj, chainBelow_apply X (Nat.le_of_succ_le hj), blockFit_fieldBelow]
theorem holonomy_below (X : (frameAbove L n side).FieldChain) (hj : j ≤ n+1)
    (p : (frameAbove L n side).Site j × Fin 4 × Fin 4) :
    plaquetteHolonomy (chainBelow X j) (siteEquivBelow hj p.1,p.2) = plaquetteHolonomy (X j) p := by
  rw [chainBelow_apply X hj, plaquetteHolonomy_fieldBelow]
theorem cost_below (hodd : Odd L) (a : ℝ) (S : Finset (frameAbove L n side).Cell)
    (hj : j ≤ n+1) (X : (frameAbove L n side).FieldChain) : cost a S j X = cost a (cellsBelow S) j (chainBelow X) := by
  unfold cost wilsonAction; congr 1
  · refine Finset.sum_equiv (plaquetteEquivBelow (Nat.zero_le (n+1)))
      (mem_innerPlaquettes_below_iff hodd _ S) fun p _ => ?_
    exact congrArg (fun q : UnitQuaternion => 1 - (q : ℍ[ℝ]).re) (holonomy_below X (Nat.zero_le _) p).symm
  · refine congrArg (a * ·) (Finset.sum_congr rfl fun i hi => ?_)
    have h : i+1 ≤ n+1 := (Finset.mem_range.mp hi).trans_le hj
    exact Finset.sum_equiv (bondEquivBelow h) (mem_innerBonds_below_iff hodd h S) fun b _ => (fit_below X h b).symm
theorem cost_extendAbove (hodd : Odd L) (a : ℝ) (S : Finset (frameAbove L n side).Cell)
    (hj : j ≤ n+1) (X : (frameAbove L n side).FieldChain) (Y : (frameBelow L n side).FieldChain) :
    cost a S j (extendAbove X Y) = cost a (cellsBelow S) j Y := by
  exact (cost_below hodd a S hj _).trans (cost_congr a _ _ _ _ fun i hi => extendAbove_apply X Y (hi.trans hj))
theorem safe_below (hodd : Odd L) (hj : j ≤ n+1) : Safe t r S j X ↔ Safe t r (cellsBelow S) j (chainBelow X) := by
  unfold Safe IsCold; refine forall_congr' fun i => forall_congr' fun hi => ?_
  have hi' : i + 1 ≤ n + 1 := hi.trans_le hj; have hi'' := Nat.le_of_succ_le hi'
  refine and_congr ?_ ?_
  · refine Iff.trans ?_ (plaquetteEquivBelow (L := L) (side := side) hi'').forall_congr_right
    refine forall_congr' fun p => ?_; unfold plaquetteDefect
    rw [show plaquetteEquivBelow hi'' p = (siteEquivBelow hi'' p.1, p.2) from rfl,
      mem_innerPlaquettes_below_iff hodd hi'', holonomy_below]
  · refine Iff.trans ?_ (bondEquivBelow (L := L) (side := side) hi').forall_congr_right
    refine forall_congr' fun b => ?_
    rw [show bondEquivBelow hi' b = (siteEquivBelow hi' b.1, b.2) from rfl,
      mem_innerBonds_below_iff hodd hi', fit_below]
theorem value_fieldBelow (hodd : Odd L) (a t r : ℝ) (S : Finset (frameAbove L n side).Cell)
    (j : ℕ) (hj : j ≤ n+1) (W : (frameAbove L n side).GaugeField j) :
    value a t r S j W = value a t r (cellsBelow S) j (fieldBelow hj W) := by
  unfold value iInf; apply congrArg sInf; apply Set.Subset.antisymm
  · rintro _ ⟨⟨X,rfl,hX⟩,rfl⟩
    exact ⟨⟨chainBelow X, chainBelow_apply X hj, (safe_below hodd hj).mp hX⟩, (cost_below hodd a S hj X).symm⟩
  · rintro _ ⟨⟨Y,he,hY⟩,rfl⟩; let X := extendAbove (L := L) (n := n) (side := side) (fun _ _ _ => 1) Y
    have hx (i) (hi : i ≤ n+1) : chainBelow X i = Y i := extendAbove_apply _ Y hi
    refine ⟨⟨X, ?_, (safe_below hodd hj).mpr (@fun i hi => ?_)⟩, ?_⟩
    · exact (fieldEquivBelow (L := L) (side := side) hj).injective ((chainBelow_apply X hj).symm.trans ((hx _ hj).trans he))
    · rw [hx _ (hi.trans_le hj).le, hx _ (hi.trans_le hj : i+1 ≤ n+1)]; exact hY i hi
    · exact cost_extendAbove hodd a S hj (fun _ _ _ => 1) Y

theorem stationary_below (hodd : Odd L) (h : Stationary a S (n+1) X) :
    Stationary a (cellsBelow S) (n+1) (chainBelow X) := by
  intro Y hy hf hd; let Z := fun u => extendAbove X (Y u)
  have he (i) (hi : i ≤ n+1) : (fieldEquivBelow hi).symm (chainBelow X i) = X i := by
    rw [chainBelow_apply _ hi]; exact (fieldEquivBelow hi).symm_apply_apply _
  have hz : Z 0 = X := funext fun i => by
    dsimp [Z,extendAbove]; rw [hy]; split_ifs with hi
    · exact he i hi
    · rfl
  have hz' (u i) (hi : n+1 ≤ i) : Z u i = X i := by
    dsimp [Z,extendAbove]; rw [hf u _ hi]; split_ifs with hi'
    · exact he i hi'
    · rfl
  have hd' (i x l) : AnalyticAt ℝ (fun u => (Z u i x l : ℍ[ℝ])) 0 := by
    by_cases hi : i ≤ n+1
    · simpa only [Z, extendAbove, dif_pos hi] using! hd i (siteEquivBelow hi x) l
    · simp only [Z,extendAbove,dif_neg hi]; exact analyticAt_const
  have hcost : (fun u => cost a S (n+1) (Z u)) = (fun u => cost a (cellsBelow S) (n+1) (Y u)) := by
    exact funext fun u => cost_extendAbove hodd a S le_rfl X (Y u)
  simpa only [← hcost] using h Z hz hz' hd'
theorem least_of_below (hodd : Odd L) (h : IsLeast a t r (cellsBelow S) (n+1) (chainBelow X)) :
    IsLeast a t r S (n+1) X := by
  constructor
  · rw [value_fieldBelow hodd _ _ _ _ _ le_rfl, ← chainBelow_apply X le_rfl, cost_below hodd _ _ le_rfl, h.1]
  intro Y hy hY hle
  have he : chainBelow Y (n+1) = chainBelow X (n+1) := by
    rw [chainBelow_apply _ le_rfl, hy, chainBelow_apply _ le_rfl]
  rw [cost_below hodd a S le_rfl Y, cost_below hodd a S le_rfl X] at hle
  obtain ⟨⟨hp,hb⟩,hg⟩ := h.2 _ he ((safe_below hodd le_rfl).mp hY) hle
  refine ⟨⟨@fun p hm => ?_,?_⟩, @fun i hi => ?_⟩
  · have hh := hp _ ((mem_innerPlaquettes_below_iff hodd (Nat.zero_le _) S p).mp hm)
    rwa [holonomy_below,holonomy_below] at hh
  · intro i hi b hm; have hh := hb _ hi _ ((mem_innerBonds_below_iff hodd (show i+1 ≤ n+1 from hi) S b).mp hm)
    rwa [fit_below, fit_below] at hh
  · have hni : n = i := Nat.succ.inj hi
    subst i; obtain ⟨g,hg,hw⟩ := hg n rfl
    refine ⟨fun x => g (siteEquivBelow (Nat.le_succ n) x), fun z hz => ?_, fun b hm => ?_⟩
    · dsimp only; rw [siteEquivBelow_refineSite le_rfl]
      exact hg _ ((mem_sitesOfCells_below_iff hodd le_rfl S z).mp hz)
    · have hh := hw _ ((mem_innerBonds_below_iff hodd (Nat.le_succ n) S b).mp hm)
      simp only [chainBelow_apply _ (Nat.le_succ n),gaugeTransform,fieldBelow_apply] at hh
      dsimp only [gaugeTransform]; rwa [map_add,siteEquivBelow_unitStep]
end YangMills.Construction.BlockAverages.ColdInduction

namespace YangMills.Construction.BlockAverages
open YangMills.Construction.LatticePaths YangMills.Construction.LatticeFractionalIntegration
theorem norm_corner_loop_sub_one_le {F : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {s : ℝ}
    (hcold : IsCold S F.top s V) {x : F.Cell} {m k : Fin 4} (hmk : m ≠ k) (σ τ : Bool)
    (h0 : x ∈ S) (h1 : x + stepDisplacement F.top (m, σ) ∈ S) (h2 : x + stepDisplacement F.top (k, τ) ∈ S)
    (h3 : x + stepDisplacement F.top (m, σ) + stepDisplacement F.top (k, τ) ∈ S) :
    ‖((linkValue V x (k, τ) * linkValue V (x + stepDisplacement F.top (k, τ)) (m, σ) *
        (linkValue V (x + stepDisplacement F.top (m, σ)) (k, τ))⁻¹ * (linkValue V x (m, σ))⁻¹ :
        UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ s := by
  let p := SignedPlaquette.ordered x (k, τ) (m, σ)
  have hc : plaquetteCorners p ⊆ sitesOfCells S F.top := by
    unfold p; rw [SignedPlaquette.corners]
    intro y hy; apply mem_sitesOfCells_top.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl | rfl
    · exact h0
    · exact h2
    · exact h1
    · rw [add_right_comm]; exact h3
  have hx := hc (show p.1 ∈ plaquetteCorners p by simp [plaquetteCorners])
  have hp : p ∈ innerPlaquettes S F.top := Finset.mem_filter.2 ⟨Finset.mem_product.2
    ⟨hx, Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, min_lt_max.2 hmk.symm, hc⟩
  rw [← SignedPlaquette.holonomy, SignedPlaquette.defect]; exact (hcold p hp).le
section Local
variable {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell}
def orthantStep (S : Finset F.Cell) (z : F.Cell) (i : Fin 4) : PathStep := (i, decide (closedOrthant S z i = 1))
def orthantField (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell) (a : Lattice4) (i : Fin 4) :
    UnitQuaternion := linkValue V (localCell S z a) (orthantStep S z i)
def sweepGauge (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell)
    (l : List (Fin 4)) (a : Lattice4) : UnitQuaternion :=
  pathHolonomy V (localCell S z a) (l.flatMap fun i => List.replicate (21 - a i).toNat (orthantStep S z i))
def orthantGauge (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell) : Lattice4 → UnitQuaternion :=
  sweepGauge S V z [0, 1, 2, 3]
theorem stepDisplacement_orthantStep (i : Fin 4) : stepDisplacement (F := F) F.top (orthantStep S z i) =
      siteOfCoords F.top (fun k => closedOrthant S z k * basisVector i k) := by
  have e : (fun k => closedOrthant S z k * basisVector i k) = closedOrthant S z i • basisVector i := by
    funext k
    by_cases h : k = i <;> simp [basisVector, h]
  rw [e]
  rcases closedOrthant_signs S z i with h | h <;> simp [orthantStep, h, stepDisplacement, unitStep_eq, siteOfCoords_neg]
theorem localCell_add_basisVector (a : Lattice4) (i : Fin 4) :
    localCell S z (a + basisVector i) = localCell S z a + stepDisplacement F.top (orthantStep S z i) := by
  rw [localCell_add, stepDisplacement_orthantStep]
theorem cellTransport_eq_orthantGauge (hamb : IsAdmissibleAmbient F) {a : Lattice4}
    (ha : ∀ i, -11 ≤ a i ∧ a i ≤ 21) : GaugeMap.cellTransport S V z (localCell S z a) = orthantGauge S V z a := by
  have hoff : cellDisplacement z (localCell S z a) = fun i => closedOrthant S z i * a i := by
    refine cellDisplacement_add_siteOfCoords hamb z fun i => ?_; rw [abs_mul, abs_closedOrthant, one_mul, abs_lt]
    have := ha i
    constructor <;> omega
  have e1 : (fun i => 21 * closedOrthant S z i - cellDisplacement z (localCell S z a) i) =
      fun i => closedOrthant S z i * (21 - a i) := funext fun i =>
    hoff.symm ▸ (by ring)
  rw [GaugeMap.cellTransport, e1]
  have e2 : axisPath (fun i => closedOrthant S z i * (21 - a i)) 1 =
      (List.finRange 4).flatMap fun i => List.replicate (21 - a i).toNat (orthantStep S z i) := by
    refine List.flatMap_congr fun i _ => ?_; simp only [Equiv.Perm.coe_one, id_eq]
    have h : 0 ≤ 21 - a i := sub_nonneg.mpr (ha i).2; rcases h.eq_or_lt with he | he
    · simp [← he]
    rcases closedOrthant_signs S z i with h | h <;>
      simp [orthantStep, h] <;> omega
  rw [e2]
  rw [show List.finRange 4 = [0, 1, 2, 3] by decide]; rfl
end Local
section Gauge
variable {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell} {s : ℝ}
def orthantBox (S : Finset F.Cell) (z : F.Cell) : Set Lattice4 :=
  {a | (∀ i, -11 ≤ a i ∧ a i ≤ 21) ∧ localCell S z a ∈ S}
def orthantDisplacement (S : Finset F.Cell) (z : F.Cell) (st : PathStep) : Lattice4 :=
  if st.2 = decide (closedOrthant S z st.1 = 1) then basisVector st.1 else - basisVector st.1
variable (hcl : IsOrthantClosedNear S z (closedOrthant S z))
include hcl in
private theorem rise {m : Fin 4} {a : Lattice4} (ha : a ∈ orthantBox S z)
    (h : a m < 21) : a + basisVector m ∈ orthantBox S z := by
  have up (i : Fin 4) : a i ≤ (a + basisVector m) i ∧ (a + basisVector m) i ≤ 21 := by
    by_cases e : i = m
    · subst i; simp [basisVector]; omega
    · simp [basisVector, e, (ha.1 i).2]
  exact ⟨fun i => ⟨(ha.1 i).1.trans (up i).1, (up i).2⟩, localCell_mem_of_le hcl ha.2 fun i => ⟨(ha.1 i).1, up i⟩⟩
include hcl in
/-- Slide a single edge along the actual transport path. -/
private theorem sweepGauge_le (hs : 0 ≤ s) (hcold : IsCold S F.top s V) (l : List (Fin 4)) :
    l.Nodup → ∀ v k, k ∈ l → v ∈ orthantBox S z → v + basisVector k ∈ orthantBox S z →
      ‖(((sweepGauge S V z l v)⁻¹ * orthantField S V z v k * sweepGauge S V z l (v + basisVector k) :
        UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ (l.length : ℝ) * 32 * s := by
  let G := sweepGauge S V z; let W := orthantField S V z
  change l.Nodup → ∀ v k, k ∈ l → v ∈ orthantBox S z → v + basisVector k ∈ orthantBox S z →
    ‖(((G l v)⁻¹ * W v k * G l (v + basisVector k) : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ (l.length : ℝ) * 32 * s
  induction l with
  | nil => intro _ v k hk; simp at hk
  | cons m r ih =>
    intro hl v k hk hv hvk
    have step (x : Lattice4) (hx : x m < 21) : G (m :: r) x = W x m * G (m :: r) (x + basisVector m) := by
      have hn : (21 - x m).toNat = (21 - (x + basisVector m) m).toNat + 1 := by simp [basisVector]; omega
      have tail : (r.flatMap fun i => List.replicate (21 - x i).toNat (orthantStep S z i)) =
          r.flatMap fun i => List.replicate (21 - (x + basisVector m) i).toNat (orthantStep S z i) := by
        refine List.flatMap_congr fun i hi => ?_
        have h : i ≠ m := fun e => (List.nodup_cons.mp hl).1 (e ▸ hi); simp [basisVector, h]
      simp only [G, sweepGauge, List.flatMap_cons, hn, List.replicate_succ, List.cons_append, tail,
        pathHolonomy, ← localCell_add_basisVector, W, orthantField]
    by_cases hmk : m = k
    · subst k; have h := (hvk.1 m).2; simp [basisVector] at h
      rw [step v (by omega)]; have e (a b : UnitQuaternion) : (a * b)⁻¹ * a * b = 1 := by group
      rw [e, OneMemClass.coe_one, sub_self, norm_zero]; positivity
    -- Slide the k-edge one square at a time along the initial m-segment.
    have bound (n : ℕ) (x : Lattice4) (hx : x ∈ orthantBox S z) (hxk : x + basisVector k ∈ orthantBox S z)
        (hn : (21 - x m).toNat = n) :
        ‖(((G (m :: r) x)⁻¹ * W x k * G (m :: r) (x + basisVector k) : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤
          ((n : ℝ) + r.length * (32 : ℝ)) * s := by
      induction n generalizing x with
      | zero =>
        have doneAt (a : Lattice4) (ha : a m = 21) : G (m :: r) a = G r a := by simp [G, sweepGauge, ha]
        have htop := (hx.1 m).2; have heq : x m = 21 := by omega
        rw [doneAt x heq, doneAt (x + basisVector k) (by simp [basisVector, hmk, heq]), Nat.cast_zero, zero_add]
        exact ih (List.nodup_cons.mp hl).2 x k ((List.mem_cons.mp hk).resolve_left (Ne.symm hmk)) hx hxk
      | succ n prev =>
        have hlt : x m < 21 := by omega
        have hlt' : (x + basisVector k) m < 21 := by simpa [basisVector, hmk] using hlt
        have hm := rise hcl hx hlt
        have hcomm : x + basisVector k + basisVector m = x + basisVector m + basisVector k := add_right_comm _ _ _
        have hmk' : x + basisVector m + basisVector k ∈ orthantBox S z := hcomm ▸ rise hcl hxk hlt'
        have hnext := prev _ hm hmk' (by simp [basisVector]; omega)
        let B := G (m :: r) x
        let Q := W x k * W (x + basisVector k) m * (W (x + basisVector m) k)⁻¹ * (W x m)⁻¹
        have hQ : ‖((B⁻¹ * Q * B : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ s := by
          refine (show ‖((B⁻¹ * Q * B : UnitQuaternion) : ℍ[ℝ]) - 1‖ = ‖(Q : ℍ[ℝ]) - 1‖ by
            simpa using norm_coe_conj_sub_one B⁻¹ Q).trans_le ?_
          have hm' := hm.2; have hk' := hxk.2
          have hmk'' := hmk'.2; simp only [Q, W, orthantField, localCell_add_basisVector] at hm' hk' hmk'' ⊢
          exact norm_corner_loop_sub_one_le hcold hmk _ _ hx.2 hm' hk' hmk''
        have e : (G (m :: r) x)⁻¹ * W x k * G (m :: r) (x + basisVector k) =
            (B⁻¹ * Q * B) * ((G (m :: r) (x + basisVector m))⁻¹ * W (x + basisVector m) k *
              G (m :: r) (x + basisVector m + basisVector k)) := by
          unfold B Q; rw [step x hlt, step (x + basisVector k) hlt', hcomm]; group
        refine e.symm ▸ (norm_coe_mul_sub_one_le _ _).trans ((add_le_add hQ hnext).trans_eq ?_)
        push_cast; ring
    refine (bound _ v hv hvk rfl).trans (mul_le_mul_of_nonneg_right ?_ hs)
    have hR : (((21 - v m).toNat : ℕ) : ℝ) ≤ 32 := by
      exact_mod_cast (show (21 - v m).toNat ≤ 32 by have := hv.1 m; omega)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
include hcl in
theorem norm_gauged_orthantField_sub_one_le (hs : 0 ≤ s) (hcold : IsCold S F.top s V) {a : Lattice4} {k : Fin 4}
    (ha : a ∈ orthantBox S z) (hak : a + basisVector k ∈ orthantBox S z) :
    ‖(((orthantGauge S V z a)⁻¹ * orthantField S V z a k * orthantGauge S V z (a + basisVector k) :
        UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ 128 * s := by
  have h := sweepGauge_le hcl hs hcold [0, 1, 2, 3] (by decide) a k (by fin_cases k <;> simp) ha hak
  exact h.trans_eq (by norm_num)
include hcl in
theorem norm_gauged_linkValue_sub_one_le (hs : 0 ≤ s) (hcold : IsCold S F.top s V) {a : Lattice4} {st : PathStep}
    (ha : a ∈ orthantBox S z) (hak : a + orthantDisplacement S z st ∈ orthantBox S z) :
    ‖(((orthantGauge S V z a)⁻¹ * linkValue V (localCell S z a) st *
        orthantGauge S V z (a + orthantDisplacement S z st) : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ 128 * s := by
  rcases st with ⟨i, b⟩
  by_cases hb : b = decide (closedOrthant S z i = 1)
  · have h1 : orthantDisplacement S z (i, b) = basisVector i := by simp [orthantDisplacement, hb]
    rw [h1] at hak ⊢
    have := norm_gauged_orthantField_sub_one_le hcl hs hcold ha hak; rwa [hb]
  · have h1 : orthantDisplacement S z (i, b) = - basisVector i := by simp [orthantDisplacement, hb]
    rw [h1] at hak ⊢
    set a' := a + - basisVector i with ha'
    have h4 : a' + basisVector i = a := by rw [ha']; abel
    have hb' : b = !(orthantStep S z i).2 := by
      simp only [orthantStep]
      cases b <;> simp_all
    have h5 := norm_gauged_orthantField_sub_one_le (k := i) hcl hs hcold hak (by rw [h4]; exact ha)
    rw [h4] at h5
    have h6 : linkValue V (localCell S z a) (i, b) = (orthantField S V z a' i)⁻¹ := by
      have := GaugeFixing.linkValue_reverse V (localCell S z a') (orthantStep S z i)
      rw [← localCell_add_basisVector, h4] at this; rwa [hb']
    rw [h6]
    have e : (orthantGauge S V z a)⁻¹ * (orthantField S V z a' i)⁻¹ * orthantGauge S V z a' =
        ((orthantGauge S V z a')⁻¹ * orthantField S V z a' i * orthantGauge S V z a)⁻¹ := by
      group
    rwa [e, norm_coe_inv_sub_one]
def orthantOffset (S : Finset F.Cell) (z : F.Cell) (v u : Lattice4) : Lattice4 :=
  fun i => v i + closedOrthant S z i * u i
theorem orthantOffset_zero (v : Lattice4) : orthantOffset S z v 0 = v :=
  funext fun i => by simp [orthantOffset]
theorem localCell_orthantOffset (v u : Lattice4) :
    localCell S z (orthantOffset S z v u) = localCell S z v + siteOfCoords F.top u := by
  have h := localCell_add (S := S) (z := z) v (fun i => closedOrthant S z i * u i)
  simp only [← mul_assoc, closedOrthant_mul_self, one_mul] at h; exact h
theorem orthantOffset_add_step (v u : Lattice4) (st : PathStep) :
    orthantOffset S z v (u + FlatPairing.stepDisplacement st) =
      orthantOffset S z v u + orthantDisplacement S z st := funext fun k => by
  rcases st with ⟨i, b⟩
  open Classical in rcases Decidable.em (k = i) with rfl | hk
  · rcases closedOrthant_signs S z k with h | h <;> cases b <;>
      simp [orthantOffset, orthantDisplacement, FlatPairing.stepDisplacement, h, basisVector] <;> ring
  · simp [orthantOffset, orthantDisplacement, FlatPairing.stepDisplacement, basisVector]
    split_ifs <;> simp [hk]
include hcl in
theorem norm_gauged_pathHolonomy_sub_one_le (hs : 0 ≤ s) (hcold : IsCold S F.top s V) (v : Lattice4) {u : Lattice4}
    {l : List PathStep} (hp : AllAlong (fun w => orthantOffset S z v w ∈ orthantBox S z) u l) :
    ‖(((orthantGauge S V z (orthantOffset S z v u))⁻¹ * pathHolonomy V (localCell S z (orthantOffset S z v u)) l *
        orthantGauge S V z (orthantOffset S z v (endpoint u l)) : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤
      l.length * (128 * s) :=
  by
  refine ChartCoordinates.framedPathHolonomy_sub_one (fun u => localCell S z (orthantOffset S z v u)) ?_
    (fun u => orthantGauge S V z (orthantOffset S z v u)) V ?_ hp
  · intro a st
    rw [localCell_orthantOffset, localCell_orthantOffset, siteOfCoords_add,
      ← ChartCoordinates.stepDisplacement_eq_siteOfCoords, add_assoc]
  · intro a st ha hb; rw [orthantOffset_add_step (S := S) (z := z) v a st] at hb ⊢
    exact norm_gauged_linkValue_sub_one_le hcl hs hcold ha hb
end Gauge
variable {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell} {s : ℝ} in
theorem norm_gauged_transport_sub_one_le (hamb : IsAdmissibleAmbient F)
    (hcl : IsOrthantClosedNear S z (closedOrthant S z)) (hs : 0 ≤ s)
    (hcold : IsCold S F.top s V) {v v' : Lattice4} (hv : v ∈ localCellIndex S z) (hv' : v' ∈ localCellIndex S z)
    (hd : supNorm (v' - v) ≤ 3) (hcl' : IsOrthantClosedNear S (localCell S z v) (closedOrthant S (localCell S z v))) :
    ‖(((orthantGauge S V z v)⁻¹ * cellParallelTransport S V (localCell S z v) (localCell S z v') *
        orthantGauge S V z v' : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ 12 * (128 * s) := by
  obtain ⟨hb, hy⟩ := mem_localCellIndex.1 hv
  obtain ⟨hb', hy'⟩ := mem_localCellIndex.1 hv'
  set y := localCell S z v with hydef
  set y' := localCell S z v' with hy'def
  set ε := closedOrthant S y with hε
  set o : Lattice4 := fun i => closedOrthant S z i * (v' i - v i) with ho
  have hoi (i) : |o i| ≤ 3 := by
    rw [ho, abs_mul, abs_closedOrthant, one_mul, Int.abs_eq_natAbs]
    exact_mod_cast ((natAbs_le_supNorm (v' - v) i).trans hd)
  have hyo : y' = y + siteOfCoords F.top o := by simpa using localCell_add (S := S) (z := z) v (v' - v)
  have hco : cellDisplacement y y' = o :=
    hyo.symm ▸ cellDisplacement_add_siteOfCoords hamb y fun i => lt_of_le_of_lt (hoi i) (by norm_num)
  have hmem : y + siteOfCoords F.top o ∈ S := hyo ▸ hy'
  obtain ⟨path, hend, hlen⟩ := orthantPath_mem hy hmem hcl' (L := 3) (by decide) hoi
  have hbetw (u : Lattice4) (hu : ∀ i, min 0 (o i) ≤ u i ∧ u i ≤ max 0 (o i)) (i) :
      -11 ≤ orthantOffset S z v u i ∧ orthantOffset S z v u i ≤ 21 := by
    have h1 := hu i; have h2 := hb i
    have h3 := hb' i
    simp only [orthantOffset]; simp only [ho] at h1
    rcases closedOrthant_signs S z i with h | h <;> rw [h] at h1 ⊢ <;> omega
  have hq : AllAlong (fun u => orthantOffset S z v u ∈ orthantBox S z) 0 (orthantPath ε o) := by
    refine allAlong_mono ?_ path; refine @fun u hu => ⟨hbetw u hu.1, ?_⟩
    rw [localCell_orthantOffset]; exact hu.2
  have hg' := norm_gauged_pathHolonomy_sub_one_le hcl hs hcold v hq
  have hzo : orthantOffset S z v o = v' := funext fun i => by
    simp only [orthantOffset, ho]; rw [← mul_assoc, closedOrthant_mul_self, one_mul]; ring
  rw [orthantOffset_zero, hend, hzo] at hg'
  have hT : cellParallelTransport S V y y' = pathHolonomy V y (orthantPath ε o) := by
    rw [cellParallelTransport, hco, orthantPath]
  refine hT.symm ▸ hg'.trans ?_; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
theorem patchTransport : patchTransportStatement := by
  refine ⟨1536, by norm_num, ?_⟩
  intro F m S hodd hamb hm hreg s V hs hcold z hz; have hm32 : 32 ≤ m := by omega
  obtain ⟨_, hcl⟩ := closedOrthant_spec hreg hm32 z
  have hbox0 (i) : -11 ≤ (0 : Lattice4) i ∧ (0 : Lattice4) i ≤ 21 := by simp
  refine ⟨fun v hv v' hv' hd => ?_, fun i hi => ?_⟩
  · rw [cellTransport_eq_orthantGauge hamb (S := S) (z := z) (mem_localCellIndex.1 hv).1,
      cellTransport_eq_orthantGauge hamb (S := S) (z := z) (mem_localCellIndex.1 hv').1]
    obtain ⟨-, hcl'⟩ := closedOrthant_spec hreg hm32 (localCell S z v)
    exact (norm_gauged_transport_sub_one_le hamb hcl hs hcold hv hv' hd hcl').trans (le_of_eq (by ring))
  · have h0 : (0 : Lattice4) ∈ orthantBox S z := ⟨hbox0, by rw [localCell_zero]; exact hz⟩
    set st : PathStep := (i, true) with hst
    have e1 := localCell_orthantOffset (S := S) (z := z) 0 (0 + FlatPairing.stepDisplacement st)
    rw [orthantOffset_add_step, orthantOffset_zero, zero_add, zero_add, localCell_zero,
      ← ChartCoordinates.stepDisplacement_eq_siteOfCoords] at e1
    change localCell S z (orthantDisplacement S z st) = z + unitStep F.top i at e1
    have hb1 (k) : -11 ≤ orthantDisplacement S z st k ∧ orthantDisplacement S z st k ≤ 21 := by
      by_cases h : k = i <;> simp only [orthantDisplacement, hst] <;>
        split_ifs <;> simp [basisVector, h]
    have h1 : (0 : Lattice4) + orthantDisplacement S z st ∈ orthantBox S z := by
      rw [zero_add]; exact ⟨hb1, by rw [e1]; exact hi⟩
    have hgs := norm_gauged_linkValue_sub_one_le hcl hs hcold h0 h1; rw [zero_add, localCell_zero] at hgs
    rw [← e1, cellTransport_eq_orthantGauge hamb (S := S) (z := z) hb1]
    have e3 : GaugeMap.cellTransport S V z z = orthantGauge S V z 0 := by
      have := cellTransport_eq_orthantGauge (V := V) hamb (S := S) (z := z) hbox0; rwa [localCell_zero] at this
    rw [e3]; rw [show linkValue V z st = V z i from rfl] at hgs; exact hgs.trans (by linarith)
end YangMills.Construction.BlockAverages
end
