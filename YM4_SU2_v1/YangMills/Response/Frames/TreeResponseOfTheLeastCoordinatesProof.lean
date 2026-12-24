import YangMills.Polymers.Frames.BlockEnergyOnTwoTori
import YangMills.Polymers.Frames.MeansOverContoursOfAFormForm
open scoped Quaternion Topology
namespace YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages YangMills.Construction.LatticePaths Filter
variable {F : BlockFrame}
noncomputable def topAbelianField (X : imaginaryQuaternions) (b : F.Site F.top × Fin 4) (τ : ℝ) : F.GaugeField F.top :=
  abelianField X fun y i => τ * topBondIndicator b y i
theorem leftTranslate_bondSpread_uniformField (b : F.Site F.top × Fin 4) (X : imaginaryQuaternions) (t : Fin 1 → ℝ) :
    leftTranslate (bondSpread ![b] ![X] t) (uniformField F F.top) = topAbelianField X b (t 0) := funext fun y => funext fun i => by
  unfold leftTranslate bondSpread uniformField topAbelianField abelianField topBondIndicator
  rcases (open Classical in Decidable.em ((y, i) = b)) with rfl | h
  · simp
  · simp [h, (show ¬ b = (y, i) from fun e => h e.symm)]
private theorem topAbelianField_zero (b : F.Site F.top × Fin 4) (X : imaginaryQuaternions) :
    topAbelianField X b 0 = uniformField F F.top := funext fun y => funext fun i => by
  simp [topAbelianField, abelianField, uniformField, BlockAverages.expUnit_at_zero]
theorem hasDerivAt_expUnit_path (u : ℝ → imaginaryQuaternions) (u' : imaginaryQuaternions) (h0 : u 0 = 0)
    (hu : HasDerivAt u u' 0) : HasDerivAt (fun s => ((expUnit (u s) : UnitQuaternion) : ℍ[ℝ])) (u' : ℍ[ℝ]) 0 := by
  have hc := imaginaryQuaternions.subtypeL.hasFDerivAt.comp_hasDerivAt 0 hu
  have he : HasFDerivAt (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) (1 : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      ((u 0 : imaginaryQuaternions) : ℍ[ℝ]) := by
    simpa only [h0] using! hasFDerivAt_exp_zero
  change HasDerivAt ((NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) ∘ fun s => (u s : ℍ[ℝ])) (u' : ℍ[ℝ]) 0
  simpa only [_root_.one_apply_eq_self] using! he.comp_hasDerivAt (0 : ℝ) hc
private theorem hasDerivAt_exp_line (X : imaginaryQuaternions) (u : ℝ) :
    HasDerivAt (fun τ : ℝ => (expUnit ((τ * u) • X) : ℍ[ℝ])) (u • (X : ℍ[ℝ])) 0 :=
  hasDerivAt_expUnit_path (fun τ => (τ * u) • X) (u • X) (by simp)
    (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).smul_const X)
theorem torusCoordinate_eq_zero_of_not_mem {a ρ : ℝ} (bd : F.Site F.depth × Fin 4)
    (hb : bd ∉ chordBonds (finiteCells F)) (V : F.GaugeField F.top) : torusCoordinate a ρ bd V = 0 := by
  unfold torusCoordinate minimizingBondCoordinate minimizingCoordinates; split_ifs with h
  · exact h.choose_spec.1 bd hb
  · rfl
section Parameters
open scoped Classical
variable {a : ℝ} {L : ℕ} {c : ColdChainParameters}
private theorem hasDerivAt_torusCoordinate (hc : c.Admissible a L) (hFL : F.blockSide = L)
    (hF : IsLargeCubicTorus F) (bd : F.Site F.depth × Fin 4) (b : F.Site F.top × Fin 4) (X : imaginaryQuaternions) :
    HasDerivAt (fun τ => torusCoordinate a c.ρA bd (topAbelianField X b τ))
      (bondDeriv (torusCoordinate a c.ρA bd) (uniformField F F.top) ![b] ![X]) 0 := by
  let f := fun σ : Fin 1 → ℝ =>
    torusCoordinate a c.ρA bd (leftTranslate (bondSpread ![b] ![X] σ) (uniformField F F.top))
  suffices h : AnalyticAt ℝ f 0 by
    refine (LineCalculus.hasDerivAt_finOneLine (f := f) h.differentiableAt).congr_of_eventuallyEq
      (Eventually.of_forall fun τ => ?_)
    simp only [Function.comp, f, leftTranslate_bondSpread_uniformField]
  by_cases hb : bd ∈ chordBonds (finiteCells F)
  · have hσ : 0 < c.σA := hc.positivity.2.2.2.1
    have hcl := hc.estimates F c.σA (uniformField F F.top) ⟨hFL, hF⟩ hσ le_rfl (uniformField_small hσ)
    exact (hcl.coordinates bd hb).1 1 ![b] ![X]
  · have hzero : f = fun _ => 0 := funext fun σ => torusCoordinate_eq_zero_of_not_mem bd hb _
    rw [hzero]; exact analyticAt_const
theorem torusCoordinate_uniformField_zero (hc : c.Admissible a L) (hFL : F.blockSide = L) (hF : IsLargeCubicTorus F)
    (bd : F.Site F.depth × Fin 4) : torusCoordinate a c.ρA bd (uniformField F F.top) = 0 := by
  if hb : bd ∈ chordBonds (finiteCells F) then ?pos else exact torusCoordinate_eq_zero_of_not_mem bd hb _
  · obtain ⟨⟨-, -, hs0, -⟩, body⟩ := hc.classical; apply norm_le_zero_iff.mp
    have ht : Tendsto (fun s : ℝ => c.C * s) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul c.C
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hs0)]
      with s hs hs'
    exact (body F s (uniformField F F.top) ⟨hFL, hF⟩ hs (le_of_lt hs') (uniformField_small hs)).2.1.1 bd hb
theorem CentredExpansionNearUniformTopProof.stepCoordinates_zero (x : F.Site F.depth) (i : Fin 4) :
    stepCoordinates (0 : StepVariable (finiteCells F)) x i = 0 := (stepCoordinateMap (finiteCells F) x i).map_zero
theorem coordsAboveFrame_uniform (star : Bool) (a ρA : ℝ) (m : ℕ)
    (hz : ∀ b, stepFrame star a ρA m b (uniformField F F.top) = 0) (x : F.Site F.depth) (i : Fin 4) :
    coordsAboveFrame star a ρA m (uniformField F F.top) 0 x i = 0 := by
  simp only [coordsAboveFrame, hz, CentredExpansionNearUniformTopProof.stepCoordinates_zero, add_zero]
theorem fieldAboveFrame_uniform (star : Bool) (a ρA : ℝ) (m : ℕ) (hz : ∀ b, stepFrame star a ρA m b
    (uniformField F F.top) = 0) : fieldAboveFrame star a ρA m (uniformField F F.top) 0 = uniformField F F.depth := by
  funext x i
  simp only [fieldAboveFrame, chartedField, coordsAboveFrame_uniform star a ρA m hz, TorusFields.expUnit_zero]
  split_ifs <;> simp [uniformField]

theorem hasDerivAt_torusMinimizingField (hc : c.Admissible a L) (hFL : F.blockSide = L)
    (hF : IsLargeCubicTorus F) (b : F.Site F.top × Fin 4) (X : imaginaryQuaternions) (x : F.Site F.depth) (i : Fin 4) :
    HasDerivAt (fun τ => (torusMinimizingField a c.ρA (topAbelianField X b τ) x i : ℍ[ℝ]))
      ((↑(bondDeriv (torusCoordinate a c.ρA (x, i)) (uniformField F F.top) ![b] ![X] +
        (if IsCrossingBond (x, i) ∧ enclosingCell x = b.1 ∧ i = b.2 then X else 0))) : ℍ[ℝ]) 0 ∧
    (torusMinimizingField a c.ρA (topAbelianField X b 0) x i : ℍ[ℝ]) = 1 := by
  set g : ℝ → imaginaryQuaternions := fun τ => torusCoordinate a c.ρA (x, i) (topAbelianField X b τ) with hg
  set Dg : imaginaryQuaternions :=
    bondDeriv (torusCoordinate a c.ρA (x, i)) (uniformField F F.top) ![b] ![X] with hDg
  have hd : HasDerivAt g Dg 0 := hasDerivAt_torusCoordinate hc hFL hF (x, i) b X
  have h0 : g 0 = 0 := by
    simp only [hg, topAbelianField_zero]; exact torusCoordinate_uniformField_zero hc hFL hF (x, i)
  let δ : ℝ := if IsCrossingBond (x, i) ∧ enclosingCell x = b.1 ∧ i = b.2 then 1 else 0
  have hval (τ) : (torusMinimizingField a c.ρA (topAbelianField X b τ) x i : ℍ[ℝ]) =
      NormedSpace.exp (g τ : ℍ[ℝ]) * (expUnit ((τ * δ) • X) : ℍ[ℝ]) := by
    unfold torusMinimizingField chartedField; by_cases hcr : IsCrossingBond (x, i)
    · rw [if_pos hcr]
      have he : δ = topBondIndicator b (enclosingCell x) i := by simp [δ, hcr, topBondIndicator, Prod.ext_iff]
      rw [he]; rfl
    rw [if_neg hcr]
    simp only [δ, hcr, false_and, if_false, mul_zero, zero_smul, BlockAverages.expUnit_at_zero,
      Submonoid.coe_one, mul_one]
    split_ifs with ht
    · have hz : g τ = 0 := torusCoordinate_eq_zero_of_not_mem (x, i) (by simp [chordBonds, ht]) _; simp [hz]
    · rfl
  simp_rw [hval]
  have hprod := (hasDerivAt_expUnit_path g Dg h0 hd).mul (hasDerivAt_exp_line X δ)
  have hdX : δ • (X : ℍ[ℝ]) =
      ((if IsCrossingBond (x, i) ∧ enclosingCell x = b.1 ∧ i = b.2 then X else 0 : imaginaryQuaternions) : ℍ[ℝ]) := by
    unfold δ
    split <;> simp
  simp only [h0, mul_zero, zero_mul, zero_smul, BlockAverages.expUnit_at_zero, Submonoid.coe_one,
    Submodule.coe_zero, NormedSpace.exp_zero, mul_one, one_mul, hdX] at hprod
  exact ⟨hprod, by simp [h0, BlockAverages.expUnit_at_zero]⟩
end Parameters
private theorem norm_topAbelianField_sub_one_le {X : imaginaryQuaternions} (hX : ‖X‖ = 1) (b : F.Site F.top × Fin 4)
    {τ : ℝ} (h0 : 0 < τ) (y : F.Site F.top) (i : Fin 4) : ‖(topAbelianField X b τ y i : ℍ[ℝ]) - 1‖ ≤ τ := by
  refine (GaugeFixing.expUnit_dist_one_le ((τ * topBondIndicator b y i) • X)).trans ?_
  rw [norm_smul, hX, mul_one, Real.norm_eq_abs]; unfold topBondIndicator; split_ifs
  · simp [abs_of_pos h0]
  · simp [h0.le]
namespace AxialTangent
noncomputable section

variable {l : Filter ℝ} {P : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {X : imaginaryQuaternions}
variable {u v : ℝ} {f g : ℝ → ℍ[ℝ]}

/-- A projected tangent of a path through the identity. The projection is
the identity for a scalar trial chain, and the X-component for a minimizer. -/
def Tangent (l : Filter ℝ) (P : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (X : imaginaryQuaternions) (f : ℝ → ℍ[ℝ]) (u : ℝ) : Prop :=
  ∃ A, Tendsto (fun t => t⁻¹ • (f t - 1)) l (𝓝 A) ∧ P A = u • (X : ℍ[ℝ])

theorem Tangent.near (hl : l ≤ 𝓝[>] 0) (h : Tangent l P X f u) : Tendsto f l (𝓝 1) := by
  obtain ⟨A, hA, -⟩ := h
  have h0 : Tendsto (fun t => t) l (𝓝 (0 : ℝ)) := hl.trans nhdsWithin_le_nhds
  have h1 := (h0.smul hA).add_const (1 : ℍ[ℝ]); rw [zero_smul, zero_add] at h1
  refine h1.congr' ?_; filter_upwards [hl self_mem_nhdsWithin] with t ht
  rw [smul_inv_smul₀ (ne_of_gt (show 0 < t from ht)), sub_add_cancel]

theorem Tangent.mul (hl : l ≤ 𝓝[>] 0) (hf : Tangent l P X f u) (hg : Tangent l P X g v) :
    Tangent l P X (fun t => f t * g t) (u + v) := by
  have h0 := hf.near hl
  obtain ⟨A, hA, ha⟩ := hf
  obtain ⟨B, hB, hb⟩ := hg; refine ⟨A + B, ?_, by rw [map_add, ha, hb, add_smul]⟩
  have h := hA.add (h0.mul hB); rw [one_mul] at h
  refine h.congr fun t => ?_; rw [mul_smul_comm, ← smul_add, mul_sub, mul_one]
  congr 1; abel

theorem Tangent.inv {f : ℝ → UnitQuaternion} (hl : l ≤ 𝓝[>] 0) (hf : Tangent l P X (fun t => (f t : ℍ[ℝ])) u) :
    Tangent l P X (fun t => ((f t)⁻¹ : UnitQuaternion)) (-u) := by
  have h0 : Tendsto (fun t => ((f t)⁻¹ : UnitQuaternion) : ℝ → ℍ[ℝ]) l (𝓝 1) := by
    simpa only [coe_unitQuaternion_inv, star_one] using (hf.near hl).star
  obtain ⟨A, hA, ha⟩ := hf; refine ⟨-A, ?_, by rw [map_neg, ha, neg_smul]⟩
  have h := hA.neg.mul h0; rw [mul_one] at h
  refine h.congr fun t => ?_
  rw [neg_mul, smul_mul_assoc, sub_mul, one_mul, ← GaugeFixing.coe_mul_unitQuaternion,
    mul_inv_cancel, Submonoid.coe_one, ← smul_neg, neg_sub]

theorem path (hl : l ≤ 𝓝[>] 0) {j : ℕ} {W : ℝ → F.GaugeField j} {B : LevelForm F j}
    (hW : ∀ x i, Tangent l P X (fun t => (W t x i : ℍ[ℝ])) (B x i)) (x : F.Site j) (p : List PathStep) :
    Tangent l P X (fun t => (pathHolonomy (W t) x p : ℍ[ℝ])) (pathSum B x p) := by
  induction p generalizing x with
  | nil => exact ⟨0, by simp [pathHolonomy]; exact tendsto_const_nhds, by simp [pathSum]⟩
  | cons st p ih =>
    simp only [pathHolonomy, pathSum, GaugeFixing.coe_mul_unitQuaternion]; refine Tangent.mul hl ?_ (ih _)
    rcases st with ⟨i, _ | _⟩
    · exact Tangent.inv (f := fun t => W t (x - unitStep j i) i) hl (hW _ _)
    · exact hW _ _

theorem average (hl : l ≤ 𝓝[>] 0) (hL : Odd F.blockSide) {j : ℕ} {W : ℝ → F.GaugeField j} {B : LevelForm F j}
    (hW : ∀ x i, Tangent l P X (fun t => (W t x i : ℍ[ℝ])) (B x i)) (y : F.Site (j + 1)) (i : Fin 4) :
    Tangent l P X (fun t => BlockAverages.contourAverage (W t) (y, i)) (contourAverage B y i) := by
  let c := 1 / (24 * (F.blockSide : ℝ) ^ 4)
  have h1 : c • (∑ _ ∈ centredCube F.blockSide, ∑ _ : Equiv.Perm (Fin 4), (1 : ℍ[ℝ])) = 1 :=
    NearBlockMean.mean_const hL 1
  choose A hA ha using fun o π => path hl (W := W) hW (refineSite y) (bondContour F.blockSide o π i)
  refine ⟨c • (∑ o ∈ centredCube F.blockSide, ∑ π, A o π), ?_, ?_⟩
  · have h := (tendsto_finsetSum (centredCube F.blockSide) fun o _ =>
      tendsto_finsetSum Finset.univ fun π _ => hA o π).const_smul c
    refine h.congr fun t => ?_
    simp only [← Finset.smul_sum, Finset.sum_sub_distrib, smul_comm c t⁻¹, smul_sub c, h1]; rfl
  · simp only [map_smul, map_sum, ha, ← Finset.sum_smul, ← mul_smul]; rfl

def charge (P : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (t : ℝ) (q : ℍ[ℝ]) : ℝ := ‖P (t⁻¹ • (q - 1))‖ ^ 2

theorem Tangent.limit (hX : ‖X‖ = 1) (h : Tangent l P X f u) : Tendsto (fun t => charge P t (f t)) l (𝓝 (u ^ 2)) := by
  obtain ⟨A, ha, he⟩ := h
  simpa only [he, norm_smul, show ‖(X : ℍ[ℝ])‖ = 1 from hX, mul_one, Real.norm_eq_abs, sq_abs] using!
    (((P.continuous.tendsto A).comp ha).norm.pow 2)

def total (a : ℝ) (Z : F.FieldChain) (φ : ℍ[ℝ] → ℝ) : ℝ := (∑ x ∈ sitesOfCells (finiteCells F) 0, ∑ e ∈ orientedPlanes,
    φ (plaquetteHolonomy (Z 0) (x, e.1, e.2))) +
    a * ∑ j ∈ Finset.range F.top, ∑ y ∈ sitesOfCells (finiteCells F) (j + 1), ∑ i : Fin 4,
      φ (BlockAverages.contourAverage (Z j) (y, i) * ((Z (j + 1) y i)⁻¹ : UnitQuaternion))

theorem total_tendsto (hl : l ≤ 𝓝[>] 0) (hL : Odd F.blockSide) (hX : ‖X‖ = 1) (a : ℝ) (Z : ℝ → F.FieldChain)
    (B : FormChain F) (hZ : ∀ j ≤ F.top, ∀ x i, Tangent l P X (fun t => (Z t j x i : ℍ[ℝ])) (B j x i)) :
    Tendsto (fun t => total a (Z t) (charge P t)) l (𝓝 (contourChainEnergy a B)) := by
  refine Tendsto.add (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun e _ => ?_) (Tendsto.const_mul _
    (tendsto_finsetSum _ fun j hj => tendsto_finsetSum _ fun y _ => tendsto_finsetSum _ fun i _ => ?_))
  · rw [← pathSum_plaquetteLoop]; exact (path hl (W := fun t => Z t 0) (hZ 0 (Nat.zero_le _)) x _).limit hX
  · have hj' : j < F.top := Finset.mem_range.mp hj
    exact (Tangent.mul hl (average hl hL (W := fun t => Z t j) (hZ j hj'.le) y i)
      (Tangent.inv (f := fun t => Z t (j + 1) y i) hl (hZ (j + 1) hj' y i))).limit hX

theorem total_mono {a : ℝ} (ha : 0 ≤ a) (hL : Odd F.blockSide) (Z : F.FieldChain)
    {φ ψ : ℍ[ℝ] → ℝ} (h : ∀ q, ‖q‖ ≤ 1 → φ q ≤ ψ q) : total a Z φ ≤ total a Z ψ :=
  add_le_add (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => h _ (norm_coe_unitQuaternion _).le)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun y _ =>
      Finset.sum_le_sum fun i _ => h _ (by
        rw [norm_mul, norm_coe_unitQuaternion, mul_one]
        exact norm_contourAverage_le_one hL _ _)) ha)

def along (X : imaginaryQuaternions) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (innerSL ℝ (X : ℍ[ℝ])).smulRight (X : ℍ[ℝ])
theorem along_apply (q : ℍ[ℝ]) : along X q = componentAlong X q • (X : ℍ[ℝ]) := by
  simp only [along, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, componentAlong_eq_inner,
    real_inner_comm (x := q)]

/-- The same two inequalities apply to plaquettes and to contour residuals. -/
theorem sandwich {a : ℝ} (ha : 0 ≤ a) (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i)
    (hX : ‖X‖ = 1) (t : ℝ) (Z : F.FieldChain) : total a Z (charge (along X) t) ≤ (2 / t ^ 2) *
    chainAction a (finiteCells F) Z ∧ (2 / t ^ 2) * chainAction a (finiteCells F) Z ≤ total a Z (charge 1 t) := by
  have e : (2 / t ^ 2) * chainAction a (finiteCells F) Z = total a Z (fun q => (2 / t ^ 2) * (‖q‖ - q.re)) := by
    rw [chainAction, wilsonAction, sum_innerPlaquettes_finiteCells hL hs (Nat.zero_le _), total,
      mul_add, mul_left_comm _ a]
    refine congrArg₂ (· + ·) ?_ (congrArg (a * ·) ?_)
    · simp only [Finset.mul_sum, norm_coe_unitQuaternion]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      rw [sum_innerBonds_finiteCells hL hs (Finset.mem_range.mp hj)]
      simp only [blockFit, Finset.mul_sum, norm_mul, norm_coe_unitQuaternion, mul_one]
  rw [e]
  constructor <;> refine total_mono ha hL Z fun q hq => ?_
  · rw [charge, map_smul, along_apply, norm_smul, norm_smul, show ‖(X : ℍ[ℝ])‖ = 1 from hX,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, componentAlong_sub,
      componentAlong_one, sub_zero, inv_pow, div_eq_mul_inv, mul_comm (2 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [componentAlong_sq_div_two_le hX hq]) (by positivity)
  · rw [charge, _root_.one_apply_eq_self, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      div_eq_mul_inv, mul_comm (2 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [norm_sub_sq_real, norm_one, Quaternion.inner_def, star_one, mul_one]; nlinarith [sq_nonneg (‖q‖ - 1)]

theorem slope {A : ℍ[ℝ]} (hf : HasDerivAt f A 0) (hf0 : f 0 = 1) :
    Tendsto (fun t => t⁻¹ • (f t - 1)) (𝓝[>] 0) (𝓝 A) := by
  simpa only [zero_add, hf0] using (hasDerivAt_iff_tendsto_slope_zero.mp hf).mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 from nhdsWithin_mono _ fun _ h => ne_of_gt h)
end
end AxialTangent

open AxialTangent in
theorem axialResponseOfMinimizers_of_smallMinimizingChainExists : AxialResponseOfMinimizers := by
  intro a ha L hL c hc F b X hFL hF hX; have ha0 : 0 ≤ a := by linarith
  have hLF : Odd F.blockSide := hFL.symm ▸ hL
  have hs : ∀ i, 0 < F.extent i := by
    obtain ⟨n, hn, h⟩ := hF
    intro i; rw [h i]; omega
  obtain ⟨D, τ₀, hD1, hτ₀, hmin⟩ := smallMinimizingChainExists a ha0 L hL c hc F hFL hF
  have hch (τ : ℝ) (hτ : 0 < τ ∧ τ < τ₀) :=
    hmin τ hτ.1 hτ.2.le (topAbelianField X b τ) (norm_topAbelianField_sub_one_le hX b hτ.1)
  haveI : Nonempty F.FieldChain := ⟨fun _ _ _ => 1⟩
  choose! Z hZ1 hZ2 hZ3 hZ4 using hch
  set 𝒰 : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (0 : ℝ)) with h𝒰
  have hle : (𝒰 : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hIoo : ∀ᶠ τ in (𝒰 : Filter ℝ), 0 < τ ∧ τ < τ₀ := hle (Ioo_mem_nhdsGT hτ₀)
  -- Pass to a single tangent chain before taking scalar components.
  let f (j : ℕ) (x : F.Site j) (i : Fin 4) (τ : ℝ) := τ⁻¹ • ((Z τ j x i : ℍ[ℝ]) - 1)
  have hlim (j : ℕ) (x : F.Site j) (i : Fin 4) : ∃ A, j ≤ F.top → Tendsto (f j x i) (𝒰 : Filter ℝ) (𝓝 A) := by
    by_cases hj : j ≤ F.top
    · obtain ⟨A, -, hA⟩ := (isCompact_closedBall (0 : ℍ[ℝ]) D).ultrafilter_le_nhds
        (𝒰.map (f j x i)) (by
          rw [le_principal_iff]; show ∀ᶠ τ in (𝒰 : Filter ℝ), f j x i τ ∈ Metric.closedBall (0 : ℍ[ℝ]) D
          filter_upwards [hIoo] with τ hτ
          unfold f
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hτ.1), inv_mul_le_iff₀ hτ.1, mul_comm]
          exact hZ3 τ hτ j hj x i)
      exact ⟨A, fun _ => hA⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose A hA using hlim
  let β : FormChain F := fun j x i => componentAlong X (A j x i)
  have read {j} (hj : j ≤ F.top) (x : F.Site j) (i : Fin 4) {g : ℝ → ℍ[ℝ]} {v : ℍ[ℝ]} (hg : HasDerivAt g v 0)
    (hg0 : g 0 = 1) (he : ∀ τ, (0 < τ ∧ τ < τ₀) → (Z τ j x i : ℍ[ℝ]) = g τ) : β j x i = componentAlong X v := by
    refine congrArg (componentAlong X) (tendsto_nhds_unique (hA j x i hj)
      (((AxialTangent.slope hg hg0).mono_left hle).congr' ?_))
    filter_upwards [hIoo] with τ hτ
    simp only [f, he τ hτ]
  have htop : β F.top = topBondIndicator b := funext fun y => funext fun i => by
    rw [read le_rfl y i (g := fun τ => (topAbelianField X b τ y i : ℍ[ℝ]))
      (hasDerivAt_exp_line X (topBondIndicator b y i))
      (by rw [topAbelianField_zero]; simp [uniformField]) (fun τ hτ => by rw [hZ1 τ hτ]),
      componentAlong_smul, componentAlong_self hX, mul_one]
  have hmem : β F.depth = minimizerResponse a c.ρA b X := funext fun x => funext fun i => by
    obtain ⟨hd, h0⟩ := hasDerivAt_torusMinimizingField hc hFL hF b X x i
    rw [read (Nat.le_succ _) x i hd h0 (fun τ hτ => by rw [hZ2 τ hτ])]; unfold minimizerResponse
    split_ifs <;> simp only [Submodule.coe_add, componentAlong_add, componentAlong_self hX,
      add_zero] <;> rfl
  have hΞ := total_tendsto hle hLF hX a Z β (P := along X) (fun j hj x i => ⟨A j x i, hA j x i hj, along_apply _⟩)
  have hleast (U : FormChain F) (hU : U F.top = topBondIndicator b) :
      contourChainEnergy a β ≤ chainEnergyPolar a U U := by
    obtain ⟨Uc, h1, h2, h3⟩ := exists_contourChain_of_lineChain hLF U
    rw [← contourChainEnergy_eq a Uc U (fun x μ ν => h2 0 x μ ν) h3]
    let T : ℝ → F.FieldChain := fun τ j => abelianField X fun x i => τ * Uc j x i
    have hT := total_tendsto hle hLF hX a T Uc (P := 1) fun j _ x i =>
      ⟨_, (AxialTangent.slope (hasDerivAt_exp_line X (Uc j x i))
        (by simp [BlockAverages.expUnit_at_zero])).mono_left hle, rfl⟩
    refine le_of_tendsto_of_tendsto hΞ hT ?_; filter_upwards [hIoo] with τ hτ
    refine (sandwich ha0 hLF hs hX τ _).1.trans (le_trans ?_ (sandwich ha0 hLF hs hX τ _).2)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    obtain ⟨-, -, -, h4⟩ := BlockAverages.minimalChainExistence F a (finiteCells F) ha0
    obtain ⟨Xm, hm, he⟩ := h4 (topAbelianField X b τ)
    exact ((hZ4 τ hτ).trans he.symm).trans_le (hm.2 (T τ) (by simp only [T, topAbelianField, h1, hU]))
  obtain ⟨B, hB, hcurl, hmean⟩ := exists_flatChain_of_isLeast_contourEnergy a hLF b β htop hleast
  refine ⟨B, hB, ?_, @fun x e _ => ?_, @fun y i => ?_⟩
  · rintro ⟨x, i⟩ ht; have hb : (x, i) ∉ chordBonds (finiteCells F) := by simp [chordBonds, ht]
    have hz : torusCoordinate a c.ρA (x, i) = fun _ => 0 :=
      funext fun _ => torusCoordinate_eq_zero_of_not_mem _ hb _
    simp [minimizerResponse, hz, bondDeriv, iteratedFDeriv_fun_zero, ht.1]
  · exact hmem ▸ (hcurl x e.1 e.2).symm
  · have := hmean y i; rwa [hmem] at this
end YangMills.Construction.ColdStepAtMirrorFrames
