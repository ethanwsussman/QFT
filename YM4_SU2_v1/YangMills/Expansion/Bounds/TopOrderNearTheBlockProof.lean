import YangMills.Expansion.Frames.TransportOfTheExpansionProof
namespace YangMills.Construction.ColdStepAtMirrorFrames.NearFlatExpansion
open BlockAverages Interpolation
variable {T : StepParameters} {t R : ℕ} {x s : ℝ} {F : BlockFrame} {V : F.GaugeField F.top}

/-- A single axial change of variables transports a block and all its derivatives.
This applies throughout the interpolation, including both endpoint frames. -/
theorem axial_transport (hAx : AxialGaugeBondBound) (hG : GaugeCovarianceOfFrame)
    (hL : Odd T.L) (hσ : 0 < T.σ) (hR : 2 * R + 2 < T.n₀)
    (hfb : InterpolatedFramesControlledAt T t x) (hF : IsCubicTopTorus T.L t T.n₀ F)
    (hV : IsSmallCurvature (5 / 4 * T.σ) V) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {f : LocalFamily}
    (hinv : IsCubicTorusAbove T.L t T.n₀ F → ∀ (y : F.Site F.depth) (W : F.GaugeField F.depth)
      (γ : F.Site F.depth → UnitQuaternion), IsSmallCurvature T.σ W → f F y (gaugeTransform γ W) = f F y W)
    (Y : F.Cell) :
    let γ := axialGaugeHolonomy V Y
    let G := interpolatedBlockExpansion s T.a T.chainParams.ρA (frameRadius x) f Y
    IsSmallCurvature (5 / 4 * T.σ) (gaugeTransform γ V) ∧ IsNearUniformAbout (5 / 4 * T.σ) R (gaugeTransform γ V) Y ∧
    ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ ≤ T.ballRadius) →
      (∀ b, ‖adjointStepVariable γ η b‖ ≤ T.ballRadius) ∧ G η V = G (adjointStepVariable γ η) (gaugeTransform γ V) ∧
      ∀ {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), bondDeriv (G η) V c X =
          bondDeriv (G (adjointStepVariable γ η)) (gaugeTransform γ V) c (axialGaugeRotated V Y c X) := by
  have hlow := CentredExpansionNearUniformTopProof.isCubicTorusAbove_of_isCubicTopTorus hL.pos hF
  have h2 := hF.extent_ge (m := 2) (by omega)
  let γ := axialGaugeHolonomy V Y
  refine ⟨SmallFrames.isSmallCurvature_gaugeTransform γ hV, fun r b hr hb => ?_, fun η hη => ?_⟩
  · exact hAx F V Y (5 / 4 * T.σ) r (fun i => lt_of_lt_of_le (by omega : 2 * r + 2 < T.n₀) (hF.extent_ge le_rfl i))
      (by positivity) hV b hb
  have turn (W : F.GaugeField F.top) (hW : IsSmallCurvature (5 / 4 * T.σ) W) :
      interpolatedBlockExpansion s T.a T.chainParams.ρA (frameRadius x) f Y (adjointStepVariable γ η) (gaugeTransform γ W) =
        interpolatedBlockExpansion s T.a T.chainParams.ρA (frameRadius x) f Y η W := by
    have hs := (hfb.single F W s hF hW hs0 hs1).2
    have hfield : interpolatedField s T.a T.chainParams.ρA (frameRadius x) (gaugeTransform γ W) (adjointStepVariable γ η) =
        gaugeTransform (fun z => γ (enclosingCell z)) (interpolatedField s T.a T.chainParams.ρA (frameRadius x) W η) :=
      hG.1 F (interpolatedFrame s T.a T.chainParams.ρA (frameRadius x)) W γ η (hF.1 ▸ hL) h2
        fun b hb => Subtype.ext (hs.gauge_covariant b hb γ)
    have hcold : IsSmallCurvature T.σ (interpolatedField s T.a T.chainParams.ρA (frameRadius x) W η) :=
      fun p hp => (hs.small_curvature_nearby η hη p hp).trans_le (by linarith)
    unfold interpolatedBlockExpansion; refine Finset.sum_congr rfl fun y _ => ?_
    simp only [interpolatedExpansion, subtractTrivial]; rw [hfield, hinv hlow y _ _ hcold]
  refine ⟨fun b => (hG.2.2 F γ η b).trans_le (hη b), (turn V hV).symm, fun {k} c X => ?_⟩
  refine hG.2.1 F F.top k _ _ V γ c X ?_
  exact (FrameCurves.eventually_isSmallCurvature h2 c X hV).mono fun _ h => turn _ h

theorem axialCellBounds (hAx : AxialGaugeBondBound) (hG : GaugeCovarianceOfFrame)
    (hd : T.IsOrdered) (hR : 4 * R + 8 ≤ T.n₀) (hfb : InterpolatedFramesControlledAt T t x)
    (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top)
    (hF : IsCubicTopTorus T.L t T.n₀ F) (hV : IsSmallCurvature (5 / 4 * T.σ) V) (star : Bool)
    (hinv : IsCubicTorusAbove T.L t T.n₀ F → ∀ (y : F.Site F.depth) (W : F.GaugeField F.depth)
      (γ : F.Site F.depth → UnitQuaternion), IsSmallCurvature T.σ W → f F y (gaugeTransform γ W) = f F y W)
    (hbody : ∀ V' : F.GaugeField F.top, IsSmallCurvature (5 / 4 * T.σ) V' →
      ∀ Y : F.Cell, IsNearUniformAbout (5 / 4 * T.σ) R V' Y → NearUniformCellExpansionBounds T x f F V' star Y) :
    AxialCellExpansionBounds T x f F V star := fun Y => by
  have hs : segmentEnd star ∈ Set.Icc (0 : ℝ) 1 := by cases star <;> simp [segmentEnd]
  obtain ⟨hcold, hnear, hturn⟩ := axial_transport hAx hG hd.odd_L hd.σ_pos
    (R := R) (by omega) hfb hF hV hs.1 hs.2 (f := f) hinv Y
  simp only [ExpansionTransport.interpolatedBlockExpansion_segmentEnd] at hturn
  have hfull := hbody _ hcold Y hnear
  refine ⟨fun η hη => ?_, fun η c X hη hX hc => ?_, fun η c X hη hX hc => ?_⟩
  · rw [(hturn η hη).2.1]; exact hfull.1 _ (hturn η hη).1
  · rw [(hturn η hη).2.2 c X]
    exact hfull.2.1 _ c _ (hturn η hη).1 (ExpansionTransport.axialGaugeRotated_areUnitVectors V Y c X hX) hc
  · rw [(hturn η hη).2.2 c X]
    exact hfull.2.2 _ c _ (hturn η hη).1 (ExpansionTransport.axialGaugeRotated_areUnitVectors V Y c X hX) hc
end YangMills.Construction.ColdStepAtMirrorFrames.NearFlatExpansion
open scoped Classical
noncomputable section
namespace YangMills.Construction.Interpolation
open scoped Topology Quaternion
open BlockAverages hiding bondSpread
open ColdStepAtMirrorFrames Estimates GaugeAlongMotion SummableBounds
namespace TopOrderNearBlock
theorem eq_atomic_of_length_eq {k : ℕ} (c : OrderedFinpartition k) (h : c.length = k) :
    c = OrderedFinpartition.atomic k := by
  have hsum : ∑ m, c.partSize m = k := by simpa using Fintype.card_congr c.equivSigma
  obtain ⟨len, ps, hpos, emb, hmono, hparts, hdisj, hcov⟩ := c
  simp only at h; subst h
  change ∑ m, ps m = len at hsum
  have hps : ps = fun _ => 1 := by
    have he : (∑ _ : Fin len, 1) = ∑ m, ps m := by simp [hsum]
    exact funext fun m => ((Finset.sum_eq_sum_iff_of_le fun j _ => hpos j).mp he m (Finset.mem_univ m)).symm
  subst hps; have hg : StrictMono fun m : Fin len => emb m ⟨0, one_pos⟩ := hparts
  have hemb : emb = fun m _ => m := by
    funext m q
    rw [Subsingleton.elim q (⟨0, one_pos⟩ : Fin 1)]; exact le_antisymm hg.apply_le hg.le_apply
  subst hemb; rfl
-- Clip each reference factor at the corresponding motion component.  This
-- turns a one-sided error estimate into a relative error with the same
-- summable envelope as the motion, even for bonds outside the comparison box.
theorem weighted_product_le {ι : Type} {k : ℕ} (T : Finset ι) (g : (Fin k → ι) → ℝ) (Z A B : Fin k → ι → ℝ)
    {ε C : ℝ} (hε : 0 ≤ ε) (hg : ∀ b, 0 < g b) (hZ : ∀ l β, 0 ≤ Z l β) (hA : ∀ l β, 0 ≤ A l β)
    (hB : ∀ l β, Z l β ≤ B l β) (herr : ∀ b l, g b * (Z l (b l) - A l (b l)) ≤ ε * B l (b l))
    (hsum : ∀ l, ∑ β ∈ T, B l β ≤ C) : ∑ b ∈ Fintype.piFinset (fun _ : Fin k => T), g b * ∏ l, Z l (b l) ≤
    ∑ b ∈ Fintype.piFinset (fun _ : Fin k => T), g b * ∏ l, A l (b l) + k * ε * C ^ k := by
  have hB0 l β := (hZ l β).trans (hB l β)
  have hs : ∑ b ∈ Fintype.piFinset (fun _ : Fin k => T), ∏ l, B l (b l) ≤ C ^ k := by
    rw [← Finset.prod_univ_sum]
    simpa using Finset.prod_le_prod₀
      (fun l (_ : l ∈ Finset.univ) => Finset.sum_nonneg fun β (_ : β ∈ T) => hB0 l β) (fun l _ => hsum l)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (k : ℝ) * ε)))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun b _ => ?_
  let a l := min (Z l (b l)) (A l (b l)); have ha l : 0 ≤ a l := le_min (hZ _ _) (hA _ _)
  have hg' := hg b
  have hp := FiniteProductEstimates.norm_prod_sub_le_relative Finset.univ
    (fun l => Z l (b l)) a (fun l => B l (b l)) (ε / g b)
    (fun l _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hZ _ _)]; exact hB l _)
    (fun l _ => by rw [Real.norm_eq_abs, abs_of_nonneg (ha l)]; exact (min_le_left _ _).trans (hB _ _))
    (fun l _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (show a l ≤ Z l (b l) from min_le_left _ _)),
        div_mul_eq_mul_div, le_div_iff₀ hg', mul_comm]
      by_cases h : Z l (b l) ≤ A l (b l)
      · rw [show a l = _ from min_eq_left h, sub_self, mul_zero]; exact mul_nonneg hε (hB0 _ _)
      · rw [show a l = _ from min_eq_right (not_le.mp h).le]
        exact herr b l)
  rw [Real.norm_eq_abs, Finset.card_univ, Fintype.card_fin] at hp
  have hd := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hp) hg'.le
  rw [mul_sub, show g b * (k * (ε / g b) * ∏ l, B l (b l)) = k * ε * ∏ l, B l (b l) by field_simp] at hd
  have hm := Finset.prod_le_prod₀ (s := Finset.univ) (fun l _ => ha l) (fun l _ => min_le_right (Z l (b l)) (A l (b l)))
  linarith only [hd, mul_le_mul_of_nonneg_left hm hg'.le]
theorem norm_gauged_first_order_le {Zg Z : imaginaryQuaternions} {Wv φ₁ φ₂ : ℝ} {X : imaginaryQuaternions}
    (g : UnitQuaternion)
    (hZ : Zg = Z + -(φ₁ • X) - _root_.YangMills.Construction.ColdStepAtMirrorFrames.adjointAction g (-(φ₂ • X))) (hX : ‖X‖ = 1) :
    ‖Zg‖ ≤ |Wv + (φ₂ - φ₁)| + ‖Z - Wv • X‖ + 2 * ‖(g : ℍ[ℝ]) - 1‖ * |φ₂| := by
  have h1 : Zg = (Wv + (φ₂ - φ₁)) • X + (Z - Wv • X) +
      (-(φ₂ • X) - _root_.YangMills.Construction.ColdStepAtMirrorFrames.adjointAction g (-(φ₂ • X))) := by
    rw [hZ]; module
  let v := -(φ₂ • X)
  have h2 : ‖v - ColdStepAtMirrorFrames.adjointAction g v‖ ≤ 2 * ‖(g : ℍ[ℝ]) - 1‖ * ‖v‖ := by
    rw [norm_sub_rev]; exact BlockLines.norm_adjointAction_sub_le g v
  rw [show ‖v‖ = |φ₂| by simp only [v, norm_neg, norm_smul, hX, mul_one, Real.norm_eq_abs]] at h2
  refine h1.symm ▸ (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ le_rfl)) h2)
  rw [norm_smul, hX, mul_one, Real.norm_eq_abs]
open FlatResponseSums (smoothCutoff_eq_zero)
def axialGaugeFunction {F : BlockFrame} (R : ℝ) (y : F.Site F.depth) (W : LevelForm F F.depth)
    (z : F.Site F.depth) : ℝ := smoothCutoff R y z * (- axialPrimitive y W z)
theorem cellSupDist_le_one_of_near {F : BlockFrame} {y x : F.Site F.depth} {R : ℝ}
    (ha : FlatResponseSums.IsAdmissible F) (hRL : 2 * R + 2 ≤ F.blockSide) (h : (siteSupDist x y : ℝ) < 2 * R + 1) :
    cellSupDist (enclosingCell x) (enclosingCell y) ≤ 1 := by
  have h1 := FlatResponseSums.blockSide_mul_cellSupDist_le ha x y
  by_contra hc; push_neg at hc
  have h2 : 2 * F.blockSide ≤ F.blockSide * cellSupDist (enclosingCell x) (enclosingCell y) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hc
  have h3 : F.blockSide ≤ siteSupDist x y := by omega
  linarith [(show (F.blockSide : ℝ) ≤ siteSupDist x y by exact_mod_cast h3)]
theorem cellSupDist_le_bondSpan {F : BlockFrame} {k : ℕ} {y : F.Site F.depth}
    (b : Fin k → F.Site F.depth × Fin 4) (l : Fin k) (ha : FlatResponseSums.IsAdmissible F) :
    F.blockSide * cellSupDist (enclosingCell (b l).1) (enclosingCell y) ≤ bondSpan y b + F.blockSide := by
  have h1 := FlatResponseSums.blockSide_mul_cellSupDist_le ha (b l).1 y
  have h2 := bondSpan_ge_siteSupDist y b l
  rw [FlatResponseSums.siteSupDist_comm] at h1; omega
theorem inv_torusDecayFactor_le_of_far {F : BlockFrame} {k : ℕ} {δ R : ℝ} {y : F.Site F.depth} (hδ : 0 ≤ δ)
    (ha : FlatResponseSums.IsAdmissible F) (b : Fin k → F.Site F.depth × Fin 4) (l : Fin k)
    (hfar : R < 4 * cellSupDist (enclosingCell (b l).1) (enclosingCell y)) :
    (torusDecayFactor F.blockSide δ (bondSpan y b))⁻¹ ≤ Real.exp (-(δ * (F.blockSide * (R / 4 - 1)))) := by
  refine (Estimates.inv_decayWeight_le_exp F.blockSide _).trans ?_; apply Real.exp_le_exp.2
  have hu : (F.blockSide : ℝ) * cellSupDist (enclosingCell (b l).1) (enclosingCell y) ≤ bondSpan y b + F.blockSide := by
    exact_mod_cast cellSupDist_le_bondSpan b l ha
  have h1 : (F.blockSide : ℝ) * (R / 4) ≤ (F.blockSide : ℝ) * cellSupDist (enclosingCell (b l).1) (enclosingCell y) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h2 : (F.blockSide : ℝ) * (R / 4 - 1) ≤ bondSpan y b := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h2 hδ]
/-- The endpoint comparison and the near-block estimate use the same gap control. -/
theorem interpolatedFrame_response_le {F : BlockFrame} {s a ρA ω εR ωb : ℝ} {m : ℕ}
    {V : F.GaugeField F.top} {b : F.Site F.depth × Fin 4} {e : F.Site F.top × Fin 4}
    {X : imaginaryQuaternions} (hnl : InterpolatedFrameNearMinimizer s a ρA ω m V)
    (hb : b ∈ chordBonds (finiteCells F)) (hX : ‖X‖ = 1) (hω : ω ≤ ωb)
    (hresp : ‖bondDeriv (torusCoordinate a ρA b) V ![e] ![X] -
      bondDeriv (torusCoordinate a ρA b) (uniformField F F.top) ![e] ![X]‖ ≤ εR) :
    ‖bondDeriv (interpolatedFrame s a ρA m b) V ![e] ![X] -
      bondDeriv (stepFrame true a ρA m b) (uniformField F F.top) ![e] ![X]‖ ≤ εR + ωb := by
  rw [add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (bondDeriv (stepFrame true a ρA m b) V ![e] ![X]) _).trans
    (add_le_add ((hnl b hb e X hX).trans hω) hresp)
theorem bondDeriv_interpolatedBlockExpansion {F : BlockFrame} {m k : ℕ} {s a ρA : ℝ} {f : LocalFamily}
    {V : F.GaugeField F.top} {η : StepVariable (finiteCells F)} {Y : F.Cell}
    {c : Fin k → F.Site F.top × Fin 4} {X : Fin k → imaginaryQuaternions}
    (hsmooth : ∀ y ∈ blockFineSites Y, ContDiffAt ℝ k (fun τ : Fin k → ℝ =>
      interpolatedExpansion s a ρA m f y η (leftTranslate (bondSpread c X τ) V)) 0) :
    bondDeriv (interpolatedBlockExpansion s a ρA m f Y η) V c X =
      ∑ y ∈ blockFineSites Y, bondDeriv (interpolatedExpansion s a ρA m f y η) V c X := by
  unfold bondDeriv interpolatedBlockExpansion
  unfold blockFineSites at hsmooth ⊢; rw [iteratedFDeriv_fun_sum_apply hsmooth, _root_.sum_apply]
structure AxialGaugedMotion {F : BlockFrame} {k : ℕ} (s a ρA : ℝ) (m : ℕ) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) (α : (Fin k → ℝ) → F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (y : F.Site F.depth) (Wf : Fin k → LevelForm F F.depth) (M : ℕ → ℝ) (Cw ε δ : ℝ)
    (Nr : F.Site F.depth × Fin 4 → Prop) (α' : (Fin k → ℝ) → F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (ψ : Fin k → F.Site F.depth → imaginaryQuaternions) (ω : F.Site F.depth × Fin 4 → Fin k → ℝ) : Prop where
  at_zero : ∀ x b, α' 0 x b = 0
  smooth : ∀ x b, ContDiffAt ℝ k (fun τ => α' τ x b) 0
  gauge_eq : ∀ᶠ τ in 𝓝 (0 : Fin k → ℝ), _root_.YangMills.Construction.BlockAverages.gaugeTransform (gaugeExponential ψ τ)
    (leftTranslate (α τ) (interpolatedField s a ρA m V η)) = leftTranslate (α' τ) (interpolatedField s a ρA m V η)
  weight_nonneg : ∀ β l, 0 ≤ ω β l
  component_le : ∀ (q : ℕ) (e' : Fin q → Fin k) (β : F.Site F.depth × Fin 4) (l : Fin q), q ≤ k →
    ‖motionComponent α' e' β.1 β.2‖ ≤ M q * ω β (e' l)
  span_le : ∀ (b : Fin k → F.Site F.depth × Fin 4) (l : Fin k),
    (torusDecayFactor F.blockSide δ (bondSpan y b))⁻¹ ≤ ω (b l) l
  weight_sum_le : ∀ l, ∑ β ∈ fineBonds F, ω β l ≤ Cw
  first_order_le : ∀ (l : Fin k) (β : F.Site F.depth × Fin 4), Nr β →
    ‖motionComponent α' (fun _ : Fin 1 => l) β.1 β.2‖ ≤ |localAxialGauge (Real.sqrt F.blockSide) y (Wf l) β.1 β.2| + ε
set_option maxRecDepth 4096 in
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
theorem abs_interpolatedBlockExpansion_deriv_le {F : BlockFrame} {L n₀ k m : ℕ} {σ δ s a ρA Cw Ay ε : ℝ} {e : ℕ → ℝ}
    {f : LocalFamily} {V : F.GaugeField F.top} {η : StepVariable (finiteCells F)} {Y : F.Cell}
    {c : Fin k → F.Site F.top × Fin 4} {X : Fin k → imaginaryQuaternions} (hFL : F.blockSide = L) (hk : 1 ≤ k)
    (hfam : HasBoundedDerivatives L F.depth n₀ σ δ k e f) (hlow : IsCubicTorusAbove L F.depth n₀ F)
    (he : ∀ j, 0 ≤ e j) (hδ : 0 ≤ δ) (hper : ∀ i, F.period F.depth i ≠ 0) (hT : ∀ b, b ∈ fineBonds F)
    (hcold0 : IsSmallCurvature σ (interpolatedField s a ρA m V η)) (hcoldτ : ∀ᶠ τ in 𝓝 (0 : Fin k → ℝ),
      IsSmallCurvature σ (interpolatedField s a ρA m (leftTranslate (bondSpread c X τ) V) η))
    (α : (Fin k → ℝ) → F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (hαe : ∀ᶠ τ in 𝓝 (0 : Fin k → ℝ), interpolatedField s a ρA m (leftTranslate (bondSpread c X τ) V) η =
      leftTranslate (α τ) (interpolatedField s a ρA m V η))
    (Wf : Fin k → LevelForm F F.depth) (M : ℕ → ℝ) (Nr : F.Site F.depth → F.Site F.depth × Fin 4 → Prop)
    (hM : ∀ q, 0 ≤ M q) (hCw : 0 ≤ Cw) (hε : 0 ≤ ε) (hAy : ((blockFineSites Y).card : ℝ) ≤ Ay)
    (hgauged : ∀ y ∈ blockFineSites Y, ∃ α' ψ ω, AxialGaugedMotion s a ρA m V η α y Wf M Cw ε δ (Nr y) α' ψ ω)
    (hfar : ∀ y ∈ blockFineSites Y, ∀ b : Fin k → F.Site F.depth × Fin 4, (∃ l, ¬ Nr y (b l)) →
      (torusDecayFactor L δ (bondSpan y b))⁻¹ ≤ ε) :
    |bondDeriv (interpolatedBlockExpansion s a ρA m f Y η) V c X| ≤
      e k * (flatResponseSum δ Y Wf + Ay * (k * ε * ((M 1 + 1) * Cw) ^ k)) +
        Ay * (∑ c' : OrderedFinpartition k, ∏ m', (M (c'.partSize m') * Cw)) * runningMax e (k - 1) := by
  subst hFL; have hlE := Estimates.runningMax_nonneg e
  set Cnon := ∑ c' : OrderedFinpartition k, ∏ m', (M (c'.partSize m') * Cw) with hCnon
  have hCnon0 : 0 ≤ Cnon := Finset.sum_nonneg fun c' _ => Finset.prod_nonneg fun m' _ => mul_nonneg (hM _) hCw
  set E₁ := k * ε * ((M 1 + 1) * Cw) ^ k with hE₁
  have hrow : ∀ y ∈ blockFineSites Y,
      ContDiffAt ℝ k (fun τ : Fin k → ℝ =>
        interpolatedExpansion s a ρA m f y η (leftTranslate (bondSpread c X τ) V)) 0 ∧
      |bondDeriv (interpolatedExpansion s a ρA m f y η) V c X| ≤
      e k * (∑ b ∈ Fintype.piFinset (fun _ : Fin k => fineBonds F), (torusDecayFactor F.blockSide δ (bondSpan y b))⁻¹ *
            ∏ i, |localAxialGauge (Real.sqrt F.blockSide) y (Wf i) (b i).1 (b i).2| + E₁) +
        Cnon * runningMax e (k - 1) := fun y hy => by
    obtain ⟨α', ψ, ω, hg⟩ := hgauged y hy
    set W₀ := interpolatedField s a ρA m V η with hW₀
    set G : F.GaugeField F.depth → ℝ := subtractTrivial f F y with hG
    have hev : (fun τ : Fin k → ℝ => interpolatedExpansion s a ρA m f y η (leftTranslate (bondSpread c X τ) V))
        =ᶠ[𝓝 0] fun τ => G (leftTranslate (α' τ) W₀) := by
      filter_upwards [hcoldτ, hαe, hg.gauge_eq] with τ h1 h2 h3
      simp only [interpolatedExpansion, hG]; rw [← h3, ← h2]
      simp only [subtractTrivial]; rw [hfam.gauge_invariant F hlow y _ _ h1]
    have smooth (q : ℕ) (c' : Fin q → F.Site F.depth × Fin 4) (X' : Fin q → imaginaryQuaternions) :
        ContDiffAt ℝ k (fun τ => G (leftTranslate (bondSpread c' X' τ) W₀)) 0 :=
      (hfam.smooth F hlow y W₀ hcold0 q c' X').sub contDiffAt_const
    obtain ⟨hs, hex⟩ := faaDiBrunoAlongMotion F F.depth k G W₀ α' hper smooth hg.smooth hg.at_zero
    refine ⟨hs.congr_of_eventuallyEq hev, ?_⟩
    rw [bondDeriv, (Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds, hex,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (OrderedFinpartition.atomic k))]
    have term (p : OrderedFinpartition k) :=
      mixedDerivBound F F.depth p.length G W₀ (fun i => motionComponent α' (p.emb i)) (fineBonds F)
        (fun b => e p.length * (torusDecayFactor F.blockSide δ (bondSpan y b))⁻¹) hper hT
        (fun q c' X' => (smooth q c' X').of_le (by exact_mod_cast p.length_le))
        (fun b X' hu => by
          rw [hG, ColdStepAtMirrorFrames.bondDeriv_subtractTrivial_pos (Nat.ne_of_gt (p.length_pos hk)) b X']
          simpa only [Real.norm_eq_abs, div_eq_mul_inv] using hfam.decay F hlow y W₀ _ b X' hcold0 (p.length_pos hk) p.length_le hu)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (term (OrderedFinpartition.atomic k)).trans ?_
      show ∑ b ∈ Fintype.piFinset (fun _ : Fin k => fineBonds F),
        (e k * (torusDecayFactor F.blockSide δ (bondSpan y b))⁻¹) *
          ∏ i, ‖motionComponent α' (fun _ : Fin 1 => i) (b i).1 (b i).2‖ ≤ _
      simp only [mul_assoc, ← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (he k)
      have henv l β := mul_le_mul_of_nonneg_right
        (show M 1 ≤ M 1 + 1 from le_add_of_nonneg_right zero_le_one) (hg.weight_nonneg β l)
      have hz l β := (hg.component_le 1 (fun _ => l) β 0 hk).trans (henv l β)
      refine weighted_product_le (C := (M 1 + 1) * Cw) (fineBonds F) (fun b => (torusDecayFactor F.blockSide δ (bondSpan y b))⁻¹)
        (fun l β => ‖motionComponent α' (fun _ : Fin 1 => l) β.1 β.2‖)
        (fun l β => |localAxialGauge (Real.sqrt F.blockSide) y (Wf l) β.1 β.2|) (fun l β => (M 1 + 1) * ω β l) hε
        (fun b => inv_pos.mpr (torusDecayFactor_positive _ _ _))
        (fun l β => norm_nonneg _) (fun l β => abs_nonneg _) hz ?_ ?_
      · intro b l; have hg0 := (inv_pos.mpr (torusDecayFactor_positive F.blockSide δ (bondSpan y b))).le
        by_cases hn : Nr y (b l)
        · rw [mul_comm ε]
          exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (hg.first_order_le l _ hn)) hg0).trans
            (mul_le_mul_of_nonneg_right ((hg.span_le b l).trans
              (le_mul_of_one_le_left (hg.weight_nonneg _ _) (le_add_of_nonneg_left (hM 1)))) hε)
        · exact (mul_le_mul_of_nonneg_left (sub_le_self _ (abs_nonneg _)) hg0).trans
            (mul_le_mul (hfar y hy b ⟨l, hn⟩) (hz l _) (norm_nonneg _) hε)
      · intro l; rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hg.weight_sum_le l) (by positivity [hM 1])
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [hCnon, Finset.sum_mul]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset (OrderedFinpartition.atomic k) Finset.univ) fun p _ _ =>
        mul_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg (hM _) hCw) (hlE _))
      refine Finset.sum_le_sum fun p hp => (term p).trans ?_
      have hlt : p.length < k := lt_of_le_of_ne p.length_le fun e =>
        (Finset.mem_erase.1 hp).1 (eq_atomic_of_length_eq p e)
      have hei := Estimates.le_runningMax e (p.length_pos hk) (Nat.le_sub_one_of_lt hlt)
      let Z (i : Fin p.length) (β : F.Site F.depth × Fin 4) := ‖motionComponent α' (p.emb i) β.1 β.2‖
      refine le_trans (b := ∑ b ∈ Fintype.piFinset (fun _ : Fin p.length => fineBonds F),
        runningMax e (k - 1) * ∏ i, Z i (b i)) (Finset.sum_le_sum fun b _ => ?_) ?_
      · exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (he _)
          (inv_le_one_of_one_le₀ (FlatResponseSums.one_le_decayWeight _ hδ (Nat.cast_nonneg _)))).trans hei)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      rw [← Finset.mul_sum, ← (Finset.prod_univ_sum (fun _ : Fin p.length => fineBonds F) Z :), mul_comm]
      refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun i _ => ?_) (hlE _)
      let l := (⟨0, p.partSize_pos i⟩ : Fin (p.partSize i))
      exact (Finset.sum_le_sum (s := fineBonds F) fun β _ => hg.component_le _ (p.emb i) β l (p.partSize_le i)).trans
        (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hg.weight_sum_le _) (hM _))
  have hE0 : 0 ≤ E₁ := by rw [hE₁]; positivity [hM 1]
  rw [bondDeriv_interpolatedBlockExpansion (Y := Y) (fun y hy => (hrow y hy).1)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y hy => (hrow y hy).2).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  rw [mul_assoc Ay]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hAy hE0)) (he k))
    (mul_le_mul_of_nonneg_right hAy (mul_nonneg hCnon0 (hlE (k - 1))))
def axialBondWeight {F : BlockFrame} {k : ℕ} (r : ℝ) (y : F.Site F.depth) (c : Fin k → F.Site F.top × Fin 4)
    (β : F.Site F.depth × Fin 4) (l : Fin k) : ℝ := min 1 (Real.exp (-(r * cellSupDist (enclosingCell β.1) (c l).1)) +
    Real.exp r * Real.exp (-(r * cellSupDist (enclosingCell β.1) (enclosingCell y))))
theorem axialBondWeight_nonneg {F : BlockFrame} {k : ℕ} (r : ℝ) (y : F.Site F.depth)
    (c : Fin k → F.Site F.top × Fin 4) (β : F.Site F.depth × Fin 4) (l : Fin k) : 0 ≤ axialBondWeight r y c β l :=
  le_min zero_le_one (add_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
theorem axialBondWeight_eq_one {F : BlockFrame} {k : ℕ} {r : ℝ} {y : F.Site F.depth}
    {c : Fin k → F.Site F.top × Fin 4} {β : F.Site F.depth × Fin 4} (l : Fin k) (hr : 0 ≤ r)
    (h : cellSupDist (enclosingCell β.1) (enclosingCell y) ≤ 1) : axialBondWeight r y c β l = 1 := min_eq_left (by
  have h1 : (cellSupDist (enclosingCell β.1) (enclosingCell y) : ℝ) ≤ 1 := by exact_mod_cast h
  refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le)
  rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith))
theorem exp_le_axialBondWeight {F : BlockFrame} {k : ℕ} {r : ℝ} (y : F.Site F.depth)
    (c : Fin k → F.Site F.top × Fin 4) (β : F.Site F.depth × Fin 4) (l : Fin k) (hr : 0 ≤ r) :
    Real.exp (-(r * cellSupDist (enclosingCell β.1) (c l).1)) ≤ axialBondWeight r y c β l := by
  exact le_min (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hr (Nat.cast_nonneg _))))
    (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
theorem sum_axialBondWeight_le {F : BlockFrame} {k : ℕ} {r Cr : ℝ} (y : F.Site F.depth)
    (c : Fin k → F.Site F.top × Fin 4) (l : Fin k)
    (hsum : ∀ z : F.Cell, ∑ b ∈ fineBonds F, Real.exp (-(r * cellSupDist (enclosingCell b.1) z)) ≤ Cr) :
    ∑ β ∈ fineBonds F, axialBondWeight r y c β l ≤ Cr * (1 + Real.exp r) := by
  calc _ ≤ ∑ β ∈ fineBonds F, (Real.exp (-(r * cellSupDist (enclosingCell β.1) (c l).1)) +
        Real.exp r * Real.exp (-(r * cellSupDist (enclosingCell β.1) (enclosingCell y)))) :=
        Finset.sum_le_sum fun β _ => min_le_right _ _
    _ = _ + Real.exp r * _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ Cr + Real.exp r * Cr := add_le_add (hsum _)
        (mul_le_mul_of_nonneg_left (hsum _) (Real.exp_pos _).le)
    _ = _ := by ring
def topPerturbations {F : BlockFrame} {j : ℕ} (c : Fin j → F.Site F.top × Fin 4)
    (X : Fin j → imaginaryQuaternions) : Fin j → Perturbation F := fun q => Perturbation.top (c q) (X q)
theorem perturbedVariable_topPerturbations {F : BlockFrame} {j : ℕ} (η : StepVariable (finiteCells F))
    (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions) (τ : Fin j → ℝ) :
    perturbedVariable η (topPerturbations c X) τ = η := by
  simp [perturbedVariable, topPerturbations, Perturbation.variableDirection]
theorem interpolatedExpansion_topPerturbations {F : BlockFrame} {j : ℕ} (s a ρA : ℝ) (m : ℕ) (f : LocalFamily)
    (y : F.Site F.depth) (η : StepVariable (finiteCells F)) (V : F.GaugeField F.top) (c : Fin j → F.Site F.top × Fin 4)
    (X : Fin j → imaginaryQuaternions) : (fun τ : Fin j → ℝ => interpolatedExpansion s a ρA m f y η
      (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X τ) V)) =
      fun τ => ColdStepAtMirrorFrames.subtractTrivial f F y
        (perturbedField s a ρA m V η (topPerturbations c X) τ) := funext fun τ => by
  simp only [interpolatedExpansion, perturbedField, perturbedVariable_topPerturbations]; rfl
theorem norm_interpolatedCoords_le {F : BlockFrame} {s a ρA ρ R : ℝ} {m : ℕ}
    {V : F.GaugeField F.top} {η : StepVariable (finiteCells F)} (hη : ∀ b, ‖η b‖ ≤ ρ)
    (hroom : ∀ d ∈ chordBonds (finiteCells F), ‖interpolatedFrame s a ρA m d V‖ + ρ ≤ R) {x : F.Site F.depth}
    {i : Fin 4} (hd : (x, i) ∈ chordBonds (finiteCells F)) : ‖interpolatedCoords s a ρA m V η x i‖ ≤ R := by
  have h1 : stepCoordinates η x i = toImaginary (η ⟨(x, i), hd⟩) := by simp [stepCoordinates, hd]
  have h2 := hroom _ hd
  simp only [interpolatedCoords]; refine (norm_add_le _ _).trans ?_
  rw [h1, ExponentBoundSteps.norm_toImaginary]; linarith [hη ⟨(x, i), hd⟩]
theorem blockFineSites_bound {F : BlockFrame} {L : ℕ} (hFL : F.blockSide = L)
    (ha : FlatResponseSums.IsAdmissible F) (Y : F.Cell) : ((blockFineSites Y).card : ℝ) ≤ (L : ℝ) ^ 4 := by
  rw [← hFL]; exact_mod_cast FlatResponseSums.card_blockFineSites_le ha Y
theorem two_sqrt_add_three_le {L : ℕ} (hL : 2 ^ 40 ≤ L) : 2 * Real.sqrt L + 3 ≤ L := by
  have h1 : ((2 : ℝ) ^ 40) ≤ L := by exact_mod_cast hL
  have h2 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have h3 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by positivity)
  suffices h4 : (8 : ℝ) ≤ Real.sqrt L by nlinarith
  · exact Real.le_sqrt_of_sq_le (by nlinarith)
structure NearUniformBase (T : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters) (N R : ℕ) (Aq Bv ε₀ : ℝ) : Prop where
  ordered : T.IsOrdered
  L_ge : 2 ^ 40 ≤ T.L
  κ_le : 2 ^ 9 * T.κ ≤ T.chainParams.κ₂
  flat : ∃ (del CS CE D : ℝ) (L₁ : ℕ), FlatResponseSums.FlatConstants T.a del CS CE D L₁ ∧
    L₁ ≤ T.L ∧ T.decayRate ≤ del / 64
  Ct_nonneg : 0 ≤ T.Ct
  n₀_ge : 64 ≤ T.n₀
  ε₀_pos : 0 < ε₀
  block_le : N ≤ T.blockIndex
  R_ge : 4 * N + 8 ≤ R
  far : Real.exp (-(T.decayRate * (T.L * ((R : ℝ) / 4 - 1)))) ≤ ε₀
  side : 2 * R + 2 < T.n₀
  resp : ∀ (F : BlockFrame) (V : F.GaugeField F.top) (Y : F.Cell),
    nearUniformResponseAt T.a T.chainParams.ρA (ε₀ / 4) T.σ R T.L V Y
  small : Aq * (T.Ct * T.σ + T.ballRadius) +
    2 * ((T.Ct * T.σ + T.ballRadius) + 3 * ((R : ℝ) + 1) * (5 / 4 * T.σ)) * Bv ≤ ε₀ / 2
  floor : ∀ x : ℝ, T.coupling ≤ x → frameGapBound T (frameRadius x) ≤ ε₀ / 4
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
theorem abs_interpolatedBlockExpansion_deriv_le_of_nearUniform
    (hgau : gaugeAlongMotionStatement) (hmot : motionAboveFrameStatement) (hsc : FlatCoordinatesScalar)
    {T : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters} {Cz₀ : ℝ}
    (K : ℕ → ℝ) (hK : ∀ k, 0 ≤ K k) (hKb : ∀ k, 16 ^ k * T.chainParams.Kk k ≤ K k) {N R : ℕ} {ε₀ : ℝ}
    (hb : NearUniformBase T N R (Classical.choose (hmot 6 K hK) 0) (8 * Real.sqrt T.L * (K 1 + 1)) ε₀)
    (hdk : InterpolatedFrameDecay T Cz₀)
    (hfr : ∀ (t : ℕ) (x : ℝ), T.coupling ≤ x → InterpolatedFramesControlledAt T t x) (hflat : AxialResponseOfMinimizers)
    {x : ℝ} {t k : ℕ} {e : ℕ → ℝ} {f : LocalFamily} {F : BlockFrame} {V : F.GaugeField F.top} {s : ℝ}
    {η : StepVariable (finiteCells F)} {Y : F.Cell} {c : Fin k → F.Site F.top × Fin 4}
    {X : Fin k → imaginaryQuaternions} (hx : T.coupling ≤ x) (hk3 : 3 ≤ k) (hk6 : k ≤ 6) (he : ∀ j, 0 ≤ e j)
    (hfam : HasBoundedDerivatives T.L t T.n₀ T.σ T.decayRate k e f) (htor : IsCubicTopTorus T.L t T.n₀ F)
    (hcold : IsSmallCurvature (5 / 4 * T.σ) V) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius)
    (hX : AreUnitVectors X) (hN : bondSpan Y c < N) (hnf : IsNearUniformAbout (5 / 4 * T.σ) R V Y)
    {Cnk : ℝ} (hB0 : 0 ≤ 8 * Real.sqrt T.L * (K 1 + 1)) (hbud : ((T.L : ℝ) ^ 4) *
        (k * ε₀ * ((Classical.choose (hgau 6 (Classical.choose (hmot 6 K hK)) (8 * Real.sqrt T.L * (K 1 + 1))
              (Classical.choose_spec (hmot 6 K hK)).1 hB0) 1 + 1) *
            (4 * ((T.L : ℝ) ^ 4 * FlatResponseSums.cellDecaySum T.decayRate) * (1 + Real.exp T.decayRate))) ^ k) ≤
      2⁻¹ ^ 10 / torusDecayFactor T.L T.decayRate N)
    (hCn : ((T.L : ℝ) ^ 4) * (∑ c' : OrderedFinpartition k, ∏ m',
          (Classical.choose (hgau 6 (Classical.choose (hmot 6 K hK)) (8 * Real.sqrt T.L * (K 1 + 1))
              (Classical.choose_spec (hmot 6 K hK)).1 hB0) (c'.partSize m') *
            (4 * ((T.L : ℝ) ^ 4 * FlatResponseSums.cellDecaySum T.decayRate) * (1 + Real.exp T.decayRate)))) *
        torusDecayFactor T.L T.decayRate N ≤ Cnk) :
    |bondDeriv (interpolatedBlockExpansion s T.a T.chainParams.ρA (frameRadius x) f Y η) V c X| ≤
      (2⁻¹ ^ 9 * e k + Cnk * runningMax e (k - 1)) / torusDecayFactor T.L T.decayRate (bondSpan Y c) := by
  set A := Classical.choose (hmot 6 K hK) with hAd
  obtain ⟨hA, hmo⟩ := Classical.choose_spec (hmot 6 K hK); rw [← hAd] at hA hmo
  have hσ := hb.ordered.σ_pos
  obtain ⟨hFL, htt, n, hside, hn⟩ := id htor; subst htt
  have hL2 := hb.L_ge; have hcub : IsLargeCubicTorus F := ⟨n, hb.n₀_ge.trans hn, hside⟩
  have hlow := CentredExpansionNearUniformTopProof.isCubicTorusAbove_of_isCubicTopTorus hb.ordered.odd_L.pos htor
  have hodd : Odd F.blockSide := hFL ▸ hb.ordered.odd_L
  have hpos := htor.extent_ge ((by decide : 1 ≤ 64).trans hb.n₀_ge)
  have hall := ColdStepAtMirrorFrames.blocksCoverLowerLevel F hodd hpos
  have hT (b : F.Site F.depth × Fin 4) : b ∈ fineBonds F := by simp [fineBonds, hall]
  have hchart (d : F.Site F.depth × Fin 4) (hd' : ¬ IsAxialTreeBond d) : d ∈ chordBonds (finiteCells F) := by
      simp [chordBonds, innerBonds, hall, hd']
  have ha := FlatResponseSums.isAdmissible_of hodd hcub
  have hper (j i) : F.period j i ≠ 0 := (ha.period_pos j i).ne'
  set m := frameRadius x with hm; have hκ := hb.ordered.κ_pos
  have hδ : 0 < T.decayRate := show 0 < T.κ / 2 ^ 10 by
    positivity
  have hr : 0 < T.chainParams.κ₂ := by linarith only [hκ, hb.κ_le]
  have hds := hdk x F.depth F V s hx htor hcold hs0 hs1
  have hfb0 : ∀ d : F.Site F.depth × Fin 4,
      interpolatedFrame 0 T.a T.chainParams.ρA m d = stepFrame true T.a T.chainParams.ρA m d := fun d => funext fun V' => by
    simp [interpolatedFrame]
  obtain ⟨hnl, hsm⟩ := (hfr F.depth x hx).single F V s htor hcold hs0 hs1
  have hcold0 : IsSmallCurvature T.σ (interpolatedField s T.a T.chainParams.ρA m V η) :=
    (hsm.small_curvature_nearby η hη).mono (by linarith)
  have hcoldτ : ∀ᶠ τ in 𝓝 (0 : Fin k → ℝ),
      IsSmallCurvature T.σ (interpolatedField s T.a T.chainParams.ρA m (leftTranslate (bondSpread c X τ) V) η) :=
    letI : Finite (F.Site F.top) := F.finite_site_of_neZero_period fun i => ⟨hper F.top i⟩
    (ColdStepAtMirrorFrames.eventually_isSmallCurvature_of_bondSpread hcold c X).mono fun τ hτ =>
      (((hfr F.depth x hx).single F _ s htor hτ hs0 hs1).2.small_curvature_nearby η hη).mono (by linarith)
  have hρ1 : T.chainParams.ρA ≤ 1 := hb.ordered.chain_admissible.classical.1.2.1
  set q : ℝ := T.Ct * T.σ + T.ballRadius with hqd
  have hρ0 := ColdStepAtMirrorFrames.StepParameters.ballRadius_nonneg_of hσ.le
  have hq0 : 0 ≤ q := add_nonneg (mul_nonneg hb.Ct_nonneg hσ.le) hρ0
  have habove (x') (i) (ht : ¬ IsAxialTreeBond (x', i)) : ‖interpolatedCoords s T.a T.chainParams.ρA m V η x' i‖ ≤ q :=
    norm_interpolatedCoords_le hη (fun d hd => add_le_add (hsm.norm_le d hd) le_rfl) (hchart _ ht)
  obtain ⟨α, hα0, hαs, htree, hαe, hαp, hfirst⟩ :=
    hmo F s T.a T.chainParams.ρA T.chainParams.κ₂ m k V η (topPerturbations c X) (hper F.depth) hr.le hchart
    (fun _ _ ht => (norm_interpolatedCoords_le hη hsm.norm_add_le (hchart _ ht)).trans hρ1)
    (fun d h => (hds d h).2.1) (fun d h k' c' X' h1 hX' => ((hds d h).2.2 k' c' X' h1 hX').trans
    (mul_le_mul_of_nonneg_right (hKb k') (Real.exp_pos _).le)) (fun l => hX l)
  simp only [perturbedVariable_topPerturbations] at hαe
  let Wf : Fin k → LevelForm F F.depth := fun l => minimizerResponse T.a T.chainParams.ρA (c l) (X l)
  choose Bc hB1 hB2 using fun l => hflat T.a hb.ordered.one_le_a T.L hb.ordered.odd_L
    T.chainParams hb.ordered.chain_admissible F (c l) (X l) hFL hcub (hX l)
  have hS : flatResponseSum T.decayRate Y Wf ≤
      (F.blockSide : ℝ) ^ (-(1 / 4 : ℝ)) / torusDecayFactor F.blockSide T.decayRate (bondSpan Y c) := by
    obtain ⟨del, CS, CE, D, L₁, hF3, hL₁, hδ₁⟩ := hb.flat
    rw [FlatResponseSums.blockSide_rpow_neg_quarter]
    have h := FlatResponseSums.multilinear_sum_le hF3 F T.decayRate Y k c Bc Wf (by omega) hk6 hodd
      (by rw [hFL]; exact hL₁) hcub hδ hδ₁ hB1 hB2
    rwa [if_neg (show k ≠ 2 by omega)] at h
  rw [hFL] at hS
  have hWtree : ∀ l (b : F.Site F.depth × Fin 4), IsAxialTreeBond b → Wf l b.1 b.2 = 0 := fun l b ht =>
    (hB2 l).vanishes_on_tree b ht
  have hflatcold : IsSmallCurvature (5 / 4 * T.σ) (uniformField F F.top) :=
    YangMills.Construction.ColdStepAtMirrorFrames.uniformField_small (by positivity)
  have hread (l) (z) (i) : Wf l z i • X l =
      bondDeriv (torusCoordinate T.a T.chainParams.ρA (z, i)) (uniformField F F.top) ![c l] ![X l] +
      (if IsCrossingBond (z, i) ∧ c l = (enclosingCell z, i) then X l else 0) := by
    have hscalar := (hsc T.a T.L T.chainParams hb.ordered.odd_L hb.ordered.chain_admissible F (z, i) (c l) (X l) ⟨hFL, hcub⟩ (hX l)).2
    simp only [Wf, minimizerResponse, add_smul]; rw [← hscalar]
    have eq : c l = (enclosingCell z, i) ↔ enclosingCell z = (c l).1 ∧ i = (c l).2 := eq_comm.trans Prod.ext_iff
    simp only [eq, ite_smul, one_smul, zero_smul]
  have hWm (l) (z) (i) : |Wf l z i| ≤ K 1 + 1 := by
    by_cases ht : IsAxialTreeBond (z, i)
    · rw [hWtree l (z, i) ht, abs_zero]; exact add_nonneg (hK 1) zero_le_one
    have h1 := (hdk x F.depth F (uniformField F F.top) 0 hx htor hflatcold le_rfl zero_le_one
      (z, i) (hchart (z, i) ht)).2.2 1 ![c l] ![X l] le_rfl (fun j => by fin_cases j; exact hX l)
    rw [hfb0] at h1
    rw [show |Wf l z i| = ‖Wf l z i • X l‖ by rw [norm_smul, hX, mul_one, Real.norm_eq_abs], hread]
    refine (norm_add_le _ _).trans (add_le_add (h1.trans ?_) ?_)
    · exact (mul_le_mul (hKb 1) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg hr.le (Nat.cast_nonneg _)))) (Real.exp_pos _).le (hK 1)).trans_eq (mul_one _)
    · split <;> simp [hX l]
  have hsq : 2 * Real.sqrt F.blockSide + 3 ≤ F.blockSide := two_sqrt_add_three_le (by rw [hFL]; exact hL2)
  have hsideR (i) : 2 * R + 2 < F.extent i := by simpa only [hside i] using! hb.side.trans_le hn
  set ε₃ : ℝ := q + 3 * ((R : ℝ) + 1) * (5 / 4 * T.σ) with hε₃d; have hε₃0 : 0 ≤ ε₃ := by positivity
  have hε₀ := hb.ε₀_pos; have hε₁0 : 0 ≤ ε₀ / 4 + ε₀ / 4 := by positivity
  set Bv : ℝ := 8 * Real.sqrt T.L * (K 1 + 1) with hBv
  have hε' : A 0 * q + (ε₀ / 4 + ε₀ / 4) + 2 * ε₃ * Bv ≤ ε₀ := by
    have hs : A 0 * q + 2 * ε₃ * Bv ≤ ε₀ / 2 := hb.small; linarith only [hs]
  have hrate : T.decayRate ≤ T.chainParams.κ₂ := by change T.κ / 2 ^ 10 ≤ _; linarith only [hκ, hb.κ_le]
  have hcsum (z : F.Cell) : ∑ b ∈ fineBonds F, Real.exp (-(T.decayRate * cellSupDist (enclosingCell b.1) z)) ≤
        4 * ((T.L : ℝ) ^ 4 * FlatResponseSums.cellDecaySum T.decayRate) := by
    simpa only [hFL] using FlatResponseSums.sum_exp_fineBonds_le z T.decayRate ha hδ
  set M := Classical.choose (hgau 6 A Bv hA hB0) with hMd
  obtain ⟨hM, hgau'⟩ := Classical.choose_spec (hgau 6 A Bv hA hB0); rw [← hMd] at hM hgau'
  have hR0 : 0 < Real.sqrt F.blockSide := Real.sqrt_pos.2 (by exact_mod_cast hodd.pos)
  set Cw : ℝ := 4 * ((T.L : ℝ) ^ 4 * FlatResponseSums.cellDecaySum T.decayRate) * (1 + Real.exp T.decayRate) with hCwd
  have hCw0 : 0 ≤ Cw := by positivity [FlatResponseSums.cellDecaySum_pos hδ]
  let Nr : F.Site F.depth → F.Site F.depth × Fin 4 → Prop :=
    fun y β => 4 * cellSupDist (enclosingCell β.1) (enclosingCell y) ≤ R
  have hGauged (y) (hy : y ∈ blockFineSites Y) : ∃ α' ψ ω,
      AxialGaugedMotion s T.a T.chainParams.ρA m V η α y Wf M Cw ε₀ T.decayRate (Nr y) α' ψ ω := by
    have hyY : enclosingCell y = Y := (Finset.mem_filter.1 hy).2
    have hnear1 : ∀ l (β : F.Site F.depth × Fin 4), Nr y β → ¬ IsAxialTreeBond β →
        ‖bondResponse s T.a T.chainParams.ρA m V (c l) (X l) β.1 β.2 - Wf l β.1 β.2 • X l‖ ≤ ε₀ / 4 + ε₀ / 4 := by
      rintro l ⟨x', i⟩ hN' ht; have hd := hchart _ ht
      have h1 : 4 * cellSupDist Y (enclosingCell x') ≤ R := by rwa [FlatResponseSums.cellSupDist_comm Y, ← hyY]
      have h2 : 4 * cellSupDist Y (c l).1 ≤ R := by
        have h3 : cellSupDist Y (c l).1 ≤ bondSpan Y c := bondSpan_ge_siteSupDist Y c l
        have := hb.R_ge; omega
      have hresp := hb.resp F V Y ⟨hFL, hcub⟩ hsideR hcold hnf (x', i) (c l) (X l) hd h1 h2 (hX l)
      have hfr := interpolatedFrame_response_le hnl hd (hX l) (hb.floor x hx) hresp
      rw [hread, bondResponse, ← Matrix.vec_single_eq_const (c l), ← Matrix.vec_single_eq_const (X l),
        add_sub_add_right_eq_sub]
      exact hfr
    have hnear3 : ∀ β : F.Site F.depth × Fin 4, Nr y β →
        ‖((interpolatedField s T.a T.chainParams.ρA m V η β.1 β.2 : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ ε₃ := by
      rintro ⟨x', i⟩ hN'; have hd4 : 4 * cellSupDist (enclosingCell x') (enclosingCell y) ≤ R := hN'
      have hdR : cellSupDist Y (enclosingCell x') + 1 ≤ R := by
        rw [FlatResponseSums.cellSupDist_comm Y, ← hyY]
        have := hb.R_ge; omega
      have h := ColdStepAtMirrorFrames.chartedField_near_one F (interpolatedCoords s T.a T.chainParams.ρA m V η) V Y q (5 / 4 * T.σ) R (x', i)
        hsideR hq0 (by positivity) hnf (fun b' hb' => habove b'.1 b'.2 hb') hdR
      rw [hε₃d]
      exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr (Nat.le_of_lt hdR)) le_rfl)
          (by norm_num)) (by positivity)))
    let φ : Fin k → F.Site F.depth → ℝ := fun l => axialGaugeFunction (Real.sqrt F.blockSide) y (Wf l)
    let ψ : Fin k → F.Site F.depth → imaginaryQuaternions := fun l z => -(φ l z • X l)
    let ω : F.Site F.depth × Fin 4 → Fin k → ℝ := axialBondWeight T.decayRate y c
    have hφ (l z) : |φ l z| ≤ Bv := by
      rw [hBv, ← hFL]
      exact FlatResponseSums.abs_cutoff_primitive_le hR0 ((abs_nonneg _).trans (hWm l 0 0))
        y (Wf l) z (fun _ x _ i => hWm l x i)
    have hψn (l z) : ‖ψ l z‖ = |φ l z| := by
      simp only [ψ]; rw [norm_neg, norm_smul, hX l, mul_one, Real.norm_eq_abs]
    have hnz (l) (z) (h : φ l z ≠ 0) : (siteSupDist z y : ℝ) < 2 * Real.sqrt F.blockSide := by
      refine lt_of_not_ge fun hc => h ?_
      simp only [φ, axialGaugeFunction, smoothCutoff_eq_zero hR0 hc, zero_mul]
    -- The same bond weight controls either endpoint, since they are one step apart.
    have hψ (x) (i) (l) : ‖ψ l x‖ ≤ Bv * ω (x, i) l ∧ ‖ψ l (x + unitStep F.depth i)‖ ≤ Bv * ω (x, i) l := by
      have endpoint (z) (hz : siteSupDist x y ≤ siteSupDist z y + 1) : ‖ψ l z‖ ≤ Bv * ω (x, i) l := by
        rw [hψn]; by_cases h : φ l z = 0
        · rw [h, abs_zero]; exact mul_nonneg hB0 (axialBondWeight_nonneg _ y c (x, i) l)
        have hd : (siteSupDist x y : ℝ) ≤ siteSupDist z y + 1 := by exact_mod_cast hz
        have hc := cellSupDist_le_one_of_near (x := x) (y := y) (R := Real.sqrt F.blockSide)
          ha (by linarith only [hsq]) (by linarith only [hd, hnz l z h])
        rw [show ω (x, i) l = 1 from axialBondWeight_eq_one l hδ.le hc, mul_one]; exact hφ l z
      refine ⟨endpoint x (Nat.le_succ _), endpoint _ ?_⟩
      have hu := NearFlatCutoff.siteSupDist_add_unitStep_le hcub (by omega) x i
      rw [FlatResponseSums.siteSupDist_comm] at hu; rw [Nat.add_comm]
      exact (LumpContours.FrameDistance.supDist_triangle x (x + unitStep F.depth i) y).trans (Nat.add_le_add hu le_rfl)
    obtain ⟨α', h0, hs, ht, hf, hp⟩ := hgau' F F.depth k (interpolatedField s T.a T.chainParams.ρA m V η) α ψ
      (fun x i l => ω (x, i) l) (hper F.depth) hα0 hαs
      (fun x i l => axialBondWeight_nonneg T.decayRate y c (x, i) l) (fun x i l => min_le_left _ _)
      (fun q' e' x i l hq' => (hαp q' e' x i l hq').trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 (neg_le_neg
          (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)))).trans
            (exp_le_axialBondWeight y c (x, i) (e' l) hδ.le)) (hA q'))) hψ
    have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ (6 : ℕ) := by exact_mod_cast hk6
    refine ⟨α', ψ, ω, ?_⟩
    refine { at_zero := h0, smooth := fun x b => (hs x b).of_le hk', gauge_eq := ht,
             weight_nonneg := fun β l => axialBondWeight_nonneg T.decayRate y c β l,
             component_le := fun q' e' β l hq' => hp q' e' β.1 β.2 l (hq'.trans hk6),
             span_le := ?_, weight_sum_le := fun l => ?_, first_order_le := ?_ }
    · intro b l
      refine le_min (inv_le_one_of_one_le₀ (FlatResponseSums.one_le_decayWeight _ hδ.le (Nat.cast_nonneg _))) ?_
      refine (Estimates.inv_decayWeight_le_exp _ _).trans (le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le))
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      have hd : cellSupDist (enclosingCell (b l).1) (enclosingCell y) ≤ bondSpan y b + 1 := by
        apply Nat.le_of_mul_le_mul_left _ hodd.pos; rw [Nat.mul_add, Nat.mul_one]
        exact (cellSupDist_le_bondSpan b l ha).trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hodd.pos) _)
      have hd' : (cellSupDist (enclosingCell (b l).1) (enclosingCell y) : ℝ) ≤ bondSpan y b + 1 := by
        exact_mod_cast hd
      nlinarith only [mul_le_mul_of_nonneg_left hd' hδ.le]
    · exact sum_axialBondWeight_le y c l hcsum
    · rintro l ⟨x, i⟩ hNr; have hfo := hf (by norm_num) l x i
      have hb := norm_gauged_first_order_le (Wv := Wf l x i) (φ₁ := φ l x) (φ₂ := φ l (x + unitStep F.depth i))
        (Z := motionComponent α (fun _ : Fin 1 => l) x i) (X := X l) (Zg := motionComponent α'
        (fun _ : Fin 1 => l) x i) (interpolatedField s T.a T.chainParams.ρA m V η x i) hfo (hX l)
      have hA0 := hA 0
      have hZ : ‖motionComponent α (fun _ : Fin 1 => l) x i - Wf l x i • X l‖ ≤ A 0 * q + (ε₀ / 4 + ε₀ / 4) := by
        by_cases htb : IsAxialTreeBond (x, i)
        · have hz : (fun τ => α τ x i) = fun _ => 0 := funext fun τ => htree x i htb τ
          have h1 : motionComponent α (fun _ : Fin 1 => l) x i = 0 := by
            simp only [motionComponent]
            rw [hz, iteratedFDeriv_const_of_ne (by norm_num)]; rfl
          rw [h1, hWtree l (x, i) htb]
          simpa only [zero_smul, sub_zero, norm_zero] using! add_nonneg (mul_nonneg hA0 hq0) hε₁0
        · exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
                ((hfirst l (c l) (X l) x i (by norm_num) rfl htb).trans
                  (mul_le_mul_of_nonneg_left (habove x i htb) hA0))
                (hnear1 l (x, i) hNr htb))
      have hlast := mul_le_mul (mul_le_mul_of_nonneg_left (hnear3 (x, i) hNr) (by norm_num : (0 : ℝ) ≤ 2))
        (hφ l (x + unitStep F.depth i)) (abs_nonneg _) (mul_nonneg (by norm_num) hε₃0)
      have hid : Wf l x i + (φ l (x + unitStep F.depth i) - φ l x) =
          localAxialGauge (Real.sqrt F.blockSide) y (Wf l) x i := rfl
      rw [hid] at hb
      show ‖motionComponent α' (fun _ : Fin 1 => l) x i‖ ≤ _; linarith only [hb, hZ, hlast, hε']
  have hfar : ∀ y ∈ blockFineSites Y, ∀ b : Fin k → F.Site F.depth × Fin 4, (∃ l, ¬ Nr y (b l)) →
      (torusDecayFactor T.L T.decayRate (bondSpan y b))⁻¹ ≤ ε₀ := by
    rintro y _ b ⟨l, hl⟩
    have h1 : (R : ℝ) < 4 * cellSupDist (enclosingCell (b l).1) (enclosingCell y) := by
      exact_mod_cast (not_le.1 hl : R < 4 * cellSupDist (enclosingCell (b l).1) (enclosingCell y))
    have h2 := inv_torusDecayFactor_le_of_far (F := F) (δ := T.decayRate) (R := (R : ℝ)) (y := y) hδ.le ha b l h1
    rw [hFL] at h2; exact h2.trans hb.far
  have hbb := abs_interpolatedBlockExpansion_deriv_le (k := k) (c := c) (X := X) hFL
    (by omega) hfam hlow he hδ.le (hper F.depth) hT hcold0 hcoldτ α hαe Wf M Nr hM hCw0 hε₀.le
    (blockFineSites_bound hFL ha Y) hGauged hfar
  set G := torusDecayFactor T.L T.decayRate (bondSpan Y c) with hG
  set GN := torusDecayFactor T.L T.decayRate N with hGN
  have hG0 : 0 < G := torusDecayFactor_positive _ _ _
  have hGle : G ≤ GN := torusDecayFactor_mono_of_nonneg _ hδ.le (Nat.cast_nonneg _) (by exact_mod_cast hN.le)
  have hS' : flatResponseSum T.decayRate Y Wf ≤ 2⁻¹ ^ 10 / G :=
    hS.trans (div_le_div_of_nonneg_right (ExpansionTransport.rpow_neg_quarter_le hL2) hG0.le)
  have hbud' := hbud.trans (div_le_div_of_nonneg_left (by positivity) hG0 hGle)
  have hAy0 : 0 ≤ (T.L : ℝ) ^ 4 := by positivity
  have hCnon0 : 0 ≤ ∑ c' : OrderedFinpartition k, ∏ m', (M (c'.partSize m') * Cw) :=
    Finset.sum_nonneg fun c' _ => Finset.prod_nonneg fun m' _ => mul_nonneg (hM _) hCw0
  have hCn' : ((T.L : ℝ) ^ 4) * (∑ c' : OrderedFinpartition k, ∏ m', (M (c'.partSize m') * Cw)) ≤
      Cnk / G := (le_div_iff₀ hG0).mpr ((mul_le_mul_of_nonneg_left hGle (mul_nonneg hAy0 hCnon0)).trans hCn)
  have leading := mul_le_mul_of_nonneg_left (add_le_add hS' hbud') (he k)
  have lower := mul_le_mul_of_nonneg_right hCn' (Estimates.runningMax_nonneg e (k - 1))
  exact hbb.trans ((add_le_add leading lower).trans_eq (by ring))
open Filter in
theorem eventuallyInParameters_nearUniformBase (hresp : DerivsNearUniformTop) (hfl : frameRadiusGrowthStatement)
    (hF3 : FlatResponseSumBounds)
    (Nf : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters → ℕ) (Aq Bv ε₀ : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters → ℝ)
    (hAq : ∀ T, 0 ≤ Aq T) (hBv : ∀ T, 0 ≤ Bv T) (hε₀ : ∀ T, 0 < ε₀ T) :
    EventuallyInParameters fun T => ∃ R, NearUniformBase T (Nf (rateParameters T)) R
      (Aq (rateParameters T)) (Bv (rateParameters T)) (ε₀ (rateParameters T)) := fun a ha => by
  obtain ⟨del, CS, CE₀, D₀, L₁, hflat⟩ := hF3 a ha; refine ⟨max (2 ^ 40) L₁, fun L hodd hL c hc => ?_⟩
  obtain ⟨hL40, hL₁⟩ := max_le_iff.mp hL; have hδ₂ : 0 < c.δ₂ := hc.classical.1.2.2.2.1
  have hκ₂ : 2 ^ 6 * c.δ₂ ≤ c.κ₂ := hc.classical.1.2.2.2.2.1; have hκp : 0 < c.κ₂ := by nlinarith
  have hdp := hflat.rate_pos
  refine ⟨0, fun Ct hCt => ⟨min (c.κ₂ / 2 ^ 9) (del * 2 ^ 10 / 64), lt_min (by positivity) (by positivity),
    fun κ hκ hκ₀ => ?_⟩⟩
  let T₀ : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters := ⟨a, L, c, Ct, κ, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have hε := hε₀ T₀; refine ⟨1, one_pos, fun η₃ hη₃ hη₁ _ => ⟨Nf T₀, fun nss hblock => ?_⟩⟩
  obtain ⟨R₀, hR₀⟩ := hresp a L c ha hodd hc (ε₀ T₀ / 4) (by positivity)
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℕ, ∀ R : ℕ, R₁ ≤ R → Real.exp (-(κ / 2 ^ 10 * ((L : ℝ) * ((R : ℝ) / 4 - 1)))) ≤ ε₀ T₀ := by
    have grows : Tendsto (fun R : ℕ => (R : ℝ) / 4 - 1) atTop atTop := by
      simp only [sub_eq_add_neg]
      exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
    apply eventually_atTop.mp
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((grows.const_mul_atTop (by exact_mod_cast hodd.pos : (0 : ℝ) < L)).const_mul_atTop
        (by positivity : (0 : ℝ) < κ / 2 ^ 10))).eventually (ge_mem_nhds hε)
  set N := Nf T₀ with hN; let R : ℕ := max R₀ (max R₁ (4 * N + 8))
  obtain ⟨hRR₀, ⟨hRR₁, hRN⟩⟩ := (max_le_iff.mp (le_rfl : R ≤ R)).imp id max_le_iff.mp
  obtain ⟨σ₁, hσ₁, hre⟩ := hR₀ R hRR₀
  set D : ℝ := Aq T₀ * (Ct + 1 / 64) + 2 * ((Ct + 1 / 64) + 3 * ((R : ℝ) + 1) * (5 / 4)) * Bv T₀ with hD
  have hCt0 : 0 ≤ Ct := hCt; have hD0 : 0 ≤ D := by positivity [hAq T₀, hBv T₀]
  refine ⟨min σ₁ (ε₀ T₀ / (2 * (D + 1))), lt_min hσ₁ (by positivity), fun σ hσ hσ' p hp => ?_⟩
  refine ⟨0, fun Cs hCs E hE => ⟨max 64 (2 * R + 3), fun n₀ hn₀ => ⟨0, fun CE _ => ?_⟩⟩⟩
  obtain ⟨y₁, hy₁, hy⟩ := hfl (Ct * 4 / ε₀ T₀ + 1) (c.δ₂ / 4) (by positivity) (by positivity)
  refine ⟨y₁, fun y hyy => ⟨R, ?_⟩⟩; have hσ₂ := (le_min_iff.mp hσ').2
  obtain ⟨hn64, hnR⟩ := max_le_iff.mp hn₀
  refine
    { ordered := ⟨ha, hodd, hc, hκ, hη₃, hη₁, hσ, hp, hE⟩
      L_ge := hL40
      κ_le := ?_
      flat := ⟨del, CS, CE₀, D₀, L₁, hflat, hL₁, ?_⟩
      Ct_nonneg := hCt0
      n₀_ge := hn64
      ε₀_pos := hε
      block_le := hblock
      R_ge := hRN
      far := hR₁ R hRR₁
      side := show 2 * R + 2 < n₀ by omega
      resp := fun F V Y => hre _ F V Y hσ (hσ'.trans (min_le_left _ _))
      small := ?_
      floor := ?_ }
  · change 2 ^ 9 * κ ≤ c.κ₂
    rw [mul_comm, ← le_div_iff₀ (by positivity)]; exact hκ₀.trans (min_le_left _ _)
  · change κ / 2 ^ 10 ≤ del / 64
    rw [div_le_iff₀ (by positivity)]; exact (hκ₀.trans (min_le_right _ _)).trans_eq (by ring)
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hσ₂ hD0).trans ?_)
    · change Aq T₀ * (Ct * σ + σ / 64) + 2 * ((Ct * σ + σ / 64) + 3 * ((R : ℝ) + 1) * (5 / 4 * σ)) * Bv T₀ = D * σ
      rw [hD]; ring
    change D * (ε₀ T₀ / (2 * (D + 1))) ≤ ε₀ T₀ / 2
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  · intro x hx; have hxy : y₁ ≤ x := hyy.trans hx
    have hx1 : 1 ≤ x := hy₁.trans hxy; obtain ⟨h1, -⟩ := hy x hxy
    show Ct * Real.exp (-(c.δ₂ / 4 * frameRadius x)) ≤ ε₀ T₀ / 4
    rw [le_div_iff₀ (by norm_num), ← div_le_one hε, mul_right_comm, mul_div_right_comm]
    exact le_trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx1))) (Real.exp_pos _).le) h1
end TopOrderNearBlock

open TopOrderNearBlock (topPerturbations norm_interpolatedCoords_le interpolatedExpansion_topPerturbations
  bondDeriv_interpolatedBlockExpansion blockFineSites_bound eventuallyInParameters_nearUniformBase
  abs_interpolatedBlockExpansion_deriv_le_of_nearUniform)
namespace TransportBounds
theorem exists_decay_threshold (A κ : ℝ) (L : ℕ) (hκ : 0 < κ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    A * Real.exp (-(2 ^ 7 * κ * n)) * torusDecayFactor L (κ / 2 ^ 10) n ≤ 2⁻¹ ^ 10 := by
  exact eventually_const_mul_exp_neg_mul_torusDecayFactor_le L A (δ := κ / 2 ^ 10) (c := 2 ^ 7 * κ)
    (by nlinarith) (by norm_num)
end TransportBounds
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
open TransportBounds in
open YangMills.Construction.ContourKernels (perturbationList perturbationCells_perturbationList isUnit_perturbationList) in
open YangMills.Construction.ContourKernels.DerivativeBounds (jointDisplacement_eq) in
theorem transportBoundsStatement_proof (hB : boundAlongPerturbationsStatement)
    (hD : interpolatedFrameDecayStatement) (hFr : interpolatedFramesControlled) (hgau : gaugeAlongMotionStatement)
    (hmot : motionAboveFrameStatement) (hsc : FlatCoordinatesScalar) (hF3 : FlatResponseSumBounds)
    (hflat : AxialResponseOfMinimizers) (hresp : DerivsNearUniformTop) (hAx : AxialGaugeBondBound)
    (hfl : frameRadiusGrowthStatement) (hrow : GaugeCovarianceOfFrame) : transportBoundsStatement := by
  let K : ColdStepAtMirrorFrames.StepParameters → ℕ → ℝ := fun T k => |16 ^ k * T.chainParams.Kk k|
  -- Choose a single cutoff for the far-field decay and near-field contraction.
  let Cond : ColdStepAtMirrorFrames.StepParameters → Prop := fun T =>
    0 < T.κ ∧ 2 ^ 9 * T.κ ≤ T.chainParams.κ₂ ∧ Odd T.L ∧ 2 ^ 40 ≤ T.L
  have hBex := fun (T : ColdStepAtMirrorFrames.StepParameters) (h : Cond T) =>
    hB (K T) T.chainParams.κ₂ T.κ T.L (fun _ => abs_nonneg _) h.1 h.2.1 h.2.2.1 h.2.2.2
  let Cb : ColdStepAtMirrorFrames.StepParameters → ℝ := fun T => if h : Cond T then Classical.choose (hBex T h) else 1
  have hCb0 (T) : 0 < Cb T := by
    if h : Cond T then ?pos else simp [Cb, dif_neg h]
    · simpa only [Cb, dif_pos h] using! (Classical.choose_spec (hBex T h)).1
  let Ay : ColdStepAtMirrorFrames.StepParameters → ℝ := fun T => (T.L : ℝ) ^ 4
  let Nf : ColdStepAtMirrorFrames.StepParameters → ℕ := fun T =>
    if h : 0 < T.κ then Classical.choose (exists_decay_threshold (Ay T * Cb T) T.κ T.L h) else 0
  have hK (T k) : 0 ≤ K T k := abs_nonneg _
  let Bv : ColdStepAtMirrorFrames.StepParameters → ℝ := fun T => 8 * Real.sqrt T.L * (K T 1 + 1)
  have hBv0 (T) : 0 ≤ Bv T := by positivity [hK T 1]
  let A : ColdStepAtMirrorFrames.StepParameters → ℕ → ℝ := fun T => Classical.choose (hmot 6 (K T) (hK T))
  have hA : ∀ T q, 0 ≤ A T q := fun T => (Classical.choose_spec (hmot 6 (K T) (hK T))).1
  let M : ColdStepAtMirrorFrames.StepParameters → ℕ → ℝ := fun T => Classical.choose (hgau 6 (A T) (Bv T) (hA T) (hBv0 T))
  let Cw : ColdStepAtMirrorFrames.StepParameters → ℝ := fun T =>
    4 * ((T.L : ℝ) ^ 4 * FlatResponseSums.cellDecaySum T.decayRate) * (1 + Real.exp T.decayRate)
  let Cnon : ColdStepAtMirrorFrames.StepParameters → ℕ → ℝ := fun T k =>
    ∑ c' : OrderedFinpartition k, ∏ m', (M T (c'.partSize m') * Cw T)
  let Ck : ColdStepAtMirrorFrames.StepParameters → ℕ → ℝ := fun T k =>
    |Ay T * Cnon T k * torusDecayFactor T.L T.decayRate (Nf T)| + 1
  refine ⟨Cb, Ck, hCb0, fun T k => add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos, ?_⟩

  -- Bound all orders through six by the same budget when choosing ε₀.
  let cost (T : ColdStepAtMirrorFrames.StepParameters) (k : ℕ) := Ay T * (k * ((M T 1 + 1) * Cw T) ^ k)
  let budget (T) := (∑ k ∈ Finset.range 7, |cost T k|) + 1
  have hbudget (T) : 0 < budget T := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) one_pos
  let GN : ColdStepAtMirrorFrames.StepParameters → ℝ := fun T => torusDecayFactor T.L T.decayRate (Nf T)
  have hGN (T) : 0 < GN T := torusDecayFactor_positive T.L T.decayRate (Nf T)
  let ε₀ (T) := 2⁻¹ ^ 10 / GN T / budget T; have hε₀ (T) : 0 < ε₀ T := by positivity [hGN T, hbudget T]
  have base := eventuallyInParameters_nearUniformBase hresp hfl hF3 Nf (fun T => A T 0) Bv ε₀ (fun T => hA T 0) hBv0 hε₀

  obtain ⟨Cz, -, hD'⟩ := hD; apply eventuallyInParameters_iff.mpr
  filter_upwards [eventuallyInParameters_iff.mp hD',
    eventuallyInParameters_iff.mp hFr, eventuallyInParameters_iff.mp base] with T hd hfr hbase
  obtain ⟨R, hb⟩ := hbase
  intro x t k e f F V s η hx hk3 hk6 he hfam htor hcold hs0 hs1 hη; set T' := rateParameters T with hT'
  have hcond : Cond T' := ⟨hb.ordered.κ_pos, hb.κ_le, hb.ordered.odd_L, hb.L_ge⟩
  have hspec := Classical.choose_spec (hBex T' hcond)
  have hCbe : Cb T' = Classical.choose (hBex T' hcond) := dif_pos hcond; rw [← hCbe] at hspec
  have hκ : 0 < T.κ := hb.ordered.κ_pos; obtain ⟨hFL, htt, n, hside, hn⟩ := id htor
  subst htt; have hcub : IsLargeCubicTorus F := ⟨n, hb.n₀_ge.trans hn, hside⟩
  have hlow := CentredExpansionNearUniformTopProof.isCubicTorusAbove_of_isCubicTopTorus hb.ordered.odd_L.pos htor
  have hodd : Odd F.blockSide := hFL ▸ hb.ordered.odd_L
  have ha := FlatResponseSums.isAdmissible_of hodd hcub
  have hchart d := (ColdStepAtMirrorFrames.blocksCoverLowerLevel.mem_chordBonds_iff hodd
    (htor.extent_ge ((by decide : 1 ≤ 64).trans hb.n₀_ge)) d).mpr
  set m := frameRadius x with hm; have hdk := hd x F.depth F V s hx htor hcold hs0 hs1
  have hsm := ((hfr F.depth x hx).single F V s htor hcold hs0 hs1).2; have hσ := hb.ordered.σ_pos
  have hcold0 : IsSmallCurvature T.σ (interpolatedField s T.a T.chainParams.ρA m V η) :=
    (hsm.small_curvature_nearby η hη).mono (by linarith)
  have hρ1 : T.chainParams.ρA ≤ 1 := hb.ordered.chain_admissible.classical.1.2.1
  -- Apply the perturbation estimate once to both bulk and top derivatives.
  have U (p : ℕ) (w : Fin p → Perturbation F) (y : F.Site F.depth) (hu : ∀ l, (w l).IsUnit) :=
    hspec.2 F T.n₀ k p m T.σ s T.a T.chainParams.ρA e f V η w y hFL hcub hlow hk6 he hfam hcold0
    (fun _ _ h => (norm_interpolatedCoords_le hη hsm.norm_add_le (hchart _ h)).trans hρ1)
    (fun d h => (hdk d h).2.1) (fun d h k' c' X' h1 hX => ((hdk d h).2.2 k' c' X' h1 hX).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)) hu
  have hlE : ∀ j, 0 ≤ runningMax e j := fun j => Estimates.runningMax_nonneg e j
  have hC0 := hCb0 T'

  have far (Y : F.Cell) (j : ℕ) (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions)
      (hj : 1 ≤ j) (hjk : j ≤ k) (hX : AreUnitVectors X) (hn : Nf T' ≤ bondSpan Y c) :
      |bondDeriv (interpolatedBlockExpansion s T.a T.chainParams.ρA m f Y η) V c X| ≤
        2⁻¹ ^ 10 * runningMax e j / torusDecayFactor T.L T.decayRate (bondSpan Y c) := by
    have hunit (l) : (topPerturbations c X l).IsUnit := hX l
    have hsmooth (y) : ContDiffAt ℝ j (fun τ : Fin j → ℝ =>
        interpolatedExpansion s T.a T.chainParams.ρA m f y η (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X τ) V)) 0 := by
      rw [interpolatedExpansion_topPerturbations]; exact (U j _ y hunit).1.of_le (by exact_mod_cast hjk)
    set n := bondSpan Y c
    have hterm (y) (hy : y ∈ blockFineSites Y) :
        |bondDeriv (interpolatedExpansion s T.a T.chainParams.ρA m f y η) V c X| ≤
          Cb T' * runningMax e j * Real.exp (-(2 ^ 7 * T.κ * n)) := by
      rw [bondDeriv, interpolatedExpansion_topPerturbations]
      refine ((U j _ y hunit).2 hj hjk).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_
          (by positivity : 0 ≤ 2 ^ 7 * T.κ)))) (mul_nonneg hC0.le (hlE j)))
      rw [(Finset.mem_filter.1 hy).2]
      exact_mod_cast _root_.YangMills.Construction.Interpolation.bondSpan_le_cellSetDiameter (c := c)
        (Finset.mem_insert_self Y (perturbationCells (topPerturbations c X)))
        (fun i => Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))
    have hcard : ((blockFineSites Y).card : ℝ) ≤ Ay T' := blockFineSites_bound hFL ha Y
    rw [bondDeriv_interpolatedBlockExpansion (Y := Y) (fun y _ => hsmooth y)]
    refine (CellCounting.abs_sum_le_mul_of_card_le hcard
      (mul_nonneg (mul_nonneg hC0.le (hlE j)) (Real.exp_pos _).le) hterm).trans ?_
    have hκ' : 0 < T'.κ := hκ
    have hNe : Nf T' = Classical.choose (exists_decay_threshold (Ay T' * Cb T') T'.κ T'.L hκ') := dif_pos hκ'
    rw [hNe] at hn; have hfl := Classical.choose_spec (exists_decay_threshold (Ay T' * Cb T') T'.κ T'.L hκ') n hn
    have heq : Ay T' * Cb T' * Real.exp (-(2 ^ 7 * T.κ * n)) ≤ 2⁻¹ ^ 10 / torusDecayFactor T.L T.decayRate n :=
      (le_div_iff₀ (torusDecayFactor_positive _ _ _)).mpr hfl
    calc
      _ = (Ay T' * Cb T' * Real.exp (-(2 ^ 7 * T.κ * n))) * runningMax e j := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right heq (hlE j)).trans_eq (by ring)
  refine { smooth := ?_
           farDecay := fun Y j c X hj hjk hX hn => far Y j c X hj hjk hX (hb.block_le.trans hn)
           jointDeriv_le := ?_
           blockDeriv_le := ?_ }
  · intro y l j b u c X hu hX; rw [jointDisplacement_eq]
    exact (U (l + j) (perturbationList b u c X) y (isUnit_perturbationList hu hX)).1
  · intro y l j b u c X h1 hlk hu hX; rw [jointMixedDeriv, jointDisplacement_eq]
    have h2 := (U (l + j) (perturbationList b u c X) y (isUnit_perturbationList hu hX)).2 h1 hlk
    rw [perturbationCells_perturbationList] at h2; exact h2
  · intro Y c X hX; have hGpos := torusDecayFactor_positive T.L T.decayRate (bondSpan Y c)
    have hek := he k; have hek' := hlE (k - 1)
    -- Only the near case needs gauge covariance and the flat response estimate.
    by_cases hnN : bondSpan Y c < Nf T'
    · obtain ⟨hc₁, hnf, turn⟩ := NearFlatExpansion.axial_transport hAx hrow hb.ordered.odd_L hb.ordered.σ_pos hb.side
        (hfr F.depth x hx) htor hcold hs0 hs1 (f := f) (hfam.gauge_invariant F) Y
      obtain ⟨hη₁, -, hEq⟩ := turn η hη; rw [hEq c X]
      have hX₁ := ExpansionTransport.axialGaugeRotated_areUnitVectors V Y c X hX
      have hk7 : k ∈ Finset.range 7 := Finset.mem_range.2 (Nat.lt_succ_of_le hk6)
      refine abs_interpolatedBlockExpansion_deriv_le_of_nearUniform (T := T) hgau hmot hsc (K T') (hK T')
        (fun k' => le_abs_self _) hb hd hfr hflat hx hk3 hk6 he hfam htor hc₁ hs0 hs1 hη₁ hX₁ hnN hnf (hBv0 T') ?_ ?_
      · have hc : cost T' k ≤ budget T' :=
          (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |cost T' j|)
            (fun _ _ => abs_nonneg _) hk7).trans (le_add_of_nonneg_right zero_le_one))
        have hbound : ε₀ T' * budget T' ≤ 2⁻¹ ^ 10 / GN T' := (le_div_iff₀ (hbudget T')).mp le_rfl
        refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hc (hε₀ T').le).trans hbound)
        change Ay T' * (k * ε₀ T' * ((M T' 1 + 1) * Cw T') ^ k) = _; unfold cost; ring
      · exact (le_abs_self _).trans (le_add_of_nonneg_right (zero_le_one' ℝ))
    · have hCk1 : 1 ≤ Ck T' k := le_add_of_nonneg_left (abs_nonneg _)
      refine (far Y k c X (by omega) le_rfl hX (not_lt.1 hnN)).trans ?_
      refine div_le_div_of_nonneg_right ?_ hGpos.le
      have hsplit : runningMax e k ≤ e k + runningMax e (k - 1) := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel, runningMax]; exact max_le (by linarith [hlE k']) (by linarith [hlE k'])
      linarith [le_mul_of_one_le_left hek' hCk1]
end YangMills.Construction.Interpolation
end
