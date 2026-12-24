import YangMills.Response.Frames.ExponentsFromSlopesProof
import YangMills.Response.Bounds.ExponentBetweenBoundsProof
open scoped Classical
set_option linter.unusedSectionVars false
namespace YangMills.Construction.ColdStepAtMirrorFrames
noncomputable section
open YangMills.Construction.BlockAverages YangMills.Construction.Interpolation
namespace GapPartComparison
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
structure TwiceBounded (C₁ C₂ : ℝ) (Ψ : P → ℝ) (p : P) : Prop where
  smooth : ContDiffAt ℝ 3 Ψ p
  first : ∀ u, |fderiv ℝ Ψ p u| ≤ C₁ * ‖u‖
  second : ∀ u v, |fderiv ℝ (fun z => fderiv ℝ Ψ z u) p v| ≤ C₂ * ‖u‖ * ‖v‖
/-- Uniform first and second derivative bounds along a shift control the
value and all coordinate slopes after any contractive affine restriction. -/
theorem TwiceBounded.compare {ι : Type} [Fintype ι] [DecidableEq ι] {f : P → ℝ} {ξ : BondField ι} {w w' : P}
    {A : BondField ι →L[ℝ] P} {B C θ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hA : ∀ k e, ‖e‖ = 1 → ‖A (bondVariation k e)‖ ≤
    1) (hΔ : ‖w' - w‖ ≤ θ) (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, TwiceBounded B C f (w + A ξ + t • (w' + A ξ - (w + A ξ)))) :
    ValueAndSlopeComparison (B * θ) (C * θ) (fun x => f (w + A x)) (fun x => f (w' + A x)) ξ := by
  have jet (u) (hu : ContDiffAt ℝ 3 f (u + A ξ)) : ContDiffAt ℝ 3 (fun x => f (u + A x)) ξ ∧
      fderiv ℝ (fun x => f (u + A x)) ξ = (fderiv ℝ f (u + A ξ)).comp A :=
    ⟨ContDiffAt.comp ξ hu (contDiffAt_const.add A.contDiff.contDiffAt),
      ((hu.differentiableAt (by norm_num)).hasFDerivAt.comp ξ (A.hasFDerivAt.const_add u)).fderiv⟩
  obtain ⟨s, ds⟩ := jet w (by simpa using (h 0 (by simp)).smooth)
  obtain ⟨s', ds'⟩ := jet w' (by simpa only [one_smul, add_sub_cancel] using (h 1 (by simp)).smooth)
  have hd : ‖w' + A ξ - (w + A ξ)‖ ≤ θ := by rwa [add_sub_add_right_eq_sub]
  refine ⟨s, s', ?_, fun k e he => ?_⟩
  · exact IteratedDerivative.norm_sub_le_of_fderiv_apply_le f (w + A ξ) (w' + A ξ)
      (fun t ht => (h t ht).smooth.differentiableAt (by norm_num))
      fun t ht => ((h t ⟨ht.1, ht.2.le⟩).first _).trans (mul_le_mul_of_nonneg_left hd hB)
  · unfold bondPartialDeriv; rw [ds, ds']
    refine IteratedDerivative.norm_sub_le_of_fderiv_apply_le
      (fun z => fderiv ℝ f z (A (bondVariation k e))) (w + A ξ) (w' + A ξ) ?_ ?_
    · intro t ht; have h2 : ContDiffAt ℝ 2 (fderiv ℝ f) _ := (h t ht).smooth.fderiv_right (by norm_num)
      exact (h2.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)
    · refine @fun t ht => ((h t ⟨ht.1, ht.2.le⟩).second _ _).trans ?_
      exact mul_le_mul (mul_le_of_le_one_right hC (hA k e he)) hd (norm_nonneg _) hC
end GapPartComparison

namespace HaarDensities
private def LogRatioDerivBounds (C : ℝ) : Prop := ∀ v : imaginaryQuaternions, ‖v‖ ≤ 1 → ContDiffAt ℝ 3 haarLogRatio v ∧
    (∀ e : imaginaryQuaternions, |fderiv ℝ haarLogRatio v e| ≤ C * ‖e‖) ∧
    ∀ e e' : imaginaryQuaternions, |fderiv ℝ (fun z => fderiv ℝ haarLogRatio z e) v e'| ≤ C * ‖e‖ * ‖e'‖
variable {ι : Type} [Fintype ι] [DecidableEq ι]
private def logRatioDiffSum {P : Type} (S : Finset P) (w w' : P → imaginaryQuaternions)
    (R : P → BondField ι →L[ℝ] imaginaryQuaternions) (ξ : BondField ι) : ℝ :=
  ∑ p ∈ S, (haarLogRatio (w' p + R p ξ) - haarLogRatio (w p + R p ξ))
private theorem logRatioDiffSum_bounds {C ρ Θ : ℝ} (hC : 0 < C) (hH : LogRatioDerivBounds C) {P : Type}
    (S : Finset P) (w w' : P → imaginaryQuaternions) (R : P → BondField ι →L[ℝ] imaginaryQuaternions)
    (hw : ∀ p ∈ S, ‖w p‖ + ρ ≤ 1) (hw' : ∀ p ∈ S, ‖w' p‖ + ρ ≤ 1)
    (hρ : 0 ≤ ρ) (hR : ∀ p ∈ S, ∀ ξ, ‖R p ξ‖ ≤ ‖ξ‖) (hθ : ∀ p ∈ S, ‖w' p - w p‖ ≤ Θ) :
    ContDiffOn ℝ 1 (logRatioDiffSum S w w' R) (openPolyball ι ρ) ∧
    ∀ ξ ∈ openPolyball ι ρ, |logRatioDiffSum S w w' R ξ| ≤ S.card * (C * Θ) ∧
      ∀ k : ι, bondGradNorm (logRatioDiffSum S w w' R) k ξ ≤ S.card * (C * Θ) := by
  have hball (p) (hp : p ∈ S) (ξ) (hξ : ξ ∈ openPolyball ι ρ) : ‖w p + R p ξ‖ ≤ 1 ∧ ‖w' p + R p ξ‖ ≤ 1 := by
    have h1 := (hR p hp ξ).trans ((pi_norm_le_iff_of_nonneg hρ).2 fun k => (hξ k).le)
    exact ⟨(norm_add_le _ _).trans (by linarith [hw p hp]), (norm_add_le _ _).trans (by linarith [hw' p hp])⟩
  refine sum_diff_bounds S (fun p ζ => haarLogRatio (w p + R p ζ))
    (fun p ζ => haarLogRatio (w' p + R p ζ)) ρ (C * Θ) (C * Θ) (@fun p hp ξ hξ => ?_)
  obtain ⟨h1, h2⟩ := hball p hp ξ hξ
  refine GapPartComparison.TwiceBounded.compare hC.le hC.le (@fun k e he => ?_) (hθ p hp) ?_
  · exact (hR p hp _).trans_eq ((show ‖bondVariation k e‖ = ‖e‖ from Pi.norm_single _).trans he)
  · intro t ht
    have hb : ‖w p + R p ξ + t • (w' p + R p ξ - (w p + R p ξ))‖ ≤ 1 := by
      simpa using (convex_closedBall (0 : imaginaryQuaternions) 1).add_smul_sub_mem
        (x := w p + R p ξ) (y := w' p + R p ξ) (by simpa using h1) (by simpa using h2) ht
    exact ⟨(hH _ hb).1, (hH _ hb).2.1, (hH _ hb).2.2⟩
end HaarDensities

variable {F F' : BlockFrame} {ι : Type} [Fintype ι]
open Classical in
private def CellSum (j : ι → FrameChordBond F) (z : F.Cell) (B : Finset ι) : Prop := ∀ f : FrameChordBond F → ℝ,
    (∑ b : FrameChordBond F, if enclosingCell b.1.1 = z then f b else 0) = ∑ k ∈ B, f (j k)
private theorem cellSum_of_pairing {Y z : F.Cell} {q : ℕ} {j : ι → FrameChordBond F} {B : Finset ι}
    (hj : Function.Injective j) (hmem : ∀ b, b ∈ TorusComparison.bondsNearCell Y q ↔ ∃ i, j i = b)
    (hd : cellSupDist z Y ≤ q / 8) (hB : ∀ k, k ∈ B ↔ enclosingCell (j k).1.1 = z) :
    CellSum j z B := fun f => by
  rw [← Finset.sum_filter]; symm
  refine Finset.sum_bij (fun k _ => j k) ?_ (fun _ _ _ _ h => hj h) (fun b hb => ?_) (fun _ _ => rfl)
  · exact fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hB k).mp hk⟩
  · have he := (Finset.mem_filter.mp hb).2
    obtain ⟨k, rfl⟩ := (hmem b).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he]; omega⟩)
    exact ⟨k, (hB k).mpr he, rfl⟩

/-- The Haar terms and the action slopes at matching cells use the same set of variables. -/
private theorem pairedCell {T : StepParameters} {t q : ℕ} {x s : ℝ}
    {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell}
    {j : ι → FrameChordBond F} {j' : ι → FrameChordBond F'} {o : Fin 4 → ℤ}
    (st : InterpolatedComparisonSetting T t x s V V' Y Y' q j j' o) (hodd : Odd T.L) (hn : 0 < T.n₀) :
    ∃ B : Finset ι, B.card ≤ T.L ^ 4 * 4 ∧
      CellSum j (Y + siteOfCoords F.top o) B ∧ CellSum j' (Y' + siteOfCoords F'.top o) B ∧
      ∀ k ∈ B, ∃ (u : Fin 4 → ℤ) (i : Fin 4), u ∈ centredCube F.blockSide ∧
        (j k).1 = fineBondAt Y o u i ∧ (j' k).1 = fineBondAt Y' o u i := by
  have hL : Odd F.blockSide := st.top.1 ▸ hodd
  have hL' : Odd F'.blockSide := st.top'.1 ▸ hodd
  have hLL := st.top.1.trans st.top'.1.symm
  obtain ⟨hs, hs'⟩ := st.extent_bounds hn
  obtain ⟨cell, inj, dist, _⟩ := torusOffsetsAboutCell_holds F q Y hL hs
  obtain ⟨cell', inj', dist', _⟩ := torusOffsetsAboutCell_holds F' q Y' hL' hs'
  have ho := st.offsetWithinRadius
  let B := Finset.univ.filter fun k => enclosingCell (j k).1.1 = Y + siteOfCoords F.top o
  have hB (k) : k ∈ B ↔ enclosingCell (j k).1.1 = Y + siteOfCoords F.top o := by simp [B]
  choose g u i hu hg e e' using st.paired
  have he (k) : k ∈ B ↔ g k = o := by
    rw [hB, e k, (cell _ _ _ (hu k)).1]
    exact ⟨fun h => (inj _ _ _ _ 0 0 (hg k) ho (hu k) (hu k) (by simp only [fineBondAt, h])).1,
      fun h => by rw [h]⟩
  have hcard := CellCounting.bondsAtCell (F := F) hL (fun k => (j k).1)
    (Subtype.val_injective.comp st.injective) (Y + siteOfCoords F.top o)
  rw [st.top.1] at hcard
  have hd := st.offsetWithinRadius_eighth.sup_natAbs_le
  refine ⟨B, hcard, cellSum_of_pairing st.injective st.short.isBoxPairing.mem_left_iff
    ((dist o ho).1.trans_le hd) hB, cellSum_of_pairing st.injective' st.short.isBoxPairing.mem_right_iff
    ((dist' o ho).1.trans_le hd) ?_, fun k hk => ?_⟩
  · intro k; have hu' : u k ∈ centredCube F'.blockSide := hLL ▸ hu k
    rw [he, e' k, (cell' _ _ _ hu').1]
    exact ⟨fun h => by rw [h], fun h =>
      (inj' _ _ _ _ 0 0 (hg k) ho hu' hu' (by simp only [fineBondAt, h])).1⟩
  · rw [← (he k).mp hk]; exact ⟨u k, i k, hu k, e k, e' k⟩

namespace HaarDensities
variable [DecidableEq ι]
private theorem interpolatedHaarPart_eq {j : ι → FrameChordBond F} {z : F.Cell} {B : Finset ι}
    (hj : Function.Injective j) (hB : CellSum j z B) (s a ρA : ℝ) (m : ℕ) (V : F.GaugeField F.top) (ξ : BondField ι) :
    interpolatedHaarPart s a ρA m z V (pushforwardField j ξ) =
      ∑ k ∈ B, haarLogRatio (interpolatedFrame s a ρA m (j k).1 V + toImaginary (ξ k)) := by
  refine (hB (fun b => haarLogRatio (interpolatedCoords s a ρA m V (pushforwardField j ξ) b.1.1 b.1.2))).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [interpolatedCoords, HessianConvexity.stepCoordinates_chordBond,
    LocalCalculus.pushforwardField_apply_image j hj] <;> rfl
private theorem compare_at {C : ℝ} (hC : 0 < C) (hH : LogRatioDerivBounds C) (T : StepParameters) (hT : T.IsOrdered)
    (hFr : ∀ (t : ℕ) (x : ℝ), T.coupling ≤ x → InterpolatedFramesControlledAt T t x)
    (hA : ComparisonFloors T) (hσC : 3 * ((T.L ^ 4 * 4 : ℕ) : ℝ) * C * T.σ ≤ 1) : HaarDensitiesCompareAt T := by
  intro t x s F F' V V' Y Y' q ι _ _ j j' o hS
  have hn₀ : 1 ≤ T.n₀ := one_le_two.trans hA.n₀; have hq := hA.blockIndex
  have hCt : 0 < T.Ct := zero_lt_one.trans_le hA.Ct
  have hx : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 2).trans (hA.coupling.trans hS.coupling_le)
  have hσ := hT.σ_pos; obtain ⟨⟨_, hρ1, _, hδ, _⟩, _⟩ := hT.chain_admissible.classical
  have hFL : F.blockSide = T.L := hS.top.1; obtain ⟨hs, -⟩ := hS.extent_bounds hn₀
  have hodd : Odd F.blockSide := hFL ▸ hT.odd_L
  obtain ⟨B, hcard, hB, hB', hBo⟩ := pairedCell hS hT.odd_L hn₀
  have hsm := ((hFr t x hS.coupling_le).single F V s hS.top hS.small hS.interp_mem.1 hS.interp_mem.2).2
  have hsm' := ((hFr t x hS.coupling_le).single F' V' s hS.top' hS.small' hS.interp_mem.1 hS.interp_mem.2).2
  have hnear := hS.closeOnHalfBall hodd hs (hFr t x hS.coupling_le)
    (by positivity) hδ (r := q / 8) (by have := hS.radius_le; omega) (by omega)
  let m := frameRadius x; let w := fun k => interpolatedFrame s T.a T.chainParams.ρA m (j k).1 V
  let w' := fun k => interpolatedFrame s T.a T.chainParams.ρA m (j' k).1 V'
  let R := fun k => HessianConvexity.toImaginaryCLM.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => BondVector) k)
  have hfun : (fun ζ => interpolatedHaarPart s T.a T.chainParams.ρA m (Y' + siteOfCoords F'.top o) V' (pushforwardField j' ζ) -
      interpolatedHaarPart s T.a T.chainParams.ρA m (Y + siteOfCoords F.top o) V (pushforwardField j ζ)) =
      logRatioDiffSum B w w' R := funext fun ζ => by
    rw [interpolatedHaarPart_eq hS.injective hB, interpolatedHaarPart_eq hS.injective' hB',
      ← Finset.sum_sub_distrib] <;> rfl
  have hθ (k) (hk : k ∈ B) : ‖w' k - w k‖ ≤ T.Ct * T.σ * Real.exp (-(T.chainParams.δ₂ * q / 8)) := by
    obtain ⟨u, i, hu, he, he'⟩ := hBo k hk; rw [norm_sub_rev]
    unfold w w'; rw [he, he']
    exact hnear o u i hS.offsetWithinRadius_eighth hu (by rw [← he]; exact (j k).2)
  have hR (k) (_ : k ∈ B) (ξ) : ‖R k ξ‖ ≤ ‖ξ‖ :=
    (HessianConvexity.norm_toImaginaryCLM (ξ k)).trans_le (norm_le_pi_norm ξ k)
  obtain ⟨b1, b2⟩ := logRatioDiffSum_bounds hC hH B w w' R (fun k _ => (hsm.norm_add_le _ (j k).2).trans hρ1)
    (fun k _ => (hsm'.norm_add_le _ (j' k).2).trans hρ1) (StepParameters.ballRadius_nonneg_of hσ.le) hR hθ
  have hbound : 3 * ((B.card : ℝ) * C) * T.σ ≤ 1 := by
    rw [← mul_assoc]; refine le_trans ?_ hσC; gcongr
  refine ⟨by rw [hfun]; exact b1, hS.weightedCompare hodd hs hx hCt.le hT.κ_pos
    hA.κ hbound hbound ?_⟩
  intro ξ hξ; rw [congrFun hfun ξ, hfun, mul_assoc _ C]; exact b2 ξ hξ
end HaarDensities
theorem haarDensitiesCompare_holds (hF : interpolatedFramesControlled) (hH : HaarLogRatioNearZero) : HaarDensitiesCompare := by
  obtain ⟨C, hC, hH⟩ := hH; apply eventuallyInParameters_iff.mpr
  filter_upwards [eventuallyInParameters_iff.mp hF, stepParameters_eventually_ordered,
    eventuallyInParameters_iff.mp eventually_comparisonFloors,
    stepParameters_eventually_scaled_width (fun _ L _ _ => 3 * ((L ^ 4 * 4 : ℕ) : ℝ) * C) one_pos]
    with T hFr hT hA hσ
  exact HaarDensities.compare_at hC hH T hT hFr hA hσ
end
open BlockAverages Interpolation
variable {F F' : BlockFrame}
private theorem pushforwardField_zero {ι β : Type} [Fintype ι] [DecidableEq β] (j : ι → β) :
    pushforwardField j (0 : BondField ι) = 0 := funext fun b => by simp [pushforwardField]
private theorem interpolatedSlopePart_eq {ι : Type}
    [Fintype ι] [DecidableEq ι] {j : ι → (FrameChordBond F)} (hj : Function.Injective j)
    {z : F.Cell} {B : Finset ι} (hB : CellSum j z B) {s a ρA x ρ : ℝ} {m : ℕ}
    {V : F.GaugeField F.top} {g : BondField ι → ℝ} (hsl : ∀ ζ ∈ openPolyball ι ρ, ∀ (k : ι) (u : BondVector),
      chartedSlope a (shiftCoordinates (fun y i => interpolatedFrame s a ρA m (y, i) V) (pushforwardField j ζ)) V (j k).1 (toImaginary u) =
        bondPartialDeriv g k ζ u)
    {ξ : BondField ι} (hξ : ξ ∈ openPolyball ι ρ) :
    interpolatedSlopePart s a ρA x m z V (pushforwardField j ξ) = x * radialSlopeIntegral B g ξ := by
  unfold interpolatedSlopePart radialSlopeIntegral; congr 1
  refine (hB (fun b => ∫ v in (0 : ℝ)..1,
    chartedSlope a (interpolatedCoords s a ρA m V (v • pushforwardField j ξ)) V b.1
      (toImaginary (pushforwardField j ξ b)))).trans ?_
  · refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_congr fun v hv => ?_
    have hv' : v ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hv
    have := hsl (v • ξ) (smul_mem_openPolyball hξ hv') k (ξ k)
    have hsm : pushforwardField j (v • ξ) = v • pushforwardField j ξ :=
      (LocalCalculus.pushforwardFieldCLM j).map_smul v ξ
    rw [hsm] at this
    show chartedSlope a (interpolatedCoords s a ρA m V (v • pushforwardField j ξ)) V (j k).1 (toImaginary (pushforwardField j ξ (j k))) = _
    rwa [LocalCalculus.pushforwardField_apply_image j hj]
private theorem isAdmissibleChartPoint_of_shift (hSh : ChartLipschitz.ChartedFieldLipschitz) {L : ℕ}
    {s₀ B τ σc : ℝ} {G : BlockFrame} {U : G.GaugeField G.top} {w : G.Site G.depth → Fin 4 → imaginaryQuaternions}
    (hsz : ∀ b ∈ chordBonds (finiteCells G), ‖w b.1 b.2‖ ≤ B) (hcold : IsSmallCurvature σc (chartedField w U))
    (hτ : 0 ≤ τ) (hB : B + τ ≤ 1 / (64 * (L : ℝ))) (hc : σc + 4 * τ ≤ s₀) {Δ : StepVariable (finiteCells G)}
    (hΔ : ∀ b, ‖Δ b‖ ≤ τ) : IsAdmissibleChartPoint L s₀ (shiftCoordinates w Δ) U := by
  obtain ⟨hcurv, hnorm⟩ := ChartShift.shift_bounds hSh hsz hcold hτ hc hΔ
  exact ⟨fun b hb => (hnorm b hb).trans hB, hcurv⟩
-- The error beyond the paired box and the discrepancy inside it are
-- both quadratic in the step used for the finite difference.
private theorem exp_radius_bounds {δ κ R : ℝ} {L q r : ℕ} (hδ : 0 < δ) (hκ : κ ≤ δ / 2 ^ 16)
    (hL : 2 ^ 40 ≤ L) (hq : 64 ≤ q) (hr : r = q / 2) (hR : R = Real.exp (-(κ * q))) :
    Real.exp (-(δ * ((L : ℝ) * ((r : ℝ) / 2) - 2 * L - 1))) ≤ R ^ 256 * R ^ 256 ∧
    Real.exp (-(δ * q / 8)) ≤ R ^ 256 * R ^ 256 := by
  have hq64 : (64 : ℝ) ≤ q := by exact_mod_cast hq
  have hr₂ : (q : ℝ) ≤ 2 * r + 1 := by exact_mod_cast (show q ≤ 2 * r + 1 by omega)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hfar : (q : ℝ) / 8 ≤ (L : ℝ) * ((r : ℝ) / 2) - 2 * L - 1 := by
    have h := mul_le_mul_of_nonneg_right hL1 (show 0 ≤ (r : ℝ) / 2 - 2 by linarith); linarith only [h, hq64, hr₂]
  have h : Real.exp (-(δ * q / 8)) ≤ R ^ 256 * R ^ 256 := by
    rw [hR, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]; push_cast
    linarith only [mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg q), mul_nonneg hδ.le (Nat.cast_nonneg q)]
  exact ⟨le_trans (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hfar hδ.le])) h, h⟩
private theorem tail_bounds {ι : Type} [Fintype ι] [DecidableEq ι] {G : BlockFrame}
    {j : ι → ↥(chordBonds (finiteCells G))} {z : G.Cell} {ρ κ x B₀ A S Ct R : ℝ} {q : ℕ}
    {Dv : BondField ι → ℝ} (hκ0 : 0 < κ) (hρ1 : ρ ≤ 1) (hR : R = Real.exp (-(κ * q))) (hR0 : 0 ≤ R)
    (hR18 : 18 * R ≤ 1) (hCt : 1 ≤ Ct) (hSR : S * R ≤ 1) (hx0 : 0 < x) (hAle : A ≤ 3 * Ct * R ^ 256)
    (hb : x * B₀ ≤ Ct * R ^ 256) (hj : Function.Injective j) (hd : ∀ l, blockDist G (bondBlock G (j l)) z ≤ 2 * q)
    (hWz : ∑ b : ↥(chordBonds (finiteCells G)), Real.exp (-(κ / 2 * blockDist G (bondBlock G b) z)) ≤ S)
    {ξ : BondField ι} (hξ : ξ ∈ openPolyball ι ρ) (hv : |Dv ξ| ≤ x * ((∑ k, ‖ξ k‖) * (B₀ + A * ∑ l, ‖ξ l‖)))
    (hgr : ∀ l, bondGradNorm Dv l ξ ≤ x * ((B₀ + A * ∑ k, ‖ξ k‖) + A * ∑ k, ‖ξ k‖)) :
    |Dv ξ| ≤ Ct / 3 * R ^ 4 * (x * weightedSqNormNear κ (fun k => bondBlock G (j k)) (blockDist G) z ξ + 1) ∧
    ∀ l, bondGradNorm Dv l ξ ≤
      Ct / 3 * R ^ 4 * (x * Real.sqrt (weightedSqNormNear κ (fun k => bondBlock G (j k)) (blockDist G) z ξ) + 1) *
        Real.exp (-(2 * κ * blockDist G (bondBlock G (j l)) z)) := by
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = weightedSqNormNear κ (fun k => bondBlock G (j k)) (blockDist G) z ξ := ⟨_, rfl⟩
  rw [← hQd]; have hQ0 : 0 ≤ Q := hQd.symm ▸ Finset.sum_nonneg fun _ _ => by positivity
  have weight (n : ℕ) (l : ι) : R ^ n ≤ Real.exp (-((n : ℝ) * (κ / 2) * blockDist G (bondBlock G (j l)) z)) := by
    rw [hR, ← Real.exp_nat_mul, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (hd l) (by positivity : 0 ≤ (n : ℝ) * (κ / 2))]
  have hcard : (Fintype.card ι : ℝ) * R ^ 2 ≤ 1 := by
    rw [sq, ← mul_assoc]; refine le_trans (mul_le_mul_of_nonneg_right ?_ hR0) hSR
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]; refine le_trans ?_ hWz
    refine Finset.sum_le_sum_of_injOn j hj.injOn (Finset.subset_univ _) ?_ ?_
    · exact fun l _ => by simpa only [pow_one, Nat.cast_one, one_mul] using weight 1 l
    · exact fun _ _ _ => (Real.exp_pos _).le
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = ∑ l, ‖ξ l‖ := ⟨_, rfl⟩
  have h₂ : 0 ≤ S₂ := by rw [hS₂]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hRS₂ : R ^ 2 * S₂ ≤ 1 := by
    rw [mul_comm, hS₂]; refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans hcard
    simpa using Finset.sum_le_sum (s := Finset.univ) fun l _ => ((hξ l).trans_le hρ1).le
  have hsq : R ^ 64 * (∑ l, ‖ξ l‖ ^ 2) ≤ Q := by
    rw [hQd, weightedSqNormNear, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h := weight 64 l
    rwa [show ((64 : ℕ) : ℝ) * (κ / 2) = 2 ^ 5 * κ by push_cast; ring] at h
  have hSS : R ^ 66 * (S₂ * S₂) ≤ Q := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l => ‖ξ l‖)
    rw [← hS₂, Finset.card_univ, sq S₂] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ R ^ 66)).trans ?_
    rw [show R ^ 66 * (Fintype.card ι * ∑ l, ‖ξ l‖ ^ 2 : ℝ) =
      (Fintype.card ι * R ^ 2) * (R ^ 64 * ∑ l, ‖ξ l‖ ^ 2) by ring]
    refine le_trans ?_ hsq; exact mul_le_of_le_one_left (by positivity) hcard
  have hR33 : R ^ 33 * S₂ ≤ Real.sqrt Q := by apply Real.le_sqrt_of_sq_le; rwa [mul_pow, ← pow_mul, sq S₂]
  -- Spend one power to absorb constants and m more on the unweighted sum.
  have hCt0 : 0 ≤ Ct := zero_le_one.trans hCt
  have estimate (m n : ℕ) (h : 1 + n + m ≤ 256) {a u v : ℝ}
      (ha : a ≤ 6 * Ct * R ^ 256) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : R ^ m * u ≤ v) : a * u ≤ Ct / 3 * R ^ n * v := by
    have hp : R ^ 256 ≤ R ^ (1 + n + m) := pow_le_pow_of_le_one hR0 (by linarith) h
    have hc : 6 * Ct * R ≤ Ct / 3 := by linarith only [mul_le_mul_of_nonneg_left hR18 hCt0]
    calc
      _ ≤ 6 * Ct * R ^ (1 + n + m) * u :=
        mul_le_mul_of_nonneg_right (ha.trans (mul_le_mul_of_nonneg_left hp (by positivity))) hu
      _ = 6 * Ct * R * R ^ n * (R ^ m * u) := by rw [pow_add, pow_add, pow_one]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity)) hs (by positivity) (by positivity)
  have hb' : x * B₀ ≤ 6 * Ct * R ^ 256 := by linarith only [hb, show 0 ≤ Ct * R ^ 256 by positivity]
  refine ⟨?_, fun l => ?_⟩
  · refine hv.trans ?_; rw [← hS₂]
    have hlin := estimate 2 4 (by decide) hb' h₂ zero_le_one hRS₂
    have hquad := estimate 66 4 (by decide)
      (show A ≤ 6 * Ct * R ^ 256 by linarith only [hAle, show 0 ≤ Ct * R ^ 256 by positivity])
      (mul_nonneg h₂ h₂) hQ0 hSS
    linarith only [hlin, mul_le_mul_of_nonneg_left hquad hx0.le]
  · refine (hgr l).trans ?_; rw [← hS₂]
    have hE4 := weight 4 l
    rw [show ((4 : ℕ) : ℝ) * (κ / 2) = 2 * κ by push_cast; ring] at hE4
    have hconst := estimate 0 8 (by decide) hb' zero_le_one zero_le_one (by simp)
    have hlin := estimate 33 8 (by decide) (show 2 * A ≤ 6 * Ct * R ^ 256 by linarith only [hAle])
      h₂ (Real.sqrt_nonneg Q) hR33
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hE4 (by positivity))
    linarith only [hconst, mul_le_mul_of_nonneg_left hlin hx0.le]
/-- Interpolate the single-frame smallness and paired-frame locality at the base point. -/
private theorem scaled_slope_difference {x u v C Ct h : ℝ} (hx : 0 < x) (hCt : max 2 (2 * C) ≤ Ct) (hh : 0 < h)
    (hu : x ^ 2 * |u| ≤ 1) (hv : x ^ 2 * |v| ≤ 1) (hnear : |u - v| ≤ 2 * C * (h * h)) : |u - v| ≤ Ct * h / x := by
  have h1 : x ^ 2 * |u - v| ≤ Ct := by
    refine (mul_le_mul_of_nonneg_left (abs_sub u v) (sq_nonneg x)).trans ?_
    rw [mul_add]; linarith only [hu, hv, (le_max_left _ _).trans hCt]
  have h2 : |u - v| ≤ Ct * (h * h) :=
    hnear.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hCt) (mul_pos hh hh).le)
  have hCt0 : 0 ≤ Ct := (by norm_num : (0 : ℝ) ≤ 2).trans ((le_max_left _ _).trans hCt)
  rw [le_div_iff₀ hx]; refine le_of_sq_le_sq ?_ (mul_nonneg hCt0 hh.le)
  calc _ = (x ^ 2 * |u - v|) * |u - v| := by ring
    _ ≤ Ct * (Ct * (h * h)) := mul_le_mul h1 h2 (abs_nonneg _) hCt0
    _ = _ := by ring
set_option maxRecDepth 4096 in
private theorem pairedPartsCompareSmoothly_of {T : StepParameters} {C S : ℝ} {t : ℕ} {x s : ℝ} {V : F.GaugeField F.top}
    {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell} {q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {j : ι → (FrameChordBond F)} {j' : ι → (FrameChordBond F')} {o : Fin 4 → ℤ}
    (hSh : ChartLipschitz.ChartedFieldLipschitz) (hEn : PairedEnergyBoundsAt T.a T.L T.chainParams C) (hC : 0 < C)
    (hW : ∀ z : F.Cell, ∑ b : FrameChordBond F, Real.exp (-(T.κ / 2 * blockDist F (bondBlock F b) z)) ≤ S)
    (hoddL : Odd T.L) (hL40 : 2 ^ 40 ≤ T.L) (hδ : 0 < T.chainParams.δ₂) (hκ0 : 0 < T.κ)
    (hκ : T.κ ≤ T.chainParams.δ₂ / 2 ^ 16) (hCt2 : max 2 (2 * C) ≤ T.Ct) (hσ0 : 0 < T.σ)
    (hσ1 : T.Ct * T.σ ≤ 1 / (256 * (T.L : ℝ))) (hσ2 : T.σ ≤ T.chainParams.s₀ / 2)
    (hn64 : 64 ≤ T.n₀) (hy : 1 ≤ T.coupling) (hq64 : 64 ≤ T.blockIndex) (hRq : ∀ q : ℕ, T.blockIndex ≤ q →
      Real.exp (-(T.κ * q)) ≤ min (T.chainParams.s₀ / 64) (1 / (256 * (T.L : ℝ))) ∧ S * Real.exp (-(T.κ * q)) ≤ 1)
    (hnear : InterpolatedFramesControlledAt T t x)
    (hSl : InterpolatedSlopeSmall s T.a T.chainParams.ρA T.chainParams.δ₂ T.Ct
      (frameGapBound T (frameRadius x)) x (frameRadius x) V)
    (hSl' : InterpolatedSlopeSmall s T.a T.chainParams.ρA T.chainParams.δ₂ T.Ct
      (frameGapBound T (frameRadius x)) x (frameRadius x) V')
    (st : InterpolatedComparisonSetting T t x s V V' Y Y' q j j' o) :
    PairedPartsCompareSmoothly T.ballRadius (T.Ct / 3) (Real.exp (-(4 * T.κ * q))) x T.κ j j' (Y + siteOfCoords F.top o)
      (interpolatedSlopePart s T.a T.chainParams.ρA x (frameRadius x) (Y + siteOfCoords F.top o) V)
      (interpolatedSlopePart s T.a T.chainParams.ρA x (frameRadius x) (Y' + siteOfCoords F'.top o) V') := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos (hy.trans st.coupling_le)
  have hCt : 1 ≤ T.Ct := one_le_two.trans ((le_max_left _ _).trans hCt2)
  obtain ⟨hFL, hFt, nF, hnF, hnF0⟩ := st.top
  obtain ⟨hFL', hFt', nF', hnF', hnF0'⟩ := st.top'
  have hFtt : F'.depth = F.depth := hFt'.trans hFt.symm
  have hLF : Odd F.blockSide := by rw [hFL]; exact hoddL
  have hFc : IsBlockTorus T.L F := ⟨hFL, nF, by omega, hnF⟩
  have hFc' : IsBlockTorus T.L F' := ⟨hFL', nF', by omega, hnF'⟩
  have hq : 64 ≤ q := hq64.trans st.radius_le
  obtain ⟨hs, hs'⟩ := st.extent_bounds (by omega)
  obtain ⟨B, -, hB, hB', hBo⟩ := pairedCell st hoddL (by omega)
  set w : F.Site F.depth → Fin 4 → imaginaryQuaternions := fun y i => interpolatedFrame s T.a T.chainParams.ρA (frameRadius x) (y, i) V with hw
  set w' : F'.Site F'.depth → Fin 4 → imaginaryQuaternions :=
    fun y i => interpolatedFrame s T.a T.chainParams.ρA (frameRadius x) (y, i) V' with hw'
  obtain ⟨_, hsm⟩ := hnear.single F V s st.top st.small st.interp_mem.1 st.interp_mem.2
  obtain ⟨_, hsm'⟩ := hnear.single F' V' s st.top' st.small' st.interp_mem.1 st.interp_mem.2
  have hcf := hsm.small_curvature
  have hcf' := hsm'.small_curvature
  change IsSmallCurvature _ (chartedField (shiftCoordinates w 0) V) at hcf
  change IsSmallCurvature _ (chartedField (shiftCoordinates w' 0) V') at hcf'
  rw [shiftCoordinates_zero] at hcf hcf'
  obtain ⟨hRh, hSR⟩ := hRq q st.radius_le; generalize hR : Real.exp (-(T.κ * q)) = R at hRh hSR
  obtain ⟨hh1, hh2⟩ := le_min_iff.mp hRh
  set r₂ := q / 2 with hr₂; set hh := R ^ 256 with hhh
  set θ := hh * hh with hθ; have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hR0 : 0 < R := by rw [← hR]; exact Real.exp_pos _
  have hR1 : R ≤ 1 := by rw [← hR]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hκ0.le hq0))
  have hhpos : 0 < hh := pow_pos hR0 256; have hθ0 : 0 ≤ θ := (mul_pos hhpos hhpos).le
  have hhR1 : hh ≤ R := pow_le_of_le_one (n := 256) hR0.le hR1 (by norm_num)
  have hθhh : θ ≤ hh := mul_le_of_le_one_right hhpos.le (hhR1.trans hR1 : hh ≤ 1)
  have hρe : T.ballRadius = T.σ / 64 := rfl
  have hρ : 0 < T.ballRadius := by rw [hρe]; positivity
  set ρ₂ := T.ballRadius + hh with hρ₂
  have hρ₂0 : 0 < ρ₂ := by rw [hρ₂]; exact add_pos hρ hhpos
  have hτ0 : 0 ≤ ρ₂ + θ := add_nonneg hρ₂0.le hθ0
  have hσc : T.σ ≤ T.Ct * T.σ := le_mul_of_one_le_left hσ0.le hCt
  have hsum : T.Ct * T.σ + (ρ₂ + θ) ≤ 1 / (64 * (T.L : ℝ)) := by
    have e : 1 / (64 * (T.L : ℝ)) = 4 * (1 / (256 * (T.L : ℝ))) := by field_simp; norm_num
    rw [e, hρ₂, hρe]; linarith only [hσ1, hσc, hσ0, hh2, hθhh, hhR1]
  have hcc : 41 / 64 * T.σ + 4 * (ρ₂ + θ) ≤ T.chainParams.s₀ := by
    rw [hρ₂, hρe]; linarith only [hσ2, hh1, hR0, hθhh, hhR1, hσ0]
  have hP : ∀ ξ ∈ openPolyball ι ρ₂, ∀ Δ : StepVariable (finiteCells F), (∀ b, ‖Δ b‖ ≤ θ) →
      IsAdmissibleChartPoint T.L T.chainParams.s₀ (shiftCoordinates (shiftCoordinates w (pushforwardField j ξ)) Δ) V := fun ξ hξ Δ hΔ => by
    rw [shiftCoordinates_add]
    refine isAdmissibleChartPoint_of_shift hSh (w := w) hsm.norm_le hcf hτ0 hsum hcc fun b => ?_
    show ‖pushforwardField j ξ b + Δ b‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add (LocalCalculus.norm_pushforwardField_apply_le _ st.injective _ hρ₂0.le (fun k => (hξ k).le) b) (hΔ b))
  have hP' : ∀ ξ ∈ openPolyball ι ρ₂, IsAdmissibleChartPoint T.L T.chainParams.s₀ (shiftCoordinates w' (pushforwardField j' ξ)) V' := fun ξ hξ =>
    isAdmissibleChartPoint_of_shift hSh (w := w') hsm'.norm_le hcf' hτ0 hsum hcc fun b =>
      (LocalCalculus.norm_pushforwardField_apply_le _ st.injective' _ hρ₂0.le (fun k => (hξ k).le) b).trans (le_add_of_nonneg_right hθ0)
  have hr1 : 1 ≤ r₂ := by omega
  have hrq : r₂ ≤ q := by omega
  have hcσ : T.Ct * T.σ ≤ 1 := by
    refine hσ1.trans ?_; rw [div_le_one (by positivity)]
    linarith only [show (1 : ℝ) ≤ T.L by exact_mod_cast hoddL.pos]
  obtain ⟨hfar, hmid⟩ := exp_radius_bounds (L := T.L) hδ hκ hL40 hq hr₂ hR.symm
  have hNear : CoordinatesCloseOnBall T.L Y Y' r₂ θ w w' := by
    rw [← hFL]; refine st.closeOnBall hLF hs hnear (hσ0.le.trans hσc) hδ (by omega) ?_
    refine (mul_le_of_le_one_left (Real.exp_pos _).le hcσ).trans (le_trans ?_ hmid)
    have h : 2 * (r₂ : ℝ) ≤ q := by exact_mod_cast (show 2 * r₂ ≤ q by omega)
    rw [Real.exp_le_exp]; linarith only [mul_le_mul_of_nonneg_left h hδ.le]
  let g := fun ξ => chartedEnergyAt T.a w V (pushforwardField j ξ)
  let g' := fun ξ => chartedEnergyAt T.a w' V' (pushforwardField j' ξ)
  obtain ⟨sm2, sm2', sl, sec⟩ := hEn F F' w w' V V' Y Y' q r₂ hh T.ballRadius ι j j'
    hFc hFc' hFtt hhpos hρ hr1 hrq hs hs' st.injective st.injective' st.paired
    hfar hP hP' (st.agree.mono hrq) hNear
  have h0mem : (0 : BondField ι) ∈ openPolyball ι T.ballRadius := fun b => by simpa using hρ
  let B₀ := T.Ct * hh / x; let A := 6 * C * hh
  have hB₀0 : 0 ≤ B₀ := div_nonneg (mul_nonneg (zero_le_one.trans hCt) hhpos.le) hx0.le
  have hpairD (k) (hk : k ∈ B) : (∀ e, |bondPartialDeriv g' k 0 e - bondPartialDeriv g k 0 e| ≤ B₀ * ‖e‖) ∧
      ∀ ξ ∈ openPolyball ι T.ballRadius, ∀ l e e',
        |secondDerivAlong g' ξ (bondVariation k e) (bondVariation l e') -
          secondDerivAlong g ξ (bondVariation k e) (bondVariation l e')| ≤ A * ‖e‖ * ‖e'‖ := by
    obtain ⟨u, i, hu, e1, e2⟩ := hBo k hk
    have hb : IsFineBondWithinRadius Y (r₂ / 2) o u i :=
      TorusOffsets.fineBondWithinRadius hLF hs (r := q / 8) (by omega) (by omega) st.offsetWithinRadius_eighth hu (by rw [← e1]; exact (j k).2)
    obtain ⟨hzero, hsec⟩ := sec k o u i hb e1 e2
    let L := (fderiv ℝ g' 0 - fderiv ℝ g 0).comp (ContinuousLinearMap.single ℝ (fun _ : ι => BondVector) k)
    refine ⟨fun e => L.le_of_opNorm_le (ContinuousLinearMap.opNorm_le_of_unit_norm hB₀0 ?_) e, hsec⟩
    intro u₀ h1; change |bondPartialDeriv g' k 0 u₀ - bondPartialDeriv g k 0 u₀| ≤ B₀
    obtain ⟨hs, hs'⟩ := sl 0 h0mem k u₀; rw [pushforwardField_zero, shiftCoordinates_zero] at hs hs'
    have he : ‖toImaginary u₀‖ = 1 := by rw [ImaginaryCoordinates.norm_toImaginary, h1]
    refine scaled_slope_difference hx0 hCt2 hhpos ?_ ?_ (hzero u₀ h1)
    · rw [← hs']; exact hSl'.norm_sq_le _ (j' k).2 _ he
    · rw [← hs]; exact hSl.norm_sq_le _ (j k).2 _ he
  let Dv : BondField ι → ℝ := fun ζ =>
      interpolatedSlopePart s T.a T.chainParams.ρA x (frameRadius x) (Y' + siteOfCoords F'.top o) V' (pushforwardField j' ζ) -
        interpolatedSlopePart s T.a T.chainParams.ρA x (frameRadius x) (Y + siteOfCoords F.top o) V (pushforwardField j ζ)
  have heq : ∀ ζ ∈ openPolyball ι T.ballRadius,
      Dv ζ = x * radialSlopeIntegral B g' ζ - x * radialSlopeIntegral B g ζ := fun ζ hζ => by
    unfold Dv
    rw [interpolatedSlopePart_eq (g := g') st.injective' hB' (fun z hz k u => (sl z hz k u).2) hζ,
      interpolatedSlopePart_eq (g := g) st.injective hB (fun z hz k u => (sl z hz k u).1) hζ]
  have hd : ∀ l, blockDist F (bondBlock F (j l)) (Y + siteOfCoords F.top o) ≤
      2 * q := fun l => (st.bond_dist_le hLF hs l).trans (by linarith only [hq0])
  have hρ1 : T.ballRadius ≤ 1 := by rw [hρe]; linarith only [hσc, hcσ]
  have hb : x * B₀ ≤ T.Ct * R ^ 256 := (mul_div_cancel₀ _ hx0.ne').le
  have hAle : A ≤ 3 * T.Ct * R ^ 256 :=
    mul_le_mul_of_nonneg_right (by linarith only [(le_max_right _ _).trans hCt2]) hhpos.le
  have hR18 : 18 * R ≤ 1 := by
    have h1 : (1 : ℝ) ≤ T.L := by exact_mod_cast hoddL.pos
    linarith only [(le_div_iff₀ (by positivity)).mp hh2, mul_le_mul_of_nonneg_left h1 hR0.le]
  have hexp4 : Real.exp (-(4 * T.κ * q)) = R ^ 4 := by
    rw [← hR, ← Real.exp_nat_mul]; congr 1
    push_cast; ring
  obtain ⟨hD, hbound⟩ := exponentDifferenceBound_holds ι B T.ballRadius x B₀ A g g' Dv hρ hx0.le hB₀0 (by unfold A; positivity)
    sm2 sm2' (fun k hk => (hpairD k hk).1) (fun ζ hζ k hk => (hpairD k hk).2 ζ hζ) heq
  refine hexp4.symm ▸ ⟨hD, fun ξ hξ => ?_⟩; obtain ⟨hv, hgr⟩ := hbound ξ hξ
  exact tail_bounds hκ0 hρ1 hR.symm hR0.le hR18 hCt hSR hx0 hAle hb st.injective hd
    (hW (Y + siteOfCoords F.top o)) hξ hv hgr
theorem interpolatedSlopesCompareStatement_holds (hStay : interpolatedFramesControlled)
    (hSl : interpolatedSlopeSmallOnTorus) (hEn : PairedEnergiesCompare)
    (hSh : ChartLipschitz.ChartedFieldLipschitz) : interpolatedSlopesCompareStatement := by
  refine eventuallyInParameters_iff.mpr ((eventuallyInParameters_iff.mp hSl).mp
    ((eventuallyInParameters_iff.mp hStay).mp (eventuallyInParameters_iff.mp ?_)))
  intro a ha; refine ⟨2 ^ 40, fun L hL hL0 c hc => ?_⟩
  obtain ⟨C, hC, hEnC⟩ := hEn a L c ha hL hL0 hc
  obtain ⟨⟨hρ, hρ1, hs₀, hδ₂, hκ₂, hK, hC1, hKk⟩, -⟩ := hc.classical
  refine ⟨max 2 (2 * C), fun Ct hCt => ⟨c.δ₂ / 2 ^ 16, by positivity, fun κ hκ0 hκ => ⟨1, one_pos, fun η₃ _ _ _ => ?_⟩⟩⟩
  obtain ⟨S, -, hS⟩ := CellCounting.expWeightSumsBounded L (κ / 2) hL (by positivity)
  obtain ⟨N, hN⟩ := ExponentialPowerBounds.eventually_shifted_pow_mul_exp_neg_lt 0 S 0 hκ0 one_pos
  obtain ⟨M, hM⟩ := ExponentialPowerBounds.eventually_shifted_pow_mul_exp_neg_lt 0 1 0 hκ0
    (show 0 < min (c.s₀ / 64) (1 / (256 * (L : ℝ))) from lt_min (by positivity) (by positivity))
  have hCt1 : 1 ≤ Ct := one_le_two.trans ((le_max_left _ _).trans hCt)
  refine ⟨max (max M N) 64, fun nss hnss => ⟨min (c.s₀ / 2) (1 / (256 * L * Ct)), ?_, fun σ hσ hσle p hp =>
    ⟨0, fun Cs _ E hE' => ⟨64, fun n₀ hn₀ => ⟨0, fun CE _ => ⟨1, fun y₁ hy₁ => ?_⟩⟩⟩⟩⟩⟩
  · have : 0 < Ct := by linarith
    exact lt_min (by positivity) (by positivity)
  · intro hnr hlc t x s F F' V V' Y Y' q ι _ _ j j' o st
    have hσ1 : Ct * σ ≤ 1 / (256 * (L : ℝ)) := by
      have h1 : σ ≤ 1 / (256 * L * Ct) := hσle.trans (min_le_right _ _)
      calc Ct * σ ≤ Ct * (1 / (256 * L * Ct)) := by gcongr
        _ = _ := by field_simp
    refine pairedPartsCompareSmoothly_of (T := ⟨a, L, c, Ct, κ, η₃, nss, σ, p, Cs, E, n₀, CE, y₁⟩)
      (C := C) (S := S) hSh hEnC hC (fun z => (hS F st.top.1 z).1) hL hL0 hδ₂ hκ0 hκ hCt hσ hσ1
      (hσle.trans (min_le_left _ _)) hn₀ hy₁ ((le_max_right _ _).trans hnss) ?_ (hnr t x st.coupling_le) ?_ ?_ st
    · intro q' hq'; obtain ⟨hm, hn⟩ := max_le_iff.mp ((le_max_left _ _).trans (hnss.trans hq'))
      constructor
      · simpa only [pow_zero, one_mul] using (hM q' hm).le
      · simpa only [pow_zero, mul_one] using (hN q' hn).le
    · exact hlc t x st.coupling_le F V s st.top st.small st.interp_mem.1 st.interp_mem.2
    · exact hlc t x st.coupling_le F' V' s st.top' st.small' st.interp_mem.1 st.interp_mem.2

namespace LocalDensityAtFrame
theorem fieldAboveFrame_zero (star : Bool) (a ρ : ℝ) (m : ℕ) (V : F.GaugeField F.top) :
    fieldAboveFrame star a ρ m V 0 = chartedField (frameCoordField star a ρ m V) V := by
  exact congrArg (fun w => chartedField w V) (shiftCoordinates_zero F (frameCoordField star a ρ m V))
end LocalDensityAtFrame
open LocalDensityAtFrame in
theorem expansionAtFrameIsLocalDensity_of_chartEquivariance (hCh : chartEquivarianceStatement) :
    expansionAtFrameIsLocalDensityStatement := fun T hT h64 hTr hFS t x f star hx hf => by
  have hσ := hT.σ_pos
  let w {F : BlockFrame} := frameCoordField (F := F) star T.a T.chainParams.ρA (frameRadius x)
  have top (F : BlockFrame) (hF : IsCubicTopTorus T.L t T.n₀ F) :=
    And.intro (CentredExpansionNearUniformTopProof.isCubicTorusAbove_of_isCubicTopTorus hT.odd_L.pos hF)
      (hCh F T.a (hF.1.symm ▸ hT.odd_L) (hF.extent_ge (by omega)))
  have hcold : ∀ (F : BlockFrame) (V : F.GaugeField F.top) (C : ℝ),
      FrameSmallness star T.a T.chainParams.ρA T.chainParams.δ₂ T.chainParams.κ₂ C T.σ T.chainParams.Kk (frameRadius x) V →
      IsSmallCurvature T.σ (chartedField (w V) V) := fun F V C hs p hp => by
    refine lt_of_lt_of_le (hs.small_curvature p hp) ?_
    split_ifs <;> linarith
  refine ⟨@fun F hF Y V hV => ?_, @fun F hF Y V γ hV => ?_, @fun F hF Y h V hV => ?_⟩
  · exact (hTr t x f F V hx hf hF hV star).1.smooth Y
  · obtain ⟨hlow, hM⟩ := top F hF; obtain ⟨C, hs⟩ := hFS t x F V star hx hF hV
    have hstep := hM.gauge_on_chords γ (w V) (w (gaugeTransform γ V)) V
      fun b hb => Subtype.ext (hs.gauge_covariant b hb γ)
    show cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) f Y 0 (gaugeTransform γ V) =
      cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) f Y 0 V
    simp only [cellCentredExpansion, centredExpansion, fieldAboveFrame_zero]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold subtractTrivial; rw [hstep, hf.gauge_invariant F hlow y _ _ (hcold F V C hs)]
  · obtain ⟨hlow, hM⟩ := top F hF; obtain ⟨C, hs⟩ := hFS t x F V star hx hF hV
    have hstep := hM.translate_on_chords h (w V) (w (translateField h V)) V fun b hb => hs.translation_invariant b hb h
    have hflat : translateField (cellCentre F.depth h) (uniformField F F.depth) = uniformField F F.depth := rfl
    have hcf : IsSmallCurvature T.σ (uniformField F F.depth) :=
      YangMills.Construction.ColdStepAtMirrorFrames.uniformField_small hσ
    show cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) f (Y + h) 0 (translateField h V) =
      cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) f Y 0 V
    simp only [cellCentredExpansion, centredExpansion, fieldAboveFrame_zero]; symm
    refine Finset.sum_equiv (Equiv.addRight (cellCentre F.depth h)) (fun y => ?_) fun y _ => ?_
    · simp only [Finset.mem_filter, hM.depth_sites, true_and, Equiv.coe_addRight,
        hM.enclosingCell_translate, add_left_inj]
    · have hv := hf.translation_invariant F hlow y (cellCentre F.depth h) _ (hcold F V C hs)
      have hu := hf.translation_invariant F hlow y (cellCentre F.depth h) _ hcf; rw [hflat] at hu
      simp only [Equiv.coe_addRight, subtractTrivial]; rw [hstep, hv, hu]
end YangMills.Construction.ColdStepAtMirrorFrames
