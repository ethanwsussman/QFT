import YangMills.Response.Frames.HaarsBetweenCompareProof
import YangMills.Expansion.Observables.KernelsOfTheScoreAboveTheFramesProof
section
open scoped Classical
noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames.GapPartComparison
open BlockAverages Interpolation
variable {F F' : BlockFrame}
theorem _root_.YangMills.Construction.ColdStepAtMirrorFrames.GapTerms.norm_contourAverage_mem_shell (hL : Odd F.blockSide) (W : F.GaugeField F.depth) (V : F.GaugeField F.top)
    (c : F.Site F.top × Fin 4) (h : ∀ (o : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)), o ∈ centredCube F.blockSide →
      ‖contourHolonomyDefect W V c o π - 1‖ ≤ 1 / 2) :
    1 / 2 ≤ ‖BlockAverages.contourAverage W c‖ ∧ ‖BlockAverages.contourAverage W c‖ ≤ 1 := by
  convert BlockAverages.NearBlockMean.norm_contour_bounds hL W c (V c.1 c.2) (fun x hx π => h x π hx) using 1 <;> norm_num
def gapTerm (A : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    (c : F.Site F.top × Fin 4) (η : StepVariable (finiteCells F)) : ℝ :=
  haarGap (A * ‖chartedContourAverage w V c η‖) - haarGap A
private def IsSmallChart (L : ℕ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (p : StepVariable (finiteCells F)) : Prop :=
  ∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2 + stepCoordinates p b.1 b.2‖ ≤ 1 / (10 * (L : ℝ))
theorem gapTerm_bound_of_shell {L : ℕ} {C K A : ℝ} (hMB : AverageDerivBound L C) (hGB : HaarGapDerivativeBoundNearOne K)
    (hC0 : 0 < C) (hK0 : 0 < K) (hF : F.blockSide = L)
    (hs : ∀ i, 2 ≤ F.extent i) (hA : 2 ≤ A) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) (c : F.Site F.top × Fin 4)
    (p : StepVariable (finiteCells F)) (hp : ∀ b ∈ chordBonds (finiteCells F),
      ‖w b.1 b.2 + stepCoordinates p b.1 b.2‖ ≤ 1)
    (hnorm : 1 / 2 ≤ ‖chartedContourAverage w V c p‖ ∧ ‖chartedContourAverage w V c p‖ ≤ 1) :
    TwiceBounded (K * C) (K * (C ^ 2 + C)) (gapTerm A w V c) p := by
  obtain ⟨hsm, hd⟩ := hMB F w V c p hF hs hp
  obtain ⟨hc, hb⟩ := hGB _ (chartedContourAverage w V c) p A hA hsm.contDiffAt hnorm.1 hnorm.2
  refine ⟨hc, fun u => ((hb u 0).1.trans ?_), fun u v => ((hb u v).2.trans ?_)⟩
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hd u 0).1 hK0.le
  · refine (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul (hd u 0).1 (hd v 0).1 (norm_nonneg _) (by positivity)) (hd u v).2)
      hK0.le).trans_eq ?_
    ring
private theorem gapTerm_twiceBounded {L : ℕ} {C K A : ℝ} (hMB : AverageDerivBound L C) (hGB : HaarGapDerivativeBoundNearOne K)
    (hC0 : 0 < C) (hK0 : 0 < K) (hCon : ChartedFieldContourBound) (hF : F.blockSide = L) (hL : Odd L)
    (hs : ∀ i, 2 ≤ F.extent i) (hA : 2 ≤ A) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) (c : F.Site F.top × Fin 4) (p : StepVariable (finiteCells F)) (hp : IsSmallChart L w p) :
    TwiceBounded (K * C) (K * (C ^ 2 + C)) (gapTerm A w V c) p := by
  have hLF : Odd F.blockSide := hF ▸ hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL.pos
  have hp1 : ∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2 + stepCoordinates p b.1 b.2‖ ≤ 1 := fun b hb =>
    (hp b hb).trans (by
      rw [div_le_one (by positivity)]
      linarith)
  have hnorm : 1 / 2 ≤ ‖chartedContourAverage w V c p‖ ∧ ‖chartedContourAverage w V c p‖ ≤ 1 := by
    refine GapTerms.norm_contourAverage_mem_shell hLF _ V c fun h π hh => ?_
    have h1 := hCon F (fun x i => w x i + stepCoordinates p x i) V (1 / (10 * (L : ℝ))) hLF hs (by positivity)
      hp c h π hh
    suffices e : 5 * (F.blockSide : ℝ) * (1 / (10 * (L : ℝ))) = 1 / 2 by rwa [e] at h1
    rw [hF]; field_simp; norm_num
  exact gapTerm_bound_of_shell hMB hGB hC0 hK0 hF hs hA w V c p hp1 hnorm
theorem chartedContourAverage_eq_of_far (hL : Odd F.blockSide)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) (c : F.Site F.top × Fin 4)
    (p : StepVariable (finiteCells F)) (b : FrameChordBond F) (e : EuclideanSpace ℝ (Fin 3))
    (h1 : enclosingCell b.1.1 ≠ c.1) (h2 : enclosingCell b.1.1 ≠ c.1 + unitStep F.top c.2) (t : ℝ) :
    chartedContourAverage w V c (p + t • bondVariation b e) = chartedContourAverage w V c p := by
  unfold chartedContourAverage
  refine ChartSlopeOnTwoTori.contourAverage_eq_of_ne hL c b.1.1 (fun y k hy => ?_) h1 h2
  have hc : stepCoordinates (p + t • bondVariation b e) y k = stepCoordinates p y k := by
    have hne : (y, k) ≠ b.1 := fun h => hy (congrArg Prod.fst h)
    rw [HessianConvexity.stepCoordinates_add, ExponentConvexity.stepCoordinates_smul_bondVariation,
      if_neg hne, add_zero]
  simp only [chartedField, hc]
private theorem interpolatedGapPart_eq (hs : ∀ i, 2 ≤ F.extent i) (s a ρA x : ℝ) (m : ℕ) (z : F.Cell)
    (V : F.GaugeField F.top) : interpolatedGapPart s a ρA x m z V =
      fun η => ∑ d : Fin 4, gapTerm (a * x) (interpCoords s a ρA m V) V (z, d) η := by
  funext η; unfold interpolatedGapPart; symm
  refine Finset.sum_bij (fun d _ => ((z, d) : F.Site F.top × Fin 4)) (fun d _ => ?_) (fun d _ d' _ h => ?_)
    (fun c hc => ?_) (fun d _ => rfl)
  · simp only [Finset.mem_filter, and_true, innerBonds, Finset.mem_product, Finset.mem_univ]
    exact ⟨mem_sitesOfCells_top.2 (CellShares.mem_finiteCells hs _),
      mem_sitesOfCells_top.2 (CellShares.mem_finiteCells hs _)⟩
  · exact (Prod.ext_iff.1 h).2
  · exact ⟨c.2, Finset.mem_univ _, Prod.ext ((Finset.mem_filter.1 hc).2).symm rfl⟩
private theorem gapPartsCompareAt_of_floors (hCon : ChartedFieldContourBound)
    (T : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters) (hT : T.IsOrdered)
    (hFl : ComparisonFloors T) (hFr : ∀ (t : ℕ) (x : ℝ), T.coupling ≤ x → InterpolatedFramesControlledAt T t x)
    {C K : ℝ} (hC0 : 0 < C) (hK0 : 0 < K) (hMB : AverageDerivBound T.L C)
    (hGB : HaarGapDerivativeBoundNearOne K) (hKC : 3 * (4 * (K * C)) * T.σ ≤ 1)
    (hKC2 : 3 * (4 * (K * (C ^ 2 + C))) * T.σ ≤ 1) (hσ2 : 10 * (T.L : ℝ) * (2 * T.Ct + 1) * T.σ ≤ 1) :
    GapPartsCompareAt T := by
  intro t x s F F' V V' Y Y' q ι _ _ j j' o hS
  have hFL := hS.top.1; have hFL' := hS.top'.1
  have hodd : Odd T.L := hT.odd_L; have hoddF : Odd F.blockSide := hFL ▸ hodd
  have hq16 : 16 ≤ q := hFl.blockIndex.trans hS.radius_le; have hagV := hS.agree.2.2.2
  obtain ⟨hsd, hsd'⟩ := hS.extent_bounds (by have := hFl.n₀; omega)
  have hs : ∀ i, 2 ≤ F.extent i := fun i => by have := hsd i; omega
  have hs' : ∀ i, 2 ≤ F'.extent i := fun i => by have := hsd' i; omega
  have hx2 : 2 ≤ x := hFl.coupling.trans hS.coupling_le
  have hσ0 : 0 < T.σ := hT.σ_pos; have hCt1 := hFl.Ct
  have hδ : 0 < T.chainParams.δ₂ := hT.chain_admissible.classical.1.2.2.2.1
  have hκ0 := hT.κ_pos; have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast hodd.pos
  have hsingle := hFr t x hS.coupling_le
  have hsm := (hsingle.single F V s hS.top hS.small hS.interp_mem.1 hS.interp_mem.2).2
  set E1 : ℝ := Real.exp (-(T.chainParams.δ₂ * q / 8)) with hE1
  have hE1le : E1 ≤ 1 :=
    hE1.symm ▸ Real.exp_le_one_iff.2 (by linarith [(show (0 : ℝ) ≤ T.chainParams.δ₂ * q / 8 by positivity)])
  set θ : ℝ := T.Ct * T.σ * E1 with hθd; have hθ0 : 0 ≤ θ := by positivity
  have hθle : θ ≤ T.Ct * T.σ := mul_le_of_le_one_right (by positivity) hE1le
  set r : ℕ := q / 8 + 2 with hr
  have hnearbox := hS.closeOnHalfBall hoddF hsd hsingle (by positivity) hδ (r := r) (by omega) (by omega)
  have ho : WithinRadius r o := fun i => (hS.offsetWithinRadius_eighth i).trans (by omega)
  have ho' : ∀ d, WithinRadius r (o + Pi.single d 1) := fun d i => by
    have := abs_le.mp (hS.offsetWithinRadius_eighth i)
    rw [Pi.add_apply, Pi.single_apply, abs_le]
    split <;> omega
  have hA : 2 ≤ T.a * x := by nlinarith [hT.one_le_a]
  have hρ : 0 < T.ballRadius := div_pos hσ0 (by norm_num)
  have hsmall (b) (hb : b ∈ chordBonds (finiteCells F)) :
      ‖interpCoords s T.a T.chainParams.ρA (frameRadius x) V b.1 b.2‖ + T.ballRadius + θ ≤ 1 / (10 * (T.L : ℝ)) := by
    have h1 : ‖interpCoords s T.a T.chainParams.ρA (frameRadius x) V b.1 b.2‖ ≤ T.Ct * T.σ := hsm.norm_le b hb
    have h2 : T.ballRadius ≤ T.σ := by unfold StepParameters.ballRadius; linarith
    rw [le_div_iff₀ (by positivity)]
    have h3 : (‖interpCoords s T.a T.chainParams.ρA (frameRadius x) V b.1 b.2‖ + T.ballRadius + θ) ≤
        (2 * T.Ct + 1) * T.σ := by nlinarith
    have h4 : 0 ≤ 10 * (T.L : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h4]
  let w := interpCoords s T.a T.chainParams.ρA (frameRadius x) V
  let w' := interpCoords s T.a T.chainParams.ρA (frameRadius x) V'; have hrq : r ≤ q := by omega
  have hsr : ∀ i, 2 * r + 2 < F.extent i := fun i => by have := hsd i; omega
  obtain ⟨Δ, hΔ, heq⟩ := twoChartsGlue F F' Y Y' r θ w w' hoddF hsr hθ0 hnearbox
  have hboxq : ∀ g : Fin 4 → ℤ, WithinRadius r g → WithinRadius q g :=
    fun g hg i => (hg i).trans (by exact_mod_cast hrq)
  have htr (ξ : BondField ι) (d : Fin 4) :
      chartedContourAverage w' V' (Y' + _root_.YangMills.Construction.BlockAverages.siteOfCoords F'.top o, d) (pushforwardField j' ξ) =
        chartedContourAverage w V (Y + _root_.YangMills.Construction.BlockAverages.siteOfCoords F.top o, d) (pushforwardField j ξ + Δ) := by
    unfold chartedContourAverage; symm
    refine TwoTori.contourAverage_chartedField_eq hFL hFL' hodd hs hs' (r := r)
      (fun b hb => hagV b ⟨hboxq _ hb.1, hboxq _ hb.2⟩) (fun g u i hg hu hb => ?_) o d ho (ho' d)
    have huF : u ∈ centredCube F.blockSide := by rw [hFL]; exact hu
    have e4 := AreOffsetPaired.stepCoordinates_eq hS.paired ξ i (hFL.trans hFL'.symm) hoddF hsd hsd' (hboxq _ hg) huF
    rw [add_comm (pushforwardField j ξ) Δ, HessianConvexity.stepCoordinates_add, ← add_assoc]
    exact congrArg₂ (· + ·) (heq g u i hg huF hb) e4
  -- Compare first, then sum over the four directions by the same estimate
  -- used for the local expansion.
  let f (d : Fin 4) := gapTerm (T.a * x) w V (Y + siteOfCoords F.top o, d)
  have hGG (ξ : BondField ι) : interpolatedGapPart s T.a T.chainParams.ρA x (frameRadius x)
    (Y' + siteOfCoords F'.top o) V' (pushforwardField j' ξ) = ∑ d, f d (pushforwardField j ξ + Δ) := by
    rw [interpolatedGapPart_eq hs']
    exact Finset.sum_congr rfl fun d _ => by unfold f gapTerm; rw [htr]
  have hΔn : ‖Δ‖ ≤ θ := (pi_norm_le_iff_of_nonneg hθ0).2 hΔ
  have hcomp (d) (_ : d ∈ (Finset.univ : Finset (Fin 4))) (ξ : BondField ι) (hξ : ξ ∈ openPolyball ι T.ballRadius) :
      ValueAndSlopeComparison (K * C * θ) (K * (C ^ 2 + C) * θ)
        (fun x => f d (pushforwardField j x)) (fun x => f d (pushforwardField j x + Δ)) ξ := by
    have hA' (k) (e : BondVector) (he : ‖e‖ = 1) : ‖LocalCalculus.pushforwardFieldCLM j (bondVariation k e)‖ ≤ 1 := by
      rw [LocalCalculus.pushforwardFieldCLM_apply, LocalCalculus.pushforwardField_bondVariation j hS.injective]
      exact (show ‖bondVariation (j k) e‖ = ‖e‖ from Pi.norm_single _).trans_le he.le
    suffices h : ∀ t ∈ Set.Icc (0 : ℝ) 1, TwiceBounded (K * C) (K * (C ^ 2 + C)) (f d)
        (pushforwardField j ξ + t • Δ) by
      simpa only [zero_add, add_comm Δ, LocalCalculus.pushforwardFieldCLM_apply] using
        TwiceBounded.compare (w := 0) (w' := Δ) (ξ := ξ) (f := f d) (by positivity : 0 ≤ K * C)
          (by positivity : 0 ≤ K * (C ^ 2 + C)) hA' (by simpa using hΔn : ‖Δ - 0‖ ≤ θ)
          (by simpa only [zero_add, add_sub_cancel_right, LocalCalculus.pushforwardFieldCLM_apply] using h)
    refine @fun t ht => gapTerm_twiceBounded hMB hGB hC0 hK0 hCon hFL hodd hs hA w V _ _ fun b hb => ?_
    refine (norm_add_le _ _).trans (le_trans ?_ (hsmall b hb)); rw [add_assoc]
    refine add_le_add le_rfl (ChartShift.norm_stepCoordinates_le _ (fun k => ?_) (by positivity) _ _)
    exact (norm_add_le _ _).trans (add_le_add
      (LocalCalculus.norm_pushforwardField_apply_le j hS.injective ξ hρ.le (fun l => (hξ l).le) k)
      ((IteratedDerivative.RayGradient.norm_smul_le_of_mem_unitInterval ht (Δ k)).trans (hΔ k)))
  obtain ⟨hsmooth, hb⟩ := sum_diff_bounds Finset.univ _ _ T.ballRadius _ _ hcomp
  refine ⟨?_, hS.weightedCompare hoddF hsd (by linarith) (by linarith) hκ0 hFl.κ hKC hKC2 ?_⟩
  · simpa only [hGG, interpolatedGapPart_eq hs, ← Finset.sum_sub_distrib] using! hsmooth
  · simp only [hGG, interpolatedGapPart_eq hs, ← Finset.sum_sub_distrib]
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, hθd, hE1, mul_assoc, f, w] using! hb
theorem gapPartsCompare_proof (hfr : interpolatedFramesControlled) (hG : HaarGapOfNormNearOne)
    (hCon : ChartedFieldContourBound) : GapPartsCompare := by
  obtain ⟨K, hK0, hK⟩ := hG
  choose! C hC0 hC using ChartedContourAverage.chartedContourAverageSmooth
  apply eventuallyInParameters_iff.mpr
  filter_upwards [eventuallyInParameters_iff.mp hfr, stepParameters_eventually_ordered,
    eventuallyInParameters_iff.mp eventually_comparisonFloors,
    stepParameters_eventually_scaled_width (fun _ L _ _ => 3 * (4 * (K * C L))) one_pos,
    stepParameters_eventually_scaled_width (fun _ L _ _ => 3 * (4 * (K * (C L ^ 2 + C L)))) one_pos,
    stepParameters_eventually_scaled_width (fun _ L _ Ct => 10 * (L : ℝ) * (2 * Ct + 1)) one_pos]
    with T hFr hT hFl hKC hKC2 hσ
  exact gapPartsCompareAt_of_floors hCon T hT hFl hFr (hC0 T.L hT.odd_L) hK0 (hC T.L hT.odd_L) hK hKC hKC2 hσ
end YangMills.Construction.ColdStepAtMirrorFrames.GapPartComparison
end
noncomputable section
open YangMills.Construction.BlockAverages
namespace YangMills.Construction.ColdStepAtMirrorFrames.CellEnergyKernels
variable {F : BlockFrame} {k : ℕ}
-- Both kinds of directions move only bonds based in the indicated cell.
def directionBonds (q : ChartDirection F) := sitesOfCells {directionCell q} F.depth ×ˢ (Finset.univ : Finset (Fin 4))

theorem directionCell_of_move {q : ChartDirection F} {y : F.Cell} {i : Fin 4}
    (h : directionMove q y i ≠ 0) : directionCell q = y := by
  rcases q with p | p
  · simp [directionMove] at h
  · by_contra hn; simp [directionMove, show p.1 ≠ y from hn] at h

theorem directionCell_of_moves {q : ChartDirection F} {b : F.Site F.depth × Fin 4}
    (h : directionCoordinate q b.1 b.2 ≠ 0 ∨ (IsCrossingBond b ∧ directionMove q (enclosingCell b.1) b.2 ≠ 0)) :
    directionCell q = enclosingCell b.1 := by
  rcases h with h | ⟨-, h⟩
  · rcases q with p | p
    · by_contra hn
      have hp : p.1 ≠ b.1 := fun e => hn (congrArg enclosingCell e); simp [directionCoordinate, hp] at h
    · simp [directionCoordinate] at h
  · exact directionCell_of_move h

theorem direction_bounds (q : Fin k → ChartDirection F) (hu : ∀ l, ‖directionVector (q l)‖ = 1) :
    (∀ l (b : F.Site F.depth × Fin 4), ‖directionCoordinate (q l) b.1 b.2‖ ≤ 1) ∧
      ∀ l y i, ‖directionMove (q l) y i‖ ≤ 1 := by
  constructor
  · intro l b; have h := hu l
    revert h; cases q l <;> intro h
    · simp only [directionCoordinate]; split_ifs; exact h.le; simp
    · simp [directionCoordinate]
  · intro l y i; have h := hu l
    revert h; cases q l <;> intro h
    · simp [directionMove]
    · simp only [directionMove]; split_ifs; exact h.le; simp
theorem directionCell_of_touches {q : Fin k → ChartDirection F} (l : Fin k) (cb : F.Cell × Fin 4)
    (h : ParameterTouchesBond (fun m => directionCoordinate (q m)) (fun m => directionMove (q m)) l cb) :
    directionCell (q l) = cb.1 ∨ directionCell (q l) = cb.1 + unitStep F.top cb.2 := by
  rcases h with h | ⟨b, hb, hr⟩
  · exact Or.inl (directionCell_of_move (q := q l) h)
  · rwa [directionCell_of_moves (q := q l) (b := b) hr]

theorem abs_sum_le_of_incident_support (B : Finset (F.Cell × Fin 4)) (Y : F.Cell)
    (f : F.Cell × Fin 4 → ℝ) {C A E : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hle : ∀ b, |f b| ≤ C) (hsupp : ∀ b ∈ B, f b ≠ 0 → b ∈ bondsAtCell Y ∧ 1 ≤ A * E) :
    |∑ b ∈ B, f b| ≤ 8 * C * A * E := by
  let R := B.filter (fun b => f b ≠ 0)
  have hlocal (b) (hb : b ∈ R) := hsupp b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
  have hcard : (R.card : ℝ) ≤ 8 := by
    exact_mod_cast (Finset.card_le_card (show R ⊆ bondsAtCell Y from fun b hb => (hlocal b hb).1)).trans
      (card_bondsAtCell_le Y)
  rw [← Finset.sum_filter_ne_zero B]
  calc |∑ b ∈ R, f b| ≤ ∑ b ∈ R, |f b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ R, C * (A * E) := Finset.sum_le_sum fun b hb => (hle b).trans (le_mul_of_one_le_right hC (hlocal b hb).2)
    _ = (R.card : ℝ) * (C * (A * E)) := by simp
    _ ≤ 8 * (C * (A * E)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

theorem cellSupDist_le_one_of_bond_endpoints {b : F.Cell × Fin 4} {y z : F.Cell} (hy : y =
    b.1 ∨ y = b.1 + unitStep F.top b.2) (hz : z = b.1 ∨ z = b.1 + unitStep F.top b.2) : cellSupDist y z ≤ 1 := by
  rcases hy with h | h <;> rcases hz with e | e <;> rw [h, e]
  · simp [BlockLines.cellSupDist_self]
  · exact BlockWeights.cellSupDist_add_unitStep_le _ _
  · rw [BlockLines.cellSupDist_comm]; exact BlockWeights.cellSupDist_add_unitStep_le _ _
  · simp [BlockLines.cellSupDist_self]


end YangMills.Construction.ColdStepAtMirrorFrames.CellEnergyKernels
namespace YangMills.Construction.WeightedResponses
open YangMills.Construction.ColdStepAtMirrorFrames
open BlockOffsets CellEnergyKernels in
theorem siteShareKernelBoundAt_of_coldEstimates (rate : ℝ → ℝ) (hrate : ∀ t, 0 < t → rate t ≤ 3 * t)
    (hch : ColdEstimatesAtEveryDepth) (hth : TranslatedChartCompositeBound) : SiteShareKernelBoundAt rate := by
  obtain ⟨C1, hC10, hth⟩ := hth
  intro a L c ha hLo hL40 hc; obtain ⟨N, hN0, hNc⟩ := hch a L c ha hLo hL40 hc
  let M : ℕ := 4 * L ^ 4; set Nx : ℕ → ℝ := fun k => ∑ p ∈ Finset.range (k + 1), N p with hNx
  have hNx0 (k) : 0 ≤ Nx k := Finset.sum_nonneg fun p _ => (hN0 p).le
  let R := Real.exp (c.δ₁ * 3); have hR : 0 < R := Real.exp_pos _
  refine ⟨fun k => C1 k M * Nx k * R + 1, fun k => ?_, ?_⟩
  · positivity [hC10 k M, hNx0 k]
  intro F w V hF hS y k q; have hFL : F.blockSide = L := hF.1
  obtain ⟨hLF, hs⟩ := SmallFrames.blockSide_odd_and_extent_ge hLo hF
  set ξ : Fin k → F.Site F.depth → Fin 4 → imaginaryQuaternions := fun l => directionCoordinate (q l) with hξdef
  set μ : Fin k → F.Site F.top → Fin 4 → imaginaryQuaternions := fun l => directionMove (q l) with hμdef
  have hpos : ∀ i, 0 < F.extent i := F.extent_ge_of_lower hs (by omega)
  have hJ : ∀ l b, ParameterMovesBond ξ μ l b → b ∈ directionBonds (q l) :=
    fun l b h => Finset.mem_product.2 ⟨BlockLines.mem_sitesOfCells_of_enclosingCell_mem hLF
      (ColdStepAtMirrorFrames.blocksCoverLowerLevel F hLF hpos b.1)
      (Finset.mem_singleton.2 (directionCell_of_moves (q := q l) (b := b) h).symm), Finset.mem_univ _⟩
  have hHold : ColdEstimatesBelow a c.δ₁ N (chartedField w V) :=
    hNc.1 F c.σA _ hF hc.positivity.2.2.2.1 le_rfl hS.small_curvature
  let e := Real.exp (-(rate c.δ₁ * (directionReach (enclosingCell y) q : ℝ)))
  have he0 : 0 < e := Real.exp_pos _
  have hthy := hth F (minimalSiteShare a y) w V k ξ μ (fun l => directionBonds (q l)) M (Nx k * (R * e)) (fun i =>
    (F.period_pos_of_pos hLF.pos (i := i) (hpos i) F.depth).ne') hJ (fun n b X => hHold.siteShare_analytic y n b X)
  refine ⟨hthy.1, fun hk1 hu => ?_⟩; obtain ⟨hξ, hμ⟩ := direction_bounds q hu
  have hw1 (b : F.Site F.depth × Fin 4) : ‖w b.1 b.2‖ ≤ 1 ∨ IsAxialTreeBond b := by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L from hLo.pos)
    refine or_iff_not_imp_right.mpr fun ht => ?_
    refine (hS.coord_small b ((blocksCoverLowerLevel.mem_chordBonds_iff hLF hpos b).mpr ht)).trans ?_
    rw [div_le_one (by positivity)]; linarith only [hL1]
  have hcard (l) : (directionBonds (q l)).card ≤ M := by
    have hc := BlockLines.card_bonds_from_sites_le (B := {directionCell (q l)})
      (s := directionBonds (q l)) hLF fun _ hb => (Finset.mem_product.1 hb).1
    simpa [M, BlockFrame.top, hFL] using hc
  have hcell : ∀ l b, b ∈ directionBonds (q l) → enclosingCell b.1 = directionCell (q l) :=
    fun _ _ hb => Finset.mem_singleton.1 (BlockLines.enclosingCell_mem hLF (Finset.mem_product.1 hb).1)
  have hbound (p : ℕ) (b : Fin p → F.Site F.depth × Fin 4) (X : Fin p → imaginaryQuaternions) (hp : 1 ≤ p)
      (hpk : p ≤ k) (hX : AreUnitVectors X) (hcomp : ∀ l, ∃ m, b m ∈ directionBonds (q l)) :
      |bondDeriv (minimalSiteShare a y) (chartedField w V) b X| ≤ Nx k * (R * e) := by
    have h1 := hHold.siteShare_deriv_decay y p b X hp hX
    -- The block side gives room for three units of decay per cell.
    have hd : F.blockSide * directionReach (enclosingCell y) q ≤ bondListDist y b + F.blockSide := by
      have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
      obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ hne
        (fun i => cellSupDist (enclosingCell y) (directionCell (q i)))
      rw [directionReach, hl]
      obtain ⟨m, hm⟩ := hcomp l; rw [← hcell l _ hm]
      exact (blockSide_mul_cellSupDist_enclosingCell_le hLF y (b m).1).trans
        (Nat.add_le_add_right (Finset.le_sup (f := fun i => siteSupDist y (b i).1) (Finset.mem_univ m)) _)
    rw [hFL] at hd
    have hδ : 0 < c.δ₁ := hc.positivity.1
    have h2 : Real.exp (-c.δ₁ * (bondListDist y b : ℝ)) ≤ R * e := by
      have hscale := Nat.mul_le_mul_right (directionReach (enclosingCell y) q - 1) (show 3 ≤ L by omega)
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one] at hscale
      have hh : 3 * (directionReach (enclosingCell y) q : ℝ) ≤ (bondListDist y b : ℝ) + 3 := by
        exact_mod_cast (show 3 * directionReach (enclosingCell y) q ≤ bondListDist y b + 3 by omega)
      unfold R e; rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left hh hδ.le,
        mul_le_mul_of_nonneg_right (hrate _ hδ) (show (0 : ℝ) ≤ directionReach (enclosingCell y) q by positivity)]
    have h3 : N p ≤ Nx k := Finset.single_le_sum (f := fun p => N p) (fun p _ => (hN0 p).le)
      (Finset.mem_range.mpr (by omega))
    exact h1.trans (mul_le_mul h3 h2 (Real.exp_pos _).le (hNx0 k))
  refine (hthy.2 hw1 hξ hμ hcard (mul_nonneg (hNx0 k) (mul_nonneg hR.le he0.le)) hk1 hbound).trans ?_
  have hC : C1 k M * Nx k * R ≤ C1 k M * Nx k * R + 1 := le_add_of_nonneg_right zero_le_one
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hC he0.le
end YangMills.Construction.WeightedResponses
namespace YangMills.Construction.ColdStepAtMirrorFrames
open CellEnergyKernels BlockOffsets in
theorem cellEnergyKernelBound_of_shares {rate : ℝ → ℝ} (hr : ∀ t, 0 < t → 0 < rate t)
    (hshare : WeightedResponses.SiteShareKernelBoundAt rate) (hfit : BlockFitAnalyticAlongTranslates)
    : CellEnergyKernelBoundAt rate := by
  intro a L c ha hLo hL40 hc; obtain ⟨C, hC, hshare⟩ := hshare a L c ha hLo hL40 hc
  obtain ⟨C2, hC20, hfit⟩ := hfit L hLo; have hδ : 0 < (rate c.δ₁) := hr _ hc.positivity.1
  let M := L ^ 4; refine ⟨fun k => (M : ℝ) * C k + a / 2 * (8 * C2 k k * Real.exp (rate c.δ₁)), fun k => ?_, ?_⟩
  · have hM : 0 < M := pow_pos hLo.pos _
    positivity [hC k, hC20 k k]
  intro F w V hF hS Y k q; have hFL : F.blockSide = L := hF.1
  obtain ⟨hLF, hs⟩ := SmallFrames.blockSide_odd_and_extent_ge hLo hF
  set ξ : Fin k → F.Site F.depth → Fin 4 → imaginaryQuaternions := fun l => directionCoordinate (q l) with hξdef
  set μ : Fin k → F.Site F.top → Fin 4 → imaginaryQuaternions := fun l => directionMove (q l) with hμdef
  set fitc : F.Site F.top × Fin 4 → (Fin k → ℝ) → ℝ := fun cb σ =>
    blockFit (translatedChart w V ξ μ σ) (translatedTop V μ σ) cb with hfitc
  set Ys := (sitesOfCells (finiteCells F) F.depth).filter (fun y => enclosingCell y = Y) with hYs
  set B := (innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y ∨ c.1 + unitStep F.top c.2 = Y) with hBdef
  have hblock : cellEnergyAlong a Y w V q = (fun σ => ∑ y ∈ Ys, minimalSiteShare a y (translatedChart w V ξ μ σ)) +
      (a / 2) • (fun σ => ∑ cb ∈ B, fitc cb σ) := rfl
  set e : ℝ := Real.exp (-((rate c.δ₁) * (directionReach Y q : ℝ))) with he; have he0 : 0 < e := Real.exp_pos _
  have hA1 (y) : AnalyticAt ℝ (fun σ => minimalSiteShare a y (translatedChart w V ξ μ σ)) 0 := (hshare F w V hF hS y k q).1
  have hfc := fun cb => hfit F w V k ξ μ cb hFL hs hS.coord_small
  have hSumY : AnalyticAt ℝ (fun σ => ∑ y ∈ Ys, minimalSiteShare a y (translatedChart w V ξ μ σ)) 0 :=
    Finset.analyticAt_fun_sum _ fun y _ => hA1 y
  have hSumB : AnalyticAt ℝ (fun σ => ∑ cb ∈ B, fitc cb σ) 0 := Finset.analyticAt_fun_sum _ fun cb _ => (hfc cb).1
  have hm : AnalyticAt ℝ ((a / 2) • (fun σ => ∑ cb ∈ B, fitc cb σ)) 0 := (analyticAt_const (v := a / 2)).mul hSumB
  refine ⟨by rw [hblock]; exact hSumY.add hm, fun hk1 hu => ?_⟩
  obtain ⟨hξ, hμ⟩ := direction_bounds q hu
  set units : Fin k → Fin k → ℝ := fun l => Pi.single l 1 with hunits
  have hsum2 : |∑ cb ∈ B, iteratedFDeriv ℝ k (fitc cb) 0 units| ≤ 8 * C2 k k * Real.exp (rate c.δ₁) * e := by
    refine abs_sum_le_of_incident_support B Y _ (hC20 k k) (Real.exp_pos _).le he0.le
      (fun cb => (hfc cb).2.1 hξ hμ k units PlainAlignment.norm_single_le_one) fun cb hcb hne => ?_
    have ht (l) : ParameterTouchesBond ξ μ l cb := by
      by_contra h; apply hne
      refine CoordinateJetScaling.fullJet_eq_zero_of_update (f := fitc cb) l fun σ => ?_
      refine (hfc cb).2.2 _ _ fun l' hl' => ?_
      simp [Function.update_of_ne (show l' ≠ l from fun e => h (e ▸ hl'))]
    have hib : Y = cb.1 ∨ Y = cb.1 + unitStep F.top cb.2 := (Finset.mem_filter.mp hcb).2.imp Eq.symm Eq.symm
    refine ⟨mem_bondsAtCell hib, ?_⟩
    have hdiam : directionReach Y q ≤ 1 := Finset.sup_le fun l _ =>
      cellSupDist_le_one_of_bond_endpoints (b := cb) hib (directionCell_of_touches (q := q) l cb (ht l))
    rw [he, ← Real.exp_add]
    exact Real.one_le_exp (by nlinarith [(show (directionReach Y q : ℝ) ≤ 1 by exact_mod_cast hdiam)])
  have hsum1 : |∑ y ∈ Ys, iteratedFDeriv ℝ k (fun σ => minimalSiteShare a y (translatedChart w V ξ μ σ)) 0 units| ≤
      (M : ℝ) * (C k * e) := by
    refine CellCounting.abs_sum_le_mul_of_card_le ?_ (mul_nonneg (hC k).le he0.le) fun y hy => ?_
    · simpa [Ys, M, BlockFrame.top, hFL] using
        WeightedAverages.Sums.card_sitesOfCells_enclosingCell_le hLF (finiteCells F) F.depth Y
    · simpa only [((Finset.mem_filter.mp hy).2 : enclosingCell y = Y)] using! (hshare F w V hF hS y k q).2 hk1 hu
  rw [cellEnergyKernel, hblock, iteratedFDeriv_add_apply hSumY.contDiffAt hm.contDiffAt,
    iteratedFDeriv_const_smul_apply hSumB.contDiffAt, iteratedFDeriv_fun_sum_apply (f := fitc)
    (u := B) fun cb _ => (hfc cb).1.contDiffAt, iteratedFDeriv_fun_sum_apply fun y _ => (hA1 y).contDiffAt]
  simp only [ContinuousMultilinearMap.add_apply, ContinuousMultilinearMap.smul_apply, smul_eq_mul,
    ContinuousMultilinearMap.sum_apply]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos (by positivity : 0 < a / 2)]
  have h3 := mul_le_mul_of_nonneg_left hsum2 (by positivity : 0 ≤ a / 2)
  simpa only [add_mul, mul_assoc] using add_le_add hsum1 h3
theorem cellEnergyKernelBound_of_estimates (hch : ColdEstimatesAtEveryDepth) (hth : TranslatedChartCompositeBound)
    (hfit : BlockFitAnalyticAlongTranslates) : CellEnergyKernelBound :=
  cellEnergyKernelBound_of_shares (rate := id) (fun _ h => h)
    (WeightedResponses.siteShareKernelBoundAt_of_coldEstimates id
      (fun t ht => by change t ≤ 3 * t; linarith) hch hth) hfit
end YangMills.Construction.ColdStepAtMirrorFrames
end

namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages
open CellEnergyKernels BlockOffsets in
theorem chartEnergyKernelBound_holds (hch : ColdEstimatesAtEveryDepth)
    (hth : TranslatedChartCompositeBound) (hfit : BlockFitAnalyticAlongTranslates)
    (hsum : sumCellSharesEqAction) (hdec : ExpDecaySumBounded) : ChartEnergyKernelBound := by
  -- Use two units of cell decay for the diameter and sum the remaining one.
  have hshare := WeightedResponses.siteShareKernelBoundAt_of_coldEstimates (fun t => 3 * t) (fun _ _ => le_rfl) hch hth
  have hcell := cellEnergyKernelBound_of_shares (rate := fun t => 3 * t)
    (fun t ht => by change 0 < 3 * t; positivity) hshare hfit
  intro a L c ha hLo hL40 hc; obtain ⟨C, hC, hcell⟩ := hcell a L c ha hLo hL40 hc
  have hδ : 0 < c.δ₁ := hc.positivity.1; obtain ⟨S, hS, hdec⟩ := hdec c.δ₁ hδ
  refine ⟨fun k => C k * S, fun k => mul_pos (hC k) hS, fun F w V hF hpt k q => ?_⟩
  obtain ⟨hLF, hs⟩ := SmallFrames.blockSide_odd_and_extent_ge hLo hF
  have hsplit : chartRestriction a w V q = fun σ => ∑ Y ∈ finiteCells F, cellEnergyAlong a Y w V q σ :=
    funext fun σ => (hsum F a (fun x i => w x i + ∑ l, σ l • directionCoordinate (q l) x i)
      (leftTranslate (fun y i => ∑ l, σ l • directionMove (q l) y i) V) (by linarith) hLF hs).2.symm
  have hA (Y) := (hcell F w V hF hpt Y k q).1; refine ⟨?_, ?_⟩
  · rw [hsplit]; exact Finset.analyticAt_fun_sum _ fun Y _ => hA Y
  intro hk hu
  have heq : chartMixedDeriv a w V q = ∑ Y ∈ finiteCells F, cellEnergyKernel a Y w V q := by
    unfold chartMixedDeriv cellEnergyKernel
    rw [hsplit, iteratedFDeriv_fun_sum_apply fun Y _ => (hA Y).contDiffAt]
    simp only [ContinuousMultilinearMap.sum_apply]
  let z := directionCell (q ⟨0, by omega⟩)
  let E := Real.exp (-(c.δ₁ * directionDiameter q)); have hE : 0 < E := Real.exp_pos _
  have hle (Y : F.Cell) : directionDiameter q + cellSupDist z Y ≤ 3 * directionReach Y q := by
    have h (l) : cellSupDist Y (directionCell (q l)) ≤ directionReach Y q :=
      Finset.le_sup (f := fun i => cellSupDist Y (directionCell (q i))) (Finset.mem_univ l)
    have h' (l) : cellSupDist (directionCell (q l)) Y ≤ directionReach Y q :=
      (BlockLines.cellSupDist_comm _ _).trans_le (h l)
    rw [show 3 * directionReach Y q = directionReach Y q + directionReach Y q + directionReach Y q by omega]
    exact Nat.add_le_add (Finset.sup_le fun i _ => Finset.sup_le fun j _ =>
      (BlockLines.cellSupDist_le_add _ Y _).trans (Nat.add_le_add (h' i) (h j))) (h' ⟨0, by omega⟩)
  refine heq.symm ▸ (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ Y ∈ finiteCells F, C k * E * Real.exp (-(c.δ₁ * cellSupDist z Y)) := by
      refine Finset.sum_le_sum fun Y _ => ((hcell F w V hF hpt Y k q).2 (by omega) hu).trans ?_
      rw [mul_assoc (C k) E]; refine mul_le_mul_of_nonneg_left ?_ (hC k).le
      unfold E; rw [← Real.exp_add, Real.exp_le_exp]
      have hh : (directionDiameter q : ℝ) + cellSupDist z Y ≤ 3 * (directionReach Y q : ℝ) := by
        exact_mod_cast hle Y
      nlinarith only [mul_le_mul_of_nonneg_left hh hδ.le]
    _ ≤ C k * E * S := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hdec F F.top z (finiteCells F)) (mul_nonneg (hC k).le hE.le)
    _ = C k * S * E := mul_right_comm _ _ _
end YangMills.Construction.ColdStepAtMirrorFrames

namespace YangMills.Construction.ColdStepAtMirrorFrames.GapTerms
open YangMills.Construction.BlockAverages
variable {F : BlockFrame}
theorem stepCoordinates_zero : stepCoordinates (0 : StepVariable (finiteCells F)) = fun _ _ => 0 :=
  funext fun x => funext fun i => (stepCoordinateMap (finiteCells F) x i).map_zero
open GapPartComparison

private theorem zero_off_line {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P → ℝ} {u : P} (h : ∀ p (t : ℝ), g (p + t • u) = g p) (p : P) : fderiv ℝ g p u = 0 := by
  by_cases hd : DifferentiableAt ℝ g p
  · rw [← hd.lineDeriv_eq_fderiv]; simp [lineDeriv, h p]
  · simp [fderiv_zero_of_not_differentiableAt hd]

theorem gapTermsChartBounds_holds (hK : HaarGapOfNormNearOne) : GapTermsChartBounds := by
  intro L hL; obtain ⟨C, hC0, hC⟩ := ChartedContourAverage.chartedContourAverageSmooth L hL
  obtain ⟨K, hK0, hK⟩ := hK; let J := K * (C ^ 2 + C)
  refine ⟨8 * J, by positivity, fun F V w A hFL hs hA hw hcon => ?_⟩
  subst hFL; let g := gapTerm A w V
  have bound (c : F.Site F.top × Fin 4) : TwiceBounded (K * C) J (g c) 0 := by
    refine gapTerm_bound_of_shell hC hK hC0 hK0 rfl hs hA w V c 0 (@fun b hb => ?_) ?_
    · simpa only [stepCoordinates_zero, add_zero] using hw b hb
    · simp only [chartedContourAverage, stepCoordinates_zero, add_zero]
      exact norm_contourAverage_mem_shell hL _ V c (hcon c)
  let B := innerBonds (finiteCells F) F.top
  rw [show readInChart (gapExcessSum A) w V = fun ζ => ∑ c ∈ B, g c ζ from rfl]
  have hsum := Calculus.fderivFinsetSum _ _ B g 0 (fun c _ => (bound c).smooth)
  refine ⟨hsum.1, fun b b' e e' => ?_⟩
  let u := bondVariation b e; let v := bondVariation b' e'
  obtain ⟨hf1, hf2⟩ := hsum.2 u v
  have hu : ‖u‖ = ‖e‖ := Pi.norm_single _; have hv : ‖v‖ = ‖e'‖ := Pi.norm_single _
  let near := fun (d : FrameChordBond F) (c : F.Site F.top × Fin 4) =>
    enclosingCell d.1.1 = c.1 ∨ enclosingCell d.1.1 = c.1 + unitStep F.top c.2
  have flat (d : FrameChordBond F) (x : BondVector) (c) (hc : ¬ near d c) (p) (t : ℝ) :
      g c (p + t • bondVariation d x) = g c p := by
    have he := chartedContourAverage_eq_of_far hL w V c p d x (fun h => hc (.inl h)) (fun h => hc (.inr h)) t
    simp only [g, gapTerm, he]
  have total (f : F.Site F.top × Fin 4 → ℝ) (X : ℝ) (hX : 0 ≤ X)
      (hb : ∀ c, |f c| ≤ X) (hz : ∀ c, ¬ near b c → f c = 0) : |∑ c ∈ B, f c| ≤ 8 * X := by
    have hsupp (c) (_ : c ∈ B) (h : f c ≠ 0) :
        c ∈ CellEnergyKernels.bondsAtCell (enclosingCell b.1.1) ∧ 1 ≤ (1 : ℝ) * 1 :=
      ⟨CellEnergyKernels.mem_bondsAtCell (Classical.byContradiction fun hn => h (hz c hn)), by simp⟩
    simpa only [mul_one] using CellEnergyKernels.abs_sum_le_of_incident_support B
      (enclosingCell b.1.1) f hX zero_le_one zero_le_one hb hsupp
  let D := fun c p => fderiv ℝ (g c) p u
  have hz (c) (hc : ¬ near b c) : D c = fun _ => 0 := funext (zero_off_line (flat b e c hc))
  constructor
  · rw [hf1, mul_assoc 8]; refine total _ _ (by positivity) (fun c => ?_) (fun c hc => congrFun (hz c hc) 0)
    refine ((bound c).first u).trans ?_
    rw [hu]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg C))
      hK0.le) (norm_nonneg _)
  · rw [hf2]; have hd (c) (hc : ¬ near b c) : fderiv ℝ (D c) 0 v = 0 := by simp [hz c hc]
    by_cases close : siteSupDist b.1.1 b'.1.1 ≤ 10 * F.blockSide
    · rw [if_pos close, mul_assoc 8 J ‖e‖, mul_assoc 8]
      refine total _ _ (by positivity) (fun c => ?_) hd; simpa only [hu, hv] using (bound c).second u v
    rw [if_neg close, zero_mul, zero_mul]; refine abs_nonpos_iff.mpr (Finset.sum_eq_zero fun c _ => ?_)
    by_cases h : near b c
    · have hfar : ¬ near b' c := fun h' => by
        apply close
        let y := enclosingCell b.1.1; let z := enclosingCell b'.1.1
        have hdist : siteSupDist y z ≤ 1 := CellEnergyKernels.cellSupDist_le_one_of_bond_endpoints (b := c) h h'
        have hcmp := SiteCellDistance.siteSupDist_le_blockSide hL b.1.1 b'.1.1
        have h2 : (siteSupDist y z : ℝ) ≤ 1 := by exact_mod_cast hdist
        change (siteSupDist b.1.1 b'.1.1 : ℝ) ≤ (F.blockSide : ℝ) * ((siteSupDist y z : ℝ) + 1) at hcmp
        have : (siteSupDist b.1.1 b'.1.1 : ℝ) ≤ 10 * (F.blockSide : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) F.blockSide]
        exact_mod_cast this
      refine zero_off_line (g := D c) (u := v) (@fun p t => ?_) 0
      have he : (fun z => g c (z + t • v)) = g c := funext fun z => flat b' e' c hfar z t
      unfold D; rw [← fderiv_comp_add_right (𝕜 := ℝ) (f := g c) (x := p) (t • v), he]
    · exact hd c h
end YangMills.Construction.ColdStepAtMirrorFrames.GapTerms
end
namespace YangMills.Construction.SummableBounds
open BlockAverages ColdStepAtMirrorFrames
theorem haarGapExcessBounded (h : HaarGapScaleBounds) : ScaledVariables.HaarGapExcessBounded := by
  obtain ⟨C, hC, hb⟩ := h (show IsCompact (Set.Icc (1 / 2 : ℝ) 1) from isCompact_Icc)
    id 0 (fun _ _ => contDiffAt_id) (fun _ hr => lt_of_lt_of_le (by norm_num) hr.1)
  refine ⟨C, hC.le, fun F a x W V c hL ha hx hh => ?_⟩
  have hr := ColdStepAtMirrorFrames.GapTerms.norm_contourAverage_mem_shell hL W V c hh
  simpa only [haarGapExcess, norm_iteratedFDeriv_zero, Real.norm_eq_abs, id_eq] using
    hb (a * x) (by nlinarith) ‖BlockAverages.contourAverage W c‖ hr 0 le_rfl
end YangMills.Construction.SummableBounds
