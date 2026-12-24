import YangMills.StepBounds.FrameEstimates
section
namespace YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages YangMills.Construction.Interpolation
private theorem interpolatedBlockExpansion_eq {F : BlockFrame} (s a ρA : ℝ) (m : ℕ)
    (f : LocalFamily) (V : F.GaugeField F.top) (hodd : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i) (z : F.Cell)
    (η : StepVariable (finiteCells F)) : interpolatedBlockExpansion s a ρA m f z η V =
      ∑ u ∈ centredCube F.blockSide, subtractTrivial f F (cellCentre F.depth z + _root_.YangMills.Construction.BlockAverages.siteOfCoords F.depth u)
        (chartedField (shiftCoordinates (interpCoords s a ρA m V) η) V) :=
  BlockOffsets.sum_block_eq hodd hs z fun y => interpolatedExpansion s a ρA m f y η V
private theorem shifted_small {F : BlockFrame} {s a ρA c σ : ℝ} {m : ℕ} {V : F.GaugeField F.top}
    (hsm : InterpolatedFrameSmall s a ρA c σ m V) (hσ : 0 < σ)
    (hone : c * σ + 3 * (σ / 64) ≤ 1) (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ 3 * (σ / 64)) :
    IsSmallCurvature σ (chartedField (shiftCoordinates (interpCoords s a ρA m V) η) V) ∧
      ∀ b ∈ chordBonds (finiteCells F), ‖shiftCoordinates (interpCoords s a ρA m V) η b.1 b.2‖ ≤ 1 := by
  have hcurv := hsm.small_curvature
  change IsSmallCurvature _ (chartedField (shiftCoordinates (interpCoords s a ρA m V) 0) V) at hcurv
  rw [shiftCoordinates_zero] at hcurv
  obtain ⟨h, hbound⟩ := ChartShift.shift_bounds TheStatementsProvedTogether.chartedField_lipschitz
    (σ' := σ) (w := interpCoords s a ρA m V) hsm.norm_le hcurv (by positivity) (by linarith) hη
  exact ⟨h, fun b hb => (hbound b hb).trans hone⟩
private structure SeriesExpansionBounds (C : ℝ) (T : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters) : Prop where
  rows : PairedExpansionsAtRate T.decayRate C
  one_le : 1 ≤ C
  side_large : 2 ^ 15 ≤ T.L
  Ct_ge_one : 1 ≤ T.Ct
  κ_le : 2 ^ 10 * T.κ ≤ T.chainParams.δ₂
  δ₂_pos : 0 < T.chainParams.δ₂
  σ_le : (T.Ct + 1) * T.σ ≤ 1
  n₀_pos : 1 ≤ T.n₀
  blockIndex_ge : 64 ≤ T.blockIndex
  coupling_nonneg : 0 ≤ T.coupling
  decay : ∀ q : ℕ, T.blockIndex ≤ q → max (64 * T.Ct) (2 * C * (T.L : ℝ) ^ 4) * Real.exp (-(T.κ * q)) ≤ 1
private theorem expansionBounds_eventually : EventuallyInParameters (fun T => ∃ C, SeriesExpansionBounds C T) := by
  intro a _; refine ⟨2 ^ 15, fun L _ hL c hc => ⟨1, fun Ct hCt => ?_⟩⟩
  have hδ : 0 < c.δ₂ := hc.classical.1.2.2.2.1
  refine ⟨c.δ₂ / 2 ^ 10, by positivity, fun κ hκ hκ₀ => ⟨1, one_pos, fun η₃ _ _ _ => ?_⟩⟩
  obtain ⟨C, hC, hR⟩ := pairedExpansionsComparison_holds
    TheStatementsProvedTogether.chart_second_deriv_bound (κ / 2 ^ 10) (by positivity)
  obtain ⟨N, hN⟩ := ExponentialPowerBounds.eventually_shifted_pow_mul_exp_neg_lt 0
    (max (64 * Ct) (2 * C * (L : ℝ) ^ 4)) 0 hκ one_pos
  have hCt1 : 0 < Ct + 1 := by linarith
  refine ⟨max 64 N, fun nb hnb => ⟨1 / (Ct + 1), by positivity, fun σ hσ hσ₀ p _ =>
    ⟨0, fun Cs _ E _ => ⟨1, fun n₀ hn₀ => ⟨0, fun CE _ => ⟨0, fun y hy => ?_⟩⟩⟩⟩⟩⟩
  refine ⟨C, hR, hC, hL, hCt, ?_, hδ, ?_, hn₀, (le_max_left _ _).trans hnb, hy, fun q hq => ?_⟩
  · exact (le_div_iff₀' (by positivity : (0 : ℝ) < 2 ^ 10)).mp hκ₀
  · exact (le_div_iff₀' hCt1).mp hσ₀
  · simpa only [pow_zero, mul_one] using (hN q ((le_max_right _ _).trans (hnb.trans hq))).le
private theorem target_estimate {E E₃ Ct κ q d g : ℝ} (hE : 0 ≤ E) (hE₃ : E ≤ E₃) (hCt : 1 ≤ Ct) (hκ : 0 < κ)
    (hq : 0 ≤ q) (hd : d ≤ 9 / 8 * q) (hg : 1 ≤ g) :
    E * Real.exp (-(7 * κ * q)) ≤ Ct * E₃ * Real.exp (-(4 * κ * q)) * g * Real.exp (-(2 * κ * d)) := by
  have h1 : Real.exp (-(7 * κ * q)) ≤ Real.exp (-(4 * κ * q)) * Real.exp (-(2 * κ * d)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hd hκ.le, mul_nonneg hκ.le hq])
  have h2 := hE₃.trans (le_mul_of_one_le_left (hE.trans hE₃) hCt)
  have h3 := h2.trans (le_mul_of_one_le_right (hE.trans h2) hg)
  exact (mul_le_mul h3 h1 (Real.exp_pos _).le (hE.trans h3)).trans_eq (by ring)
theorem interpolatedExpansionsCompare_holds : InterpolatedExpansionsCompare := by
  apply EventuallyInParameters.mono_ordered
    (EventuallyInParameters.and TheStatementsProvedTogether.interpolated_frames_controlled expansionBounds_eventually)
  rintro T hT ⟨hNT, C, hn⟩ t x s E h F F' V V' Y Y' q ι _ _ j j' o cs hE0 hfamily
  have hC : 0 < C := zero_lt_one.trans_le hn.one_le
  have hq64 : 64 ≤ q := hn.blockIndex_ge.trans cs.radius_le
  have hFL : F.blockSide = T.L := cs.top.1; have hFL' : F'.blockSide = T.L := cs.top'.1
  have hodd : Odd T.L := hT.odd_L; have hoddF : Odd F.blockSide := hFL ▸ hodd
  have hoddF' : Odd F'.blockSide := hFL' ▸ hodd
  have hσ : 0 < T.σ := hT.σ_pos; have hκ : 0 < T.κ := hT.κ_pos
  have hCt : 1 ≤ T.Ct := hn.Ct_ge_one
  have hLbig : (2 : ℝ) ^ 15 ≤ T.L := by exact_mod_cast hn.side_large
  have hδ₂ := hn.δ₂_pos; obtain ⟨hsF, hsF'⟩ := cs.extent_bounds hn.n₀_pos
  have hs2 : ∀ i, 2 ≤ F.extent i := F.extent_ge_of_lower hsF (by omega)
  have hs2' : ∀ i, 2 ≤ F'.extent i := F'.extent_ge_of_lower hsF' (by omega)
  obtain ⟨r₂, hr₂⟩ : ∃ r₂, r₂ = q / 2 + 2 * (q / 8) + 4 := ⟨_, rfl⟩; have hr₂q : r₂ + 1 ≤ q := by omega
  have hsr (i) : 2 * r₂ + 2 < F.extent i := by
    have := hsF i; omega
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  obtain ⟨A, hAdef⟩ : ∃ A, A = Real.exp (-(T.chainParams.δ₂ / 4 * ((q : ℝ) - r₂))) := ⟨_, rfl⟩
  have hApos : 0 < A := hAdef ▸ Real.exp_pos _
  obtain ⟨e8, he8⟩ : ∃ e8, e8 = Real.exp (-(8 * T.κ * q)) := ⟨_, rfl⟩
  -- The buffer has width at least q/8, so both errors decay at rate 8κ.
  have hAe : A ≤ e8 := by
    rw [hAdef, he8, Real.exp_le_exp, neg_le_neg_iff]
    have hgap : (q : ℝ) ≤ 8 * ((q : ℝ) - r₂) := by
      have : 8 * (r₂ : ℝ) ≤ 7 * q := by exact_mod_cast (by omega : 8 * r₂ ≤ 7 * q)
      linarith
    have hrate : 256 * T.κ ≤ T.chainParams.δ₂ := by linarith [hn.κ_le]
    linarith only [mul_le_mul_of_nonneg_left hgap hκ.le,
      mul_le_mul_of_nonneg_right hrate (show 0 ≤ (q : ℝ) - r₂ by linarith)]
  have habsorb := hn.decay q cs.radius_le; have hCσpos : 0 < T.Ct * T.σ := mul_pos (by linarith) hσ
  have hone : T.Ct * T.σ + 3 * (T.σ / 64) ≤ 1 := by linarith [hn.σ_le]
  have hρdef : T.ballRadius = T.σ / 64 := rfl
  have hρ := StepParameters.ballRadius_pos_of hσ
  have hθρ : T.Ct * T.σ * A ≤ T.ballRadius := by
    have h2 : 64 * T.Ct * A ≤ 1 :=
      (mul_le_mul (le_max_left _ _) (hAe.trans (by rw [he8, Real.exp_le_exp]; linarith [mul_nonneg hκ.le hq0]))
        hApos.le (by positivity)).trans habsorb
    rw [hρdef]
    calc T.Ct * T.σ * A = T.σ / 64 * (64 * T.Ct * A) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h2
  have hθ0 := mul_nonneg hCσpos.le hApos.le
  have hnear := cs.closeOnBall hoddF hsF (hNT t x cs.coupling_le) hCσpos.le hδ₂ hr₂q
    (θ := T.Ct * T.σ * A) (by rw [hAdef])
  obtain ⟨Δ, hΔ1, hΔ4⟩ := twoChartsGlue F F' Y Y' r₂ (T.Ct * T.σ * A) _ _ hoddF hsr hθ0 hnear
  have small := ((hNT t x cs.coupling_le).single F V s cs.top cs.small cs.interp_mem.1 cs.interp_mem.2).2
  have small' := ((hNT t x cs.coupling_le).single F' V' s cs.top' cs.small' cs.interp_mem.1 cs.interp_mem.2).2
  have hshift (ξ) (hξ : ξ ∈ openPolyball ι T.ballRadius) (v) (hv : v ∈ Set.Icc (0 : ℝ) 1) (b) :
      ‖(pushforwardField j ξ + v • Δ) b‖ ≤ 3 * (T.σ / 64) := by
    have e1 := LocalCalculus.norm_pushforwardField_apply_le j cs.injective ξ (R := T.ballRadius) (by positivity)
      (fun k => (hξ k).le) b
    have e2 : ‖(v • Δ) b‖ ≤ T.ballRadius := by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hv.1]
      calc v * ‖Δ b‖ ≤ 1 * (T.Ct * T.σ * A) := mul_le_mul hv.2 (hΔ1 b) (norm_nonneg _) zero_le_one
        _ ≤ T.ballRadius := by rw [one_mul]; exact hθρ
    have e3 := norm_add_le (pushforwardField j ξ b) ((v • Δ) b)
    rw [Pi.add_apply]; rw [hρdef] at e1 e2; linarith
  have hbox := cs.offsetWithinRadius_eighth
  have hlow := CentredExpansionNearUniformTopProof.isCubicTorusAbove_of_isCubicTopTorus hodd.pos cs.top
  have hlow' := CentredExpansionNearUniformTopProof.isCubicTorusAbove_of_isCubicTopTorus hodd.pos cs.top'
  have R := fun (u : Fin 4 → ℤ) (hu : u ∈ centredCube T.L) ξ (hξ : ξ ∈ openPolyball ι T.ballRadius) =>
    hn.rows T.L t T.n₀ T.σ E (E / T.η₃) h hodd hE0 F F' _ _ V V' Y Y' q r₂ (q / 8)
      (T.Ct * T.σ * A) Δ ι j j' o u hfamily hlow hlow' hθ0 (by omega) hsF hsF'
      cs.injective cs.injective' cs.short.short_offsets hΔ1
      (fun g o i hg ho => hΔ4 g o i hg (hFL ▸ ho)) ξ
      (fun v hv => shifted_small small hσ hone (pushforwardField j ξ + v • Δ) (hshift ξ hξ v hv))
      (shifted_small small' hσ hone (pushforwardField j' ξ) fun b => by
        refine (LocalCalculus.norm_pushforwardField_apply_le j' cs.injective' ξ (R := T.ballRadius)
          (by positivity) (fun k => (hξ k).le) b).trans ?_
        rw [hρdef]
        linarith) (cs.agree.mono (by omega))
      hbox (by omega) hu
  let term {G : BlockFrame} (y : G.Cell) (W : G.GaugeField G.top) (p : ι → FrameChordBond G)
    (u : Fin 4 → ℤ) (ζ : BondField ι) := subtractTrivial h G (fineBondAt y o u 0).1
    (chartedField (shiftCoordinates (interpCoords s T.a T.chainParams.ρA (frameRadius x) W) (pushforwardField p ζ)) W)
  obtain ⟨sm, hall⟩ := sum_diff_bounds (centredCube T.L) (term Y V j) (term Y' V' j') T.ballRadius _ _ R
  have hfun : (fun ζ => interpolatedBlockExpansion s T.a T.chainParams.ρA (frameRadius x) h
        (Y' + BlockAverages.siteOfCoords F'.top o) (pushforwardField j' ζ) V' -
      interpolatedBlockExpansion s T.a T.chainParams.ρA (frameRadius x) h
        (Y + BlockAverages.siteOfCoords F.top o) (pushforwardField j ζ) V) =
      fun ζ => ∑ u ∈ centredCube T.L, (term Y' V' j' u ζ - term Y V j u ζ) := funext fun ζ => by
    rw [interpolatedBlockExpansion_eq s _ _ _ h V hoddF hs2, interpolatedBlockExpansion_eq s _ _ _ h V' hoddF' hs2',
      hFL, hFL', ← Finset.sum_sub_distrib]
    rfl
  have hcard := GeneratorMeans.card_centredCube_real hodd
  have decay (r : ℝ) (hr : (q : ℝ) / 4 ≤ r) : Real.exp (-(T.decayRate * T.L * r)) ≤ e8 := by
    rw [he8, Real.exp_le_exp, StepParameters.decayRate]
    have hLX := mul_le_mul hLbig hr (by positivity) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hLX hκ.le]
  have hy : Real.exp (-(T.decayRate * ((T.L : ℝ) * ((r₂ : ℝ) - ((q / 8 : ℕ) : ℝ) - 2)))) ≤ e8 := by
    rw [← mul_assoc]
    have hgap : (q : ℝ) + 4 * ((q / 8 : ℕ) : ℝ) + 8 ≤ 4 * r₂ := by
      exact_mod_cast (by omega : q + 4 * (q / 8) + 8 ≤ 4 * r₂)
    exact decay _ (by linarith)
  have hfinal : (T.L : ℝ) ^ 4 * (C * E / torusDecayFactor T.L T.decayRate
    ((T.L : ℝ) * ((r₂ : ℝ) - ((q / 8 : ℕ) : ℝ) - 2)) + C * E * (T.Ct * T.σ * A)) ≤ E * Real.exp (-(7 * T.κ * q)) := by
    have hCE : 0 ≤ C * E := by positivity
    have hθe : T.Ct * T.σ * A ≤ e8 := (mul_le_of_le_one_left hApos.le (by linarith [hn.σ_le])).trans hAe
    have hlocal := (SeriesExpansionTerms.div_torusDecayFactor_le (L := T.L) hCE).trans
      (mul_le_mul_of_nonneg_left hy hCE)
    refine (mul_le_mul_of_nonneg_left (add_le_add hlocal (mul_le_mul_of_nonneg_left hθe hCE))
      (by positivity : 0 ≤ (T.L : ℝ) ^ 4)).trans ?_
    have hcost : 2 * C * (T.L : ℝ) ^ 4 * Real.exp (-(T.κ * q)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le).trans habsorb
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right (by positivity) hcost)
    rw [he8, show -(8 * T.κ * q) = -(7 * T.κ * q) + -(T.κ * q) by ring, Real.exp_add]; ring
  have hE₃ := le_div_self hE0 hT.η₃_pos hT.η₃_le_one
  have hx0 : 0 ≤ x := hn.coupling_nonneg.trans cs.coupling_le
  unfold PairedPartsCompareSmoothly PairedPartsCompare
  beta_reduce
  rw [hfun]; refine ⟨sm, fun ξ hξ => ⟨?_, fun k => ?_⟩⟩
  · have hg : 1 ≤ x * weightedSqNormNear T.κ (fun k => bondBlock F (j k)) (blockDist F)
        (Y + BlockAverages.siteOfCoords F.top o) ξ + 1 :=
      le_add_of_nonneg_left (mul_nonneg hx0 (Finset.sum_nonneg fun _ _ => by positivity))
    have tn := target_estimate (d := 0) hE0 hE₃ hCt hκ hq0 (by positivity) hg
    rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at tn
    have e := congrFun hfun ξ
    beta_reduce at e
    rw [e]
    have v := (hall ξ hξ).1; rw [hcard] at v; exact v.trans (hfinal.trans tn)
  · have v := (hall ξ hξ).2 k; rw [hcard] at v
    have hd := cs.bond_dist_le hoddF hsF k
    exact v.trans (hfinal.trans (target_estimate hE0 hE₃ hCt hκ hq0 hd (le_add_of_nonneg_left (by positivity))))
end YangMills.Construction.ColdStepAtMirrorFrames

open MeasureTheory
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages
variable {F : BlockFrame}
namespace StepMeasuresRegular
open Interpolation (leftTranslate_empty_bond_list)
def closedBallProduct (F : BlockFrame) (ρ : ℝ) : Set (StepVariable (finiteCells F)) := {η | ∀ b, ‖η b‖ ≤ ρ}
open scoped Classical
theorem openBallProduct_subset_closed (ρ : ℝ) : openBallProduct F ρ ⊆ closedBallProduct F ρ := fun _ h b => (h b).le
theorem continuousOn_of_contDiffAt_slice {ρ : ℝ} {V : F.GaugeField F.top}
    {G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ}
    (h : ∀ η ∈ closedBallProduct F ρ, ContDiffAt ℝ 3 (fun q : (Fin 0 → ℝ) × StepVariable (finiteCells F) =>
      G q.2 (leftTranslate (ColdStepAtMirrorFrames.bondSpread (Fin.elim0 : Fin 0 → F.Site F.top × Fin 4) Fin.elim0 q.1) V)) (0, η)) :
    ContinuousOn (fun η => G η V) (closedBallProduct F ρ) := fun η hη => by
  have h1 := (h η hη).continuousAt
  have h3 := ContinuousAt.comp (f := fun η' : StepVariable (finiteCells F) => ((0 : Fin 0 → ℝ), η')) h1 (by fun_prop)
  simp only [Function.comp_def, leftTranslate_empty_bond_list] at h3; exact h3.continuousWithinAt
theorem exists_joint_cell_bound {ρ : ℝ} (hs : ∀ i, 2 ≤ F.extent i)
    {u w : F.Cell → StepVariable (finiteCells F) → ℝ} (hu : ∀ Y, ContinuousOn (u Y) (closedBallProduct F ρ))
    (hw : ∀ Y, ContinuousOn (w Y) (closedBallProduct F ρ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Y η, η ∈ openBallProduct F ρ → |u Y η| ≤ M ∧ |w Y η| ≤ M := by
  choose B hB using fun Y => (isCompact_bondField_le (ι := FrameChordBond F) ρ).exists_bound_of_continuousOn
    ((hu Y).abs.sup (hw Y).abs)
  refine ⟨∑ Y ∈ finiteCells F, |B Y|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun Y η hη => ?_⟩
  have h := hB Y η (openBallProduct_subset_closed ρ hη); change |max (|u Y η|) (|w Y η|)| ≤ B Y at h
  rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))] at h
  have hM := (le_abs_self (B Y)).trans (Finset.single_le_sum
    (f := fun Z => |B Z|) (fun Z _ => abs_nonneg _) (CellShares.mem_finiteCells hs Y))
  simpa only [max_le_iff] using h.trans hM

private theorem isRegularStep_of_bounds {a ρA ρ lam x κ δ E E₃ C : ℝ} {L m : ℕ} {p : ℝ → ℝ}
    {f : LocalFamily} {V : F.GaugeField F.top} (hρ : 0 < ρ) (hs : ∀ i, 2 ≤ F.extent i)
    (hrim : IsRadialCutoff ρ fun u => cutoffFactor ρ p (max u 0)) (hE : CellExponentBounds false a ρA ρ x κ C m V)
    (hR : CentredExpansionBounds false a ρA ρ κ δ E E₃ C L m f V) : ∃ M, IsRegularStep a ρA ρ lam x M m p f V := by
  obtain ⟨-, hnonneg, hsupp, hi, hpos⟩ := Interpolation.RegularStepAtMinimizer.cutoffWeight_properties (F := F) hρ hrim
  have hcE (Y : F.Cell) : ContinuousOn (cellExponent false a ρA x m Y V) (closedBallProduct F ρ) :=
    continuousOn_of_contDiffAt_slice (G := fun η V' => cellExponent false a ρA x m Y V' η)
      fun η hη => hE.smooth Y η 0 Fin.elim0 Fin.elim0 hη
  have hcR (Y : F.Cell) :
      ContinuousOn (fun η => cellCentredExpansion false a ρA m f Y η V) (closedBallProduct F ρ) := by
    unfold cellCentredExpansion; apply continuousOn_finsetSum; intro y _
    exact continuousOn_of_contDiffAt_slice (G := fun η V' => centredExpansion false a ρA m f y η V')
      fun η hη => hR.smooth y η 0 Fin.elim0 Fin.elim0 hη
  obtain ⟨M, hM, hb⟩ := exists_joint_cell_bound hs hcE hcR
  refine ⟨M, ⟨hnonneg, hsupp, hi, hpos, hM, fun Y => (hcE Y).mono (openBallProduct_subset_closed ρ),
    fun Y => (hcR Y).mono (openBallProduct_subset_closed ρ), fun Y η hη => (hb Y η hη).1,
    fun Y η hη => (hb Y η hη).2, fun η hη => ?_⟩⟩
  simpa [stepExponent] using hE.sum_eq η hη
end StepMeasuresRegular
open StepMeasuresRegular in
open TheStatementsProvedTogether (mirror_frames_bound_by_minimizer cell_exponents_bounded centred_layer_bounds) in
theorem stepMeasuresRegular : stepMeasuresRegularStatement := by
  apply eventuallyInParameters_iff.mpr
  filter_upwards [stepParameters_eventually_ordered, eventuallyInParameters_iff.mp
    (eventually_frameSmallness mirror_frames_bound_by_minimizer), eventuallyInParameters_iff.mp cell_exponents_bounded,
    eventuallyInParameters_iff.mp centred_layer_bounds] with T hT hsmall hX hR
  intro t x hx f hf F hF V hV; have hσ := hT.σ_pos
  have hV' : IsSmallCurvature (5 / 4 * T.σ) V := fun q hq => lt_of_lt_of_le (hV q hq) (by linarith)
  have hρA1 : T.chainParams.ρA ≤ 1 := hT.chain_admissible.classical.1.2.1
  have hρ := StepParameters.ballRadius_pos_of hσ; refine ⟨fun b hb => ?_, ?_⟩
  · obtain ⟨_, hsm⟩ := hsmall.2 t x F V hx hF hV'
    exact ((hsm false).norm_add_le b hb).trans_lt (hρA1.trans_lt (by linarith only [Real.pi_gt_three]))
  · have hs : ∀ i, 2 ≤ F.extent i := IsCubicTopTorus.extent_ge hF (by omega)
    exact isRegularStep_of_bounds hρ hs (cutoffFactor_isRadialCutoff T.ballRadius T.p hρ hT.cutoff)
      (hX t x F V false hx hF hV').1 (hR t x f F V false hx hf hF hV')
end YangMills.Construction.ColdStepAtMirrorFrames
end
namespace YangMills.Construction.TheStatementsProvedTogether
theorem interpolated_slopes_compare : ColdStepAtMirrorFrames.interpolatedSlopesCompareStatement :=
  ColdStepAtMirrorFrames.interpolatedSlopesCompareStatement_holds interpolated_frames_controlled
    interpolated_slope_small_on_torus
    (ColdStepAtMirrorFrames.pairedEnergiesCompare_holds chart_energy_deriv_bounds chart_slope_bound_near_ball)
    chartedField_lipschitz
theorem gap_parts_compare : ColdStepAtMirrorFrames.GapPartsCompare :=
  ColdStepAtMirrorFrames.GapPartComparison.gapPartsCompare_proof interpolated_frames_controlled
    haar_gap_of_norm_near_one Assembled.charted_field_contour_bound
theorem haar_densities_comparable : ColdStepAtMirrorFrames.HaarDensitiesCompare :=
  ColdStepAtMirrorFrames.haarDensitiesCompare_holds interpolated_frames_controlled haar_logRatio_near_zero
alias interpolated_densities_compare := ColdStepAtMirrorFrames.interpolatedExpansionsCompare_holds
end YangMills.Construction.TheStatementsProvedTogether
