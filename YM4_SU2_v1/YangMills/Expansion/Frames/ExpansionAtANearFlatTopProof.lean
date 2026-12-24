import YangMills.Expansion.Bounds.MeanAlongATiltProof
import YangMills.Response.Frames.TreeResponseOfTheLeastCoordinatesProof
namespace YangMills.Construction.ColdStepAtMirrorFrames.CentredExpansionNearUniformTopProof
open BlockAverages Interpolation Estimates BlockOffsets
open scoped Classical
variable {F : BlockFrame}
theorem gap_fieldAboveFrame_le {Ct σ : ℝ} {R : ℕ} (star : Bool) (a ρA : ℝ) (m : ℕ)
    (hσ : 0 < σ) (hCt : 0 ≤ Ct) (hodd : Odd F.blockSide) (hs : ∀ i, 2 * R + 2 < F.extent i)
    (V : F.GaugeField F.top) (Y : F.Cell) (η : StepVariable (finiteCells F))
    (hsize : ∀ b ∈ chordBonds (finiteCells F), ‖stepFrame star a ρA m b V‖ ≤ Ct * σ)
    (hη : ∀ b, ‖η b‖ ≤ σ / 64) (hn : IsNearUniformAbout (5 / 4 * σ) R V Y) (b : F.Site F.depth × Fin 4)
    (hb : cellSupDist (enclosingCell b.1) Y + 1 ≤ R) :
    _root_.YangMills.Construction.ColdStepAtMirrorFrames.BlockOffsets.distFromOne (fieldAboveFrame star a ρA m V η b.1 b.2) ≤
      (Ct + 5) * (1 + cellSupDist (enclosingCell b.1) Y) * σ := by
  have hpos : ∀ i, 0 < F.extent i := fun i => by have := hs i; omega
  have hq (b') (ht : ¬ IsAxialTreeBond b') : ‖coordsAboveFrame star a ρA m V η b'.1 b'.2‖ ≤ (Ct + 1) * σ := by
    have h1 := hsize b' ((blocksCoverLowerLevel.mem_chordBonds_iff hodd hpos b').mpr ht)
    have h2 := ChartShift.norm_stepCoordinates_le η hη (by positivity) b'.1 b'.2
    exact (norm_add_le (stepFrame star a ρA m b' V) (stepCoordinates η b'.1 b'.2)).trans
      ((add_le_add h1 h2).trans (by linarith))
  have h1 := ColdStepAtMirrorFrames.chartedField_near_one F (coordsAboveFrame star a ρA m V η) V Y ((Ct + 1) * σ) (5 / 4 * σ) R b hs (by positivity)
    (by positivity) hn hq (by rwa [BlockLines.cellSupDist_comm])
  rw [BlockLines.cellSupDist_comm] at h1
  have hd : (0 : ℝ) ≤ cellSupDist (enclosingCell b.1) Y := by positivity
  refine h1.trans ?_
  nlinarith [mul_nonneg hCt hd, mul_nonneg hCt hσ.le, mul_nonneg (mul_nonneg hCt hd) hσ.le, mul_nonneg hd hσ.le]
theorem fderiv_param_eq_bondDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ}
    (G : F.GaugeField F.top → E) (V : F.GaugeField F.top) (c : Fin p → F.Site F.top × Fin 4)
    (X : Fin p → imaginaryQuaternions) (l : Fin p) (h : DifferentiableAt ℝ
    (fun τ : Fin p → ℝ => G (leftTranslate (bondSpread c X τ) V)) 0) : fderiv ℝ (fun τ : Fin p →
    ℝ => G (leftTranslate (bondSpread c X τ) V)) 0 (Pi.single l 1) = bondDeriv G V ![c l] ![X l] := by
  simpa only [Matrix.cons_fin_one] using ColdStepAtMirrorFrames.Subfamily.fderiv_bondSpread_single G V c X l h
theorem expUnit_motion_eq {p : ℕ} (w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    (c : Fin p → F.Site F.top × Fin 4) (X : Fin p → imaginaryQuaternions) (τ : Fin p → ℝ) (α : F.Site F.depth →
    Fin 4 → imaginaryQuaternions) (x : F.Site F.depth) (i : Fin 4) (ht : ¬ IsAxialTreeBond (x, i))
    (h : chartedField w' (leftTranslate (bondSpread c X τ) V) = leftTranslate α (chartedField w V)) :
    expUnit (α x i) = expUnit (w' x i) * expUnit (crossingMove c X x i τ) * (expUnit (w x i))⁻¹ := by
  have h1 := congrFun (congrFun h x) i; simp only [leftTranslate, chartedField] at h1
  symm; rw [mul_inv_eq_iff_eq_mul]
  by_cases hc : IsCrossingBond (x, i)
  · simp only [if_pos hc] at h1
    simpa [crossingMove, hc, mul_assoc] using congrArg (fun g => g * (V (enclosingCell x) i)⁻¹) h1
  · simpa [crossingMove, hc, ht, TorusFields.expUnit_zero] using h1
theorem crossingMove_linear {p : ℕ} (c : Fin p → F.Site F.top × Fin 4) (X : Fin p → imaginaryQuaternions)
    (hX : AreUnitVectors X) (x : F.Site F.depth) (i : Fin 4) :
    ∃ Λ : (Fin p → ℝ) →L[ℝ] imaginaryQuaternions, (crossingMove c X x i = Λ) ∧ ∀ l, ‖Λ (Pi.single l 1)‖ ≤ 1 := by
  by_cases hc : IsCrossingBond (x, i)
  · refine ⟨FrameCurves.bondSpreadCLM c X (enclosingCell x) i, ?_, fun l => ?_⟩
    · funext τ; simp only [crossingMove, if_pos hc, FrameCurves.bondSpreadCLM_apply]
    · rw [FrameCurves.bondSpreadCLM_apply]
      refine (congrArg norm (AnalyticCellShares.bondSpread_single c X l (enclosingCell x, i))).trans_le ?_
      split <;> simp [hX l]
  · exact ⟨0, funext fun τ => by simp [crossingMove, hc], fun l => by simp⟩
theorem bondDeriv_add_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : F.GaugeField F.top → E)
    (a : E) (U : F.GaugeField F.top) (e : F.Site F.top × Fin 4) (X : imaginaryQuaternions) :
    bondDeriv (fun V => G V + a) U ![e] ![X] = bondDeriv G U ![e] ![X] := by
  simpa only [sub_neg_eq_add] using bondDeriv_sub_const_of_ne_zero (by decide) G (-a) U ![e] ![X]
theorem norm_coordsAboveFrame_le (star : Bool) (a ρ σ : ℝ) (m : ℕ) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hroom : ∀ b ∈ chordBonds (finiteCells F), ‖stepFrame star a ρ m b V‖ + σ / 64 ≤ ρ)
    (hη : ∀ b, ‖η b‖ ≤ σ / 64) (x : F.Site F.depth) (i : Fin 4) : ‖coordsAboveFrame star a ρ m V η x i‖ ≤ 1 := by
  show ‖stepFrame star a ρ m (x, i) V + stepCoordinates η x i‖ ≤ 1
  by_cases hb : (x, i) ∈ chordBonds (finiteCells F)
  · have h := ChartShift.norm_stepCoordinates_le η hη ((norm_nonneg _).trans (hη ⟨(x, i), hb⟩)) x i
    exact (norm_add_le _ _).trans ((add_le_add le_rfl h).trans ((hroom _ hb).trans hρ1))
  · simp only [stepCoordinates, dif_neg hb, add_zero]; refine le_trans ?_ hρ1
    unfold stepFrame; split_ifs
    · exact minimizingCoordinates_norm_le (a := a) hρ (finiteCells F) V (x, i)
    · exact bondFrameCoord_norm_le _ hρ _ _ _
theorem sum_fineBonds_le {κ Cg q : ℝ} {z : F.Cell} (hq : 0 ≤ q)
    (hCg : ∑ b ∈ fineBonds F, Real.exp (-(κ * cellSupDist (enclosingCell b.1) z)) ≤ Cg * (F.blockSide : ℝ) ^ 4)
    (g : F.Site F.depth × Fin 4 → ℝ) (hg : ∀ b, g b ≤ q * Real.exp (-(κ * cellSupDist (enclosingCell b.1) z))) :
    ∑ b ∈ fineBonds F, g b ≤ q * (Cg * (F.blockSide : ℝ) ^ 4) := by
  refine (Finset.sum_le_sum fun b _ => hg b).trans ?_
  simpa only [← Finset.mul_sum] using! mul_le_mul_of_nonneg_left hCg hq
/-- Ask for the near-field accuracy at the decay scale of the separating
radius. Half of the exponential then pays for a uniform summable bound. -/
theorem join_near_far_bounds {κ M q : ℝ} {d R : ℕ} (hκ : 0 < κ) (hM : 0 ≤ M)
    (hnear : d ≤ R → q ≤ Real.exp (-(κ * R))) (hfar : q ≤ 2 * M * Real.exp (-(κ * d))) :
    q ≤ (1 + 2 * M) * Real.exp (-(κ / 2 * R)) * Real.exp (-(κ / 2 * d)) := by
  rw [mul_assoc, ← Real.exp_add]; rcases le_total d R with h | h
  · refine (hnear h).trans ((Real.exp_le_exp.mpr ?_).trans (le_mul_of_one_le_left
      (Real.exp_pos _).le (le_add_of_nonneg_right (by positivity))))
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hκ.le]
  · refine hfar.trans (mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity))
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hκ.le]
theorem abs_sum_block_le (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i) (Y : F.Cell) (g : F.Site F.depth → ℝ)
    {q : ℝ} (hg : ∀ y, enclosingCell y = Y → |g y| ≤ q) :
    |∑ y ∈ (sitesOfCells (finiteCells F) F.depth).filter (fun y => enclosingCell y = Y), g y| ≤
      (F.blockSide : ℝ) ^ 4 * q := by
  rw [sum_block_eq hL hs Y]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ q (fun o ho => hg _ (enclosingCell_offset hL hs Y o ho))).trans ?_
  rw [nsmul_eq_mul, NearTopCoordinates.card_centredCube hL, Nat.cast_pow]
theorem final_constants_le {L4 Kc G₁ G₂ E ε₀ : ℝ} (hL : 0 < L4) (hK : 0 ≤ Kc) (hG1 : 0 < G₁) (hG : G₁ ≤ G₂)
    (hE : 0 ≤ E) (hε : ε₀ = 2⁻¹ ^ 10 / (L4 * (1 + Kc ^ 2 + 3 * Kc) * G₂)) : L4 * (ε₀ * E) ≤ 2⁻¹ ^ 8 * E / G₁ ∧ L4 *
    ((ε₀ * E) * Kc) ≤ 2⁻¹ ^ 10 * E / G₂ ∧ L4 * ((ε₀ * E) * (Kc ^ 2 + Kc) + 2 * E * Kc * ε₀) ≤ 2⁻¹ ^ 10 * E / G₂ := by
  have hG2 : 0 < G₂ := lt_of_lt_of_le hG1 hG
  -- One coefficient dominates all three orders, including both errors
  -- in the second variation.
  have hp : 0 < 1 + Kc ^ 2 + 3 * Kc := by positivity
  have h (u : ℝ) (hu : u ≤ 1 + Kc ^ 2 + 3 * Kc) : L4 * ((ε₀ * E) * u) ≤ 2⁻¹ ^ 10 * E / G₂ := by
    rw [hε]; refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) hL.le).trans_eq ?_
    field_simp
  refine ⟨?_, h Kc (by nlinarith), ?_⟩
  · have h0 := h 1 (by nlinarith); rw [mul_one] at h0
    exact h0.trans ((div_le_div_of_nonneg_left (by positivity) hG1 hG).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hE) hG1.le))
  · exact le_trans (le_of_eq (by ring)) (h (Kc ^ 2 + 3 * Kc) (by linarith))
theorem exists_mul_exp_neg_le {c q ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : ∃ n : ℕ, q * Real.exp (-(c * (n : ℝ))) ≤ ε := by
  obtain ⟨N, hN⟩ := ExponentialPowerBounds.eventually_shifted_pow_mul_exp_neg_lt 0 q 0 hc hε
  exact ⟨N, by simpa only [pow_zero, mul_one] using (hN N le_rfl).le⟩
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
theorem exists_torusDecayFactor_large {L : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hL : 1 ≤ L) :
    ∃ R₁ : ℕ, 4 ≤ R₁ ∧ 3 / torusDecayFactor L δ ((L * (R₁ - 1) : ℕ) : ℝ) ≤ ε := by
  obtain ⟨n, hn⟩ := exists_mul_exp_neg_le (q := 3) hδ hε
  have h : n ≤ L * (n + 4 - 1) := by
    have := Nat.le_mul_of_pos_left (n + 4 - 1) hL; omega
  refine ⟨n + 4, by omega, (SeriesExpansionTerms.div_torusDecayFactor_le (by norm_num)).trans ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hδ.le))) (by norm_num)) hn
theorem entry_constant_le {E η G Cc A L4 σ ε : ℝ} (hE : 0 ≤ E) (hη : 0 < η) (hG : 0 < G) (hCc : 0 ≤ Cc)
    (hA : 0 ≤ A) (hL : 0 ≤ L4) (hσ : 0 < σ) (hε : 0 < ε) (h1 : 3 / G ≤ ε / 2) (h2 : σ ≤ ε / 2 * η / (Cc * A * L4 + 1)) :
    3 * E / G + Cc * (E / η) * (A * L4 * σ) ≤ ε * E := by
  have hp : 0 < Cc * A * L4 + 1 := by positivity
  rw [le_div_iff₀ hp] at h2
  have h3 : Cc * A * L4 * σ ≤ ε / 2 * η := by nlinarith
  have e1 : 3 * E / G = 3 / G * E := by ring
  have e2 : Cc * (E / η) * (A * L4 * σ) = (Cc * A * L4 * σ / η) * E := by field_simp
  have h4 : Cc * A * L4 * σ / η ≤ ε / 2 := by rwa [div_le_iff₀ hη]
  rw [e1, e2]; nlinarith
end YangMills.Construction.ColdStepAtMirrorFrames.CentredExpansionNearUniformTopProof

namespace YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages YangMills.Construction.Estimates
namespace NearMotionComponents
theorem mixedPartial_pair_clm (Λ : (Fin 2 → ℝ) →L[ℝ] imaginaryQuaternions) : mixedPartial (⇑Λ) ![0, 1] = 0 := by
  rw [mixedPartial, iteratedFDeriv_two_apply]
  have e : fderiv ℝ (⇑Λ) = fun _ => Λ := funext fun z => Λ.fderiv; rw [e]; simp
theorem mixedPartial_single (p : (Fin 2 → ℝ) → imaginaryQuaternions) (l : Fin 2) :
    mixedPartial p ![l] = fderiv ℝ p 0 (Pi.single l 1) := by rw [mixedPartial, iteratedFDeriv_one_apply]; rfl
end NearMotionComponents
open NearMotionComponents CentredExpansionNearUniformTopProof in
theorem nearMotionComponentsOfTwoTops_proof : NearMotionComponentsOfTwoTops := fun K hK => by
  obtain ⟨C, hC, hall⟩ := conjugatedCurveDerivStability K (by linarith); refine ⟨C, hC, ?_⟩
  intro F F' w w' V V' c c' X α α' x x' i ε hε hX ht ht' h0 h0' hCa hCa' hw hw' hu hu' hid hid' hv hK1 hK1' hd0 hd1
  have hsp0 {G : BlockFrame} (c : Fin 2 → G.Site G.top × Fin 4) (U : G.GaugeField G.top) :
      leftTranslate (bondSpread c X 0) U = U := by
    funext y j; simp [leftTranslate, bondSpread, TorusFields.expUnit_zero]
  obtain ⟨Λ, hΛ, hΛ1⟩ := crossingMove_linear c X hX x i
  set u : (Fin 2 → ℝ) → imaginaryQuaternions := fun τ => w (leftTranslate (bondSpread c X τ) V) x i with hudef
  set u' : (Fin 2 → ℝ) → imaginaryQuaternions := fun τ => w' (leftTranslate (bondSpread c' X τ) V') x' i with hudef'
  have hu0 : u 0 = w V x i := by simp only [hudef, hsp0]
  have hu0' : u' 0 = w' V' x' i := by simp only [hudef', hsp0]
  have hp (l) : mixedPartial u ![l] = bondDeriv (fun U => w U x i) V ![c l] ![X l] := by
    rw [mixedPartial_single]
    exact fderiv_param_eq_bondDeriv (fun U => w U x i) V c X l (hw.differentiableAt (by norm_num))
  have hp' (l) : mixedPartial u' ![l] = bondDeriv (fun U => w' U x' i) V' ![c' l] ![X l] := by
    rw [mixedPartial_single]
    exact fderiv_param_eq_bondDeriv (F := F') (fun U => w' U x' i) V' c' X l (hw'.differentiableAt (by norm_num))
  have hq (p : (Fin 2 → ℝ) → imaginaryQuaternions) :
      mixedPartial p ![0, 1] = iteratedFDeriv ℝ 2 p 0 (fun m => Pi.single m 1) := by
    unfold mixedPartial; congr 1; funext m
    fin_cases m <;> rfl
  have hCv : ContDiffAt ℝ 3 (⇑Λ) 0 := Λ.contDiff.contDiffAt
  have bound := hall (fun τ => α τ x i) (fun τ => α' τ x' i) u u' (⇑Λ) ε hε
    (h0 x i) (h0' x' i) (map_zero Λ) hCa hCa' hw hw' hCv
    (hid.mono fun τ h => by
      have := expUnit_motion_eq (w V) (w (leftTranslate (bondSpread c X τ) V)) V c X τ (α τ) x i ht h
      rw [hu0, ← hΛ]
      exact this)
    (hid'.mono fun τ h => by
      have := expUnit_motion_eq (w' V') (w' (leftTranslate (bondSpread c' X τ) V')) V' c' X τ (α' τ) x' i ht' h
      rw [hu0', ← hΛ, hv]
      exact this)
    (by simpa only [hu0] using hu)
    (by simpa only [hu0'] using hu')
    (fun l => by simpa only [hp] using hK1 l)
    (fun l => by simpa only [hp'] using hK1' l)
    (fun l => by simpa only [mixedPartial_single, Λ.fderiv] using! (hΛ1 l).trans hK)
    (by simpa only [hu0, hu0'] using hd0)
    (fun l => by simpa only [hp, hp'] using hd1 l)
  refine ⟨bound.1, fun hK2 hK2' hd2 => bound.2 ?_ ?_ ?_ ?_⟩
  · simpa only [hq] using! hK2
  · simpa only [hq] using! hK2'
  · simpa only [mixedPartial_pair_clm, norm_zero] using zero_le_one.trans hK
  · simpa only [hq] using! hd2
end YangMills.Construction.ColdStepAtMirrorFrames
