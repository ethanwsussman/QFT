import YangMills.Response.Frames.ExpansionTermsOfTheExponentProof
import YangMills.Response.Bounds.SlopeMovesByItsKernelsProof
import YangMills.Response.Frames.MeasuresOfTheStepAreConvexProof
import YangMills.Response.Bounds.MoveOfTheTopAlongItsFieldProof
section
namespace YangMills.Construction.WeightedResponses.SlopeExpansion
open BlockAverages ColdStepAtMirrorFrames
/-- Taylor's formula with the Hessian sampled anywhere on the segment.
The origin is used to compare the force with its linearization, the other
endpoint to bound the derivative of the quadratic Euler defect. -/
theorem abs_force_error {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : BondField ι → ℝ} {x : BondField ι} (u : BondField ι) (K : ℝ) (a : ι → ℝ)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 3 E (t • x))
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
      |fderiv ℝ (fderiv ℝ (fderiv ℝ E)) (t • x) (bondVariation i (x i)) (bondVariation j (x j)) u| ≤ K * a i * a j) :
    |fderiv ℝ E x u - fderiv ℝ E 0 u - fderiv ℝ (fderiv ℝ E) (r • x) x u| ≤ K * (∑ i, a i) ^ 2 := by
  set D₁ := fderiv ℝ E with hD₁; set D₂ := fderiv ℝ D₁ with hD₂
  set D₃ := fderiv ℝ D₂ with hD₃
  have hl (t : ℝ) : HasDerivAt (fun s : ℝ => s • x) x t := by simpa using (hasDerivAt_id t).smul_const x
  have d₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ D₁ (t • x) := fun t ht =>
    ((hC t ht).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have d₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ D₂ (t • x) := fun t ht =>
    (((hC t ht).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let φ (s : ℝ) := D₁ (s • x) u
  let d (s : ℝ) := D₂ (s • x) x u
  have hφ (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt φ (d t) t :=
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt t ((d₁ t ht).hasFDerivAt.comp_hasDerivAt t (hl t))
  have hd (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt d (D₃ (t • x) x x u) t := by
    have hs := ((d₂ t ht).hasFDerivAt.clm_apply (hasFDerivAt_const x (t • x))).clm_apply
      (hasFDerivAt_const u (t • x))
    have h : HasDerivAt d _ t := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s • x) t hs (hl t)
    exact h.congr_deriv (show _ = D₃ (t • x) x x u by simp [hD₃])
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope φ d zero_lt_one
    (fun t ht => (hφ t ht).continuousAt.continuousWithinAt) (fun t ht => hφ t (Set.Ioo_subset_Icc_self ht))
  have hd' (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖D₃ (t • x) x x u‖ ≤ K * (∑ i, a i) ^ 2 := by
    have hx : ∑ i, bondVariation i (x i) = x := Finset.univ_sum_single x
    have ht' : D₃ (t • x) x x u = ∑ i, ∑ j, D₃ (t • x) (bondVariation i (x i)) (bondVariation j (x j)) u := by
      have h (T : BondField ι →L[ℝ] BondField ι →L[ℝ] BondField ι →L[ℝ] ℝ) (v : ι → BondField ι) :
          T (∑ i, v i) (∑ j, v j) u = ∑ i, ∑ j, T (v i) (v j) u := by
        simp only [map_sum, _root_.sum_apply]; exact Finset.sum_comm
      simpa only [hx] using h (D₃ (t • x)) (fun i => bondVariation i (x i))
    rw [ht', sq, Finset.sum_mul_sum]; simp only [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_
    rw [Real.norm_eq_abs, ← mul_assoc]; exact hb t ht i j
  have hdist : ‖s - r‖ ≤ 1 := by
    rw [← dist_eq_norm]; exact Real.dist_le_of_mem_Icc_01 (Set.Ioo_subset_Icc_self hs) hr
  rw [show D₁ x u - D₁ 0 u = d s by simpa [φ] using he.symm, ← Real.norm_eq_abs]
  exact (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) hd' (convex_Icc _ _) hr (Set.Ioo_subset_Icc_self hs)).trans
      (mul_le_of_le_one_right ((norm_nonneg _).trans (hd' r hr)) hdist)
theorem chartEnergySecondOrder_of_kernel (hK : ChartEnergyKernelBound) :
  ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a → Odd L → 2 ^ 40 ≤ L → c.Admissible a L → ∃ C : ℝ, 0 < C ∧
    ∀ (F : BlockFrame) (V : F.GaugeField F.top) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions), IsBlockTorus L F →
      (∀ ζ : StepVariable (finiteCells F), IsAdmissibleChartPoint L c.σA (shiftCoordinates w ζ) V →
        ContDiffAt ℝ 3 (chartedEnergyAt a w V) ζ) ∧
      ∀ η : StepVariable (finiteCells F),
        (∀ s : ℝ, 0 ≤ s → s ≤ 1 → IsAdmissibleChartPoint L c.σA (shiftCoordinates w (s • η)) V) →
        ∀ (b : FrameChordBond F) (e : BondVector), ‖e‖ = 1 →
          |fderiv ℝ (chartedEnergyAt a w V) η (bondVariation b e) - fderiv ℝ (chartedEnergyAt a w V) 0 (bondVariation b e) -
              secondDerivAlong (chartedEnergyAt a w V) 0 (bondVariation b e) η| ≤
            C * (∑ b', Real.exp (-(c.δ₁ / 2 * chordBondDist F b b')) * ‖η b'‖) ^ 2 := by
  intro a L c ha hL hL0 hc
  obtain ⟨Ck, hCk, hker⟩ := hK a L c ha hL hL0 hc; refine ⟨Ck 3, hCk 3, fun F V w hCT => ?_⟩
  set E : StepVariable (finiteCells F) → ℝ := chartedEnergyAt a w V with hE
  have hshift (ζ : StepVariable (finiteCells F)) : (fun ξ => E (ζ + ξ)) = chartedEnergyAt a (shiftCoordinates w ζ) V :=
    funext fun ξ => HessianConvexity.chartedEnergyAt_add a w V ζ ξ
  have hsm0 : ∀ ζ : StepVariable (finiteCells F), IsAdmissibleChartPoint L c.σA (shiftCoordinates w ζ) V →
      ContDiffAt ℝ 3 (chartedEnergyAt a (shiftCoordinates w ζ) V) 0 := fun ζ hz =>
    ChartEnergyRows.contDiffAt_chartedEnergyAt fun k q => (hker F (shiftCoordinates w ζ) V hCT hz k q).1
  have hsm (ζ : StepVariable (finiteCells F)) (hz : IsAdmissibleChartPoint L c.σA (shiftCoordinates w ζ) V) :
      ContDiffAt ℝ 3 E ζ := by
    apply _root_.YangMills.Construction.Calculus.contDiffAt_of_comp_add_left
    rw [hshift]; exact hsm0 ζ hz
  refine ⟨hsm, fun η hpts b e he => ?_⟩
  set kk : FrameChordBond F → ℝ := fun b' => Real.exp (-(c.δ₁ / 2 * chordBondDist F b b')) with hkk
  have hδ₁ : 0 < c.δ₁ := hc.positivity.1; have hC3 : 0 < Ck 3 := hCk 3
  have hk2 (ζ : StepVariable (finiteCells F)) (hz : IsAdmissibleChartPoint L c.σA (shiftCoordinates w ζ) V)
      (b₁ b₂ : FrameChordBond F) (e₁ e₂ : BondVector) :
      |fderiv ℝ (fderiv ℝ (fderiv ℝ E)) ζ (bondVariation b₁ e₁) (bondVariation b₂ e₂) (bondVariation b e)| ≤
        Ck 3 * (kk b₁ * ‖e₁‖) * (kk b₂ * ‖e₂‖) := by
    have hb := ChartedEnergyLocal.chartDerivative_le (k := 3) (K := Ck 3) (δ := c.δ₁) (hsm0 ζ hz)
        (fun q => (hker F (shiftCoordinates w ζ) V hCT hz 3 q).2 (by decide))
        ![b₁, b₂, b] ![e₁, e₂, e] (C := Ck 3 * (kk b₁ * kk b₂)) (by
      intro d hd
      have h₁ : chordBondDist F b b₁ ≤ d := hd 2 0; have h₂ : chordBondDist F b b₂ ≤ d := hd 2 1
      refine mul_le_mul_of_nonneg_left ?_ hC3.le; rw [hkk, ← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left h₁ hδ₁.le, mul_le_mul_of_nonneg_left h₂ hδ₁.le])
    rw [← hshift, iteratedFDeriv_comp_add_left, add_zero, iteratedFDeriv_succ_apply_right,
      iteratedFDeriv_two_apply] at hb
    change |fderiv ℝ (fderiv ℝ (fderiv ℝ E)) ζ (bondVariation b₁ e₁) (bondVariation b₂ e₂)
      (bondVariation b e)| ≤ (∏ i : Fin 3, ‖(![e₁, e₂, e] : Fin 3 → BondVector) i‖) * (Ck 3 * (kk b₁ * kk b₂)) at hb
    simpa [Fin.prod_univ_succ, he, mul_assoc, mul_comm, mul_left_comm] using hb
  have hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 3 E (t • η) := fun t ht => hsm _ (hpts t ht.1 ht.2)
  have hd := hsm _ (hpts 0 le_rfl zero_le_one); rw [zero_smul] at hd
  rw [secondDerivAlong, LineCalculus.second_fderiv_apply_const (hd.of_le (by norm_num))]
  simpa only [zero_smul] using abs_force_error (bondVariation b e) (Ck 3) (fun i => kk i * ‖η i‖)
    (Set.left_mem_Icc.mpr zero_le_one) hC (fun t ht i j => hk2 _ (hpts t ht.1 ht.2) i j (η i) (η j))
end YangMills.Construction.WeightedResponses.SlopeExpansion
end
namespace YangMills.Construction.LinearResponse
open ColdStepAtMirrorFrames
noncomputable section
variable {ι : Type} [DecidableEq ι]
def bondCoordinateVector (p : ι × Fin 3) : BondField ι := bondVariation p.1 (EuclideanSpace.single p.2 1)
variable [Fintype ι]
def bondCoordinateHessian (A : BondField ι → ℝ) : Matrix (ι × Fin 3) (ι × Fin 3) ℝ :=
  fun p q => secondDerivAlong A 0 (bondCoordinateVector p) (bondCoordinateVector q)
end

structure IsNearHessian {ι : Type} [Fintype ι] [DecidableEq ι] (ρ lam x κ Dc W K₀ : ℝ)
    (d kk : ι → ι → ℝ) (P : BondField ι → ℝ) (H : Matrix (ι × Fin 3) (ι × Fin 3) ℝ) : Prop where
  isPseudoMetric : IsPseudoMetricOnBonds d
  convexMember : IsConvexClassMember ρ (x * lam / 4) κ d P
  weight_sum : ∀ b₀, ∑ b, Real.exp (-(2 * κ * d b b₀)) ≤ W
  deriv_bound : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ∀ (b : ι) (e : BondVector),
    |bondPartialDeriv P b η e| ≤ Dc * x * ‖e‖
  deriv_near_linear : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ∀ r : ι × Fin 3,
    |fderiv ℝ P η (bondCoordinateVector r) - x * H.mulVec (fun c => η c.1 c.2) r| ≤
      K₀ * (1 + x * (∑ b', kk r.1 b' * ‖η b'‖) ^ 2)
end YangMills.Construction.LinearResponse

namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages ColdStepAtMirrorFrames
def StepNearHessianAt (T : StepParameters) : Prop := ∃ Dc W K₀ : ℝ, 0 ≤ Dc ∧ 0 ≤ W ∧ 0 ≤ K₀ ∧
    ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top), T.coupling ≤ x →
      IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f → IsCubicTopTorus T.L t T.n₀ F →
      IsSmallCurvature (9 / 8 * T.σ) V → 1 ≤ x ∧
      LinearResponse.IsNearHessian T.ballRadius T.chainParams.lam x T.κ Dc W K₀ (chordBondDist F)
        (fun b b' => Real.exp (-(T.chainParams.δ₁ / 2 * chordBondDist F b b')))
        (stepExponent false T.a T.chainParams.ρA x (frameRadius x) f 1 V)
        (LinearResponse.bondCoordinateHessian
          (chartedEnergyAt T.a (frameCoordField false T.a T.chainParams.ρA (frameRadius x) V) V))
def StepNearHessian : Prop := EventuallyInParameters StepNearHessianAt
end YangMills.Construction.ResponseInTheExpansion
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.LinearResponse YangMills.Construction.WeightedResponses
namespace YangMills.Construction.ResponseInTheExpansion.StepNearHessianProof
section Abstract
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem secondDerivAlong_eq_mulVec (E : BondField ι → ℝ) (η : BondField ι) (r : ι × Fin 3) :
    secondDerivAlong E 0 (bondCoordinateVector r) η = (bondCoordinateHessian E).mulVec (fun c => η c.1 c.2) r := by
  unfold secondDerivAlong
  conv_lhs => rw [eq_sum_bondBasisVector η]
  rw [map_sum]; simp only [Matrix.mulVec, dotProduct, bondCoordinateHessian, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
omit [DecidableEq ι] in
theorem abs_fderiv_sub_hessian_le {E O : BondField ι → ℝ} {η u : BondField ι} {x C2 Mo Tn : ℝ}
    (hx0 : 0 < x) (hC2 : 0 ≤ C2) (hMo : 0 ≤ Mo) (hdE : DifferentiableAt ℝ E η) (hdO : DifferentiableAt ℝ O η)
    (hrem : |fderiv ℝ E η u - fderiv ℝ E 0 u - secondDerivAlong E 0 u η| ≤ C2 * Tn ^ 2)
    (hsl0 : x * |fderiv ℝ E 0 u| ≤ 1) (hOr : |fderiv ℝ O η u| ≤ Mo) :
    |fderiv ℝ (fun ζ => x * E ζ + O ζ) η u - x * secondDerivAlong E 0 u η| ≤ (1 + Mo + C2) * (1 + x * Tn ^ 2) := by
  have h1 : HasFDerivAt (fun ζ => x * E ζ + O ζ) (x • fderiv ℝ E η + fderiv ℝ O η) η :=
    (hdE.hasFDerivAt.const_mul x).add hdO.hasFDerivAt
  have hfd : fderiv ℝ (fun ζ => x * E ζ + O ζ) η u = x * fderiv ℝ E η u + fderiv ℝ O η u := by rw [h1.fderiv]; simp
  rw [hfd]
  generalize fderiv ℝ E η u = A at *
  generalize fderiv ℝ E 0 u = B at *
  generalize secondDerivAlong E 0 u η = D at *
  generalize fderiv ℝ O η u = G at *
  rw [show x * A + G - x * D = x * (A - B - D) + x * B + G by ring]
  have b1 : |x * (A - B - D)| ≤ x * (C2 * Tn ^ 2) := by
    rw [abs_mul, abs_of_pos hx0]; exact mul_le_mul_of_nonneg_left hrem hx0.le
  have b2 : |x * B| ≤ 1 := by rwa [abs_mul, abs_of_pos hx0]
  have hq : 0 ≤ x * Tn ^ 2 := by positivity
  calc |x * (A - B - D) + x * B + G| ≤ |x * (A - B - D)| + |x * B| + |G| := abs_add_three _ _ _
    _ ≤ x * (C2 * Tn ^ 2) + 1 + Mo := by linarith
    _ ≤ (1 + Mo + C2) * (1 + x * Tn ^ 2) := by nlinarith [mul_nonneg hMo hq]
end Abstract
theorem stepNearHessian_holds (hFr : FrameBoundsEventually) (hCv : ConvexAboveChartPoint) (hM : ChartShiftLipschitz)
    (hK : ChartEnergyKernelBound) (hOt : UniformRemainderExponentBounds) : StepNearHessian := by
  classical
  refine EventuallyInParameters.mono_ordered (EventuallyInParameters.and hFr (EventuallyInParameters.and hCv hOt)) ?_
  rintro T hT ⟨⟨Cf, C, hCf0, hC1, hCfT, _, hL40, hn64, hκ1, hσ1, hroomL, hcontL, hσA, hy1, hay, hfrAll⟩, hcv, ⟨Mo, _, hMo0, _, hot⟩⟩
  obtain ⟨C2, hC20, hs2⟩ := SlopeExpansion.chartEnergySecondOrder_of_kernel hK T.a T.L
    T.chainParams hT.one_le_a hT.odd_L hL40 hT.chain_admissible
  have hκ0 : 0 < T.κ := hT.κ_pos; have hσ0 : 0 < T.σ := hT.σ_pos
  have hlam : 0 < T.chainParams.lam := hT.chain_admissible.positivity.2.2.1
  have hρ0 : 0 < T.ballRadius := div_pos hσ0 (by norm_num)
  obtain ⟨W, hW0, hW⟩ := CellCounting.expWeightSumsBounded T.L (2 * T.κ) hT.odd_L (by positivity)
  have hCt0 : 0 < T.Ct := by linarith
  refine ⟨T.Ct * T.ballRadius + T.chainParams.lam + 1, W, 1 + Mo + C2, by positivity, hW0, by positivity, ?_⟩
  intro t x f F V hx hrow hF hV
  have hx1 : 1 ≤ x := hy1.trans hx; have hx0 : 0 < x := by linarith
  refine ⟨hx1, ?_⟩
  have hV5 : IsSmallCurvature (5 / 4 * T.σ) V := fun p hp' => (hV p hp').trans_le (by linarith)
  obtain ⟨_, hsmF, hstF, _⟩ := hfrAll t x F V hx hF hV5
  set m := frameRadius x with hm
  set w : F.Site F.depth → Fin 4 → imaginaryQuaternions := frameCoordField false T.a T.chainParams.ρA m V with hw
  obtain ⟨hFL, hFt, n, hside, hn⟩ := id hF
  obtain ⟨hfp, hs1⟩ := ExponentConvexity.frameCoordField_chart_bounds (T := T) hσ0.le hFL hroomL hcontL
    (hsmF false) hx1 hstF
  obtain ⟨hsmooth, hforce⟩ := hs2 F V w ⟨hFL, n, hn64.trans hn, hside⟩
  have hpts (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) :
      IsAdmissibleChartPoint T.L T.chainParams.σA (shiftCoordinates w η) V := by
    have h := HessianConvexity.shiftedCoords_bounds hT hM (hFL ▸ hT.odd_L) hfp η hη
    exact ⟨fun b hb => (h.1 b.1 b.2).trans (hfp.small b hb), fun p hp => (h.2 p hp).trans_le (by linarith)⟩
  set E : StepVariable (finiteCells F) → ℝ := chartedEnergyAt T.a w V with hE
  obtain ⟨hmem, hslp⟩ := hcv t x f F V w 1 hx ⟨hrow.smooth, hrow.decay⟩ hF hV5 hfp hs1 zero_le_one le_rfl
  have hP : stepExponent false T.a T.chainParams.ρA x m f 1 V = exponentInChart T.a x w f 1 V := rfl; rw [hP]
  have hweights (b₀ : FrameChordBond F) : ∑ b, Real.exp (-(2 * T.κ * chordBondDist F b b₀)) ≤ W :=
    (hW F hFL (enclosingCell b₀.1.1)).1
  refine ⟨frameChord_pseudoMetric, hmem, hweights, hslp, ?_⟩
  · intro η hη r; have hη' (b) : ‖η b‖ ≤ T.ballRadius := (hη b).le
    have hdE : DifferentiableAt ℝ E η := (hsmooth η (hpts η hη')).differentiableAt (by norm_num)
    obtain ⟨_, _, _, hregO, _, _, hOb⟩ := hot t x f F V w 1 hx ⟨hrow.smooth, hrow.decay⟩ hF hfp zero_le_one le_rfl
    have hdO := (hregO η hη').differentiableAt (by norm_num)
    have he1 : ‖(EuclideanSpace.single r.2 (1 : ℝ) : BondVector)‖ = 1 := by simp
    have hsplit : exponentInChart T.a x w f 1 V =
        fun ζ => x * E ζ + exponentMinusEnergy T.a x w f 1 V ζ := funext fun ζ => by
      simp only [exponentMinusEnergy, hE]; ring
    have hseg (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
        IsAdmissibleChartPoint T.L T.chainParams.σA (shiftCoordinates w (s • η)) V := by
      exact hpts (s • η) fun b =>
        (IteratedDerivative.RayGradient.norm_smul_le_of_mem_unitInterval ⟨h0, h1⟩ (η b)).trans (hη' b)
    have hrem := hforce η hseg r.1 (EuclideanSpace.single r.2 1) he1
    have hOr := (hOb η hη' r.1 (EuclideanSpace.single r.2 1)).trans
      (mul_le_mul_of_nonneg_right (min_le_left Mo _) (norm_nonneg _))
    rw [he1, mul_one] at hOr; rw [hsplit, ← secondDerivAlong_eq_mulVec]
    exact abs_fderiv_sub_hessian_le hx0 hC20.le hMo0 hdE hdO hrem (hs1 r.1 _ he1) hOr
end YangMills.Construction.ResponseInTheExpansion.StepNearHessianProof
