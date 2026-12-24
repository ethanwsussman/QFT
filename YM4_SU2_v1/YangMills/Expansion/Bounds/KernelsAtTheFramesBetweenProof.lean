import YangMills.Expansion.Observables.CalculusOfTwoMoves
namespace YangMills.Construction.Interpolation
open BlockAverages ColdStepAtMirrorFrames

noncomputable def displacedFrameThreshold (C : ℝ) (L : ℕ) (σA : ℝ) : ℝ :=
  min (1 / (64 * (L : ℝ) * (C + 1))) (σA / (16 * (C + 2)))

theorem displacedFrameThreshold_pos {C σA : ℝ} {L : ℕ} (hC : 0 < C) (hL : Odd L) (hA : 0 < σA) :
    0 < displacedFrameThreshold C L σA := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL.pos
  unfold displacedFrameThreshold; exact lt_min (by positivity) (by positivity)

theorem admissibleChartPoint_add_stepCoordinates (T : StepParameters) {F : BlockFrame}
    (V : F.GaugeField F.top) (w : F.Site F.depth × Fin 4 → imaginaryQuaternions)
    (η : StepVariable (finiteCells F)) {C : ℝ} (hC : 0 < C) (hL : Odd T.L)
    (hc : T.chainParams.Admissible T.a T.L) (hσ0 : 0 < T.σ) (hσ : T.σ ≤ displacedFrameThreshold C T.L T.chainParams.σA)
    (hcov : BlocksCoverLowerLevel) (hF : IsBlockTorus T.L F)
    (hV : IsSmallCurvature (5 / 4 * T.σ) V) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius)
    (hframe : ∀ d ∈ chordBonds (finiteCells F), ‖w d‖ ≤ C * T.σ) :
    IsAdmissibleChartPoint T.L T.chainParams.σA (fun z i => w (z, i) + stepCoordinates η z i) V := by
  have hLr : (0 : ℝ) < T.L := by exact_mod_cast (hL.pos : 0 < T.L)
  unfold displacedFrameThreshold at hσ; obtain ⟨hσ₁, hσ₂⟩ := le_min_iff.mp hσ
  have hρ : T.ballRadius ≤ T.σ := by simp only [StepParameters.ballRadius]; linarith
  have hcoord : ∀ x' i, ‖stepCoordinates η x' i‖ ≤ T.σ :=
    ChartShift.norm_stepCoordinates_le η (fun b' => (hη b').trans hρ) hσ0.le
  have he₁ : (C + 1) * T.σ ≤ 1 / (64 * (T.L : ℝ)) := by rw [le_div_iff₀ (by positivity)] at hσ₁ ⊢; nlinarith
  have hsize (d) (hd : d ∈ chordBonds (finiteCells F)) : ‖w d + stepCoordinates η d.1 d.2‖ ≤ (C + 1) * T.σ := by
    refine (norm_add_le _ _).trans ?_; linarith [hframe d hd, hcoord d.1 d.2]
  refine IsAdmissibleChartPoint.of_chord_bounds hcov hF hL (e := (C + 1) * T.σ) (by positivity) he₁
    (s₁ := 5 / 4 * T.σ) (by positivity) ?_ (fun z i => w (z, i) + stepCoordinates η z i) V hsize hV
  have hA := hc.positivity.2.2.2.1
  rw [le_div_iff₀ (by positivity)] at hσ₂; nlinarith
open scoped Quaternion Topology Nat
open BlockAverages ColdStepAtMirrorFrames Estimates Interpolation
namespace ContourKernels
private theorem eventually_smallness (Cz : ℝ → ℕ → ColdChainParameters → ℝ) :
    EventuallyInParameters fun T => Odd T.L ∧ 0 < T.chainParams.κ₂ ∧ 0 < T.κ ∧
      2 ^ 9 * T.κ ≤ T.chainParams.κ₂ ∧ 0 < T.σ ∧ 64 ≤ T.n₀ ∧ (Cz T.a T.L T.chainParams + 1) * T.σ * (10 * T.L) ≤ 1 := by
  apply eventuallyInParameters_iff.mpr
  filter_upwards [stepParameters_eventually_kernel_bounds (fun _ _ _ _ => 1),
    stepParameters_eventually_scaled_width (fun a L c _ => (Cz a L c + 1) * (10 * L)) one_pos] with T h hσ
  obtain ⟨ho, _, _, hn, _, _, hκ, _, _⟩ := h
  exact ⟨ho.odd_L, by linarith [ho.κ_pos], ho.κ_pos, by linarith [ho.κ_pos], ho.σ_pos, hn,
    by simpa only [mul_right_comm] using hσ⟩
private noncomputable def frameDerivBound (c : ColdChainParameters) (k : ℕ) : ℝ := 16 ^ k * |c.Kk k|
end ContourKernels
open ContourKernels in
open YangMills.Construction.ContourKernels (perturbationList partitionSum isUnit_perturbationList perturbationCells_perturbationList) in
open YangMills.Construction.ContourKernels.DerivativeBounds
    (jointDisplacement_eq log_avg_along_motion partitionSum_nonneg) in
theorem contourKernelDerivBound_of_estimates (hdec : SummableBounds.interpolatedFrameDecayStatement)
    (hmot : motionAboveFrameStatement) (hcon : ChartedFieldContourBound) (hcov : BlocksCoverLowerLevel)
    (hmov : ChartShiftLipschitz) : contourKernelDerivBound := by
  classical
  obtain ⟨Cz, hCz, hD⟩ := hdec
  choose Mof hMof using fun c n => hmot n (frameDerivBound c) (fun k => by unfold frameDerivBound; positivity)
  let D (T : StepParameters) (l j : ℕ) :=
    partitionSum T.L (Mof T.chainParams (l + j)) (Real.exp T.chainParams.κ₂) (l + j) + 1
  refine ⟨D, fun T l j => add_pos_of_nonneg_of_pos (partitionSum_nonneg T.L
    (hMof T.chainParams (l + j)).1 (Real.exp_pos T.chainParams.κ₂).le (l + j)) zero_lt_one, ?_⟩
  refine EventuallyInParameters.mono (EventuallyInParameters.and hD (eventually_smallness Cz)) ?_
  rintro T ⟨gD, hodd, hκ₂, hκ0, hκ, hσ, hn₀, hsmall⟩ x t F V s η hx hF hV hs hs' hη c₀ l j b u c X hlj hu hX
  have hFL := hF.1; have hoddF : Odd F.blockSide := hFL ▸ hodd
  have hL0 : 0 < F.blockSide := hoddF.pos; have hLR : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hL0
  have hpos := hF.extent_ge (m := 1) (by omega)
  have hs2 := hF.extent_ge (m := 2) (by omega)
  have hper (i) : F.period F.depth i ≠ 0 := (F.period_pos_of_pos hL0 (hpos i) F.depth).ne'
  have hbond (b : F.Site F.depth × Fin 4) : b ∈ fineBonds F :=
    Finset.mem_product.mpr ⟨hcov F hoddF hpos _, Finset.mem_univ _⟩
  have hchart (d) := (hcov.mem_chordBonds_iff hoddF hpos d).mpr
  have fr := gD x t F V s hx hF hV hs hs'
  set m := frameRadius x with hm; set ε : ℝ := (Cz T.a T.L T.chainParams + 1) * T.σ with hε
  have hCz0 := hCz T.a T.L T.chainParams; have hε0 : 0 ≤ ε := by positivity
  -- The unused part of the width budget keeps the entire displaced chart in the log domain.
  have hsize (W : F.GaugeField F.top) (hW : IsSmallCurvature (5 / 4 * T.σ) W)
      (ζ : StepVariable (finiteCells F)) (hζ : ∀ d, ‖ζ d‖ ≤ T.σ) (d) (hd : d ∈ chordBonds (finiteCells F)) :
      ‖interpolatedCoords s T.a T.chainParams.ρA m W ζ d.1 d.2‖ ≤ ε := by
    have h1 := (gD x t F W s hx hF hW hs hs' d hd).1
    have h2 := (hmov F W (fun _ _ => 0) ζ T.σ hoddF hζ hσ.le).1 d.1 d.2
    rw [hε, add_mul, one_mul]; exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hη' (d) : ‖η d‖ ≤ T.σ := (hη d).trans (show T.σ / 64 ≤ T.σ by linarith)
  have hLeq : (F.blockSide : ℝ) = T.L := by exact_mod_cast hFL
  have hε10 : ε * (10 * (F.blockSide : ℝ)) ≤ 1 := by rwa [hLeq]
  have hε1 : ε ≤ 1 := by nlinarith
  set p := l + j with hp; set w : Fin p → Perturbation F := perturbationList b u c X with hw
  have hunit (i) : (w i).IsUnit := isUnit_perturbationList (b := b) hu hX i
  have hdecay (d) (hd : d ∈ chordBonds (finiteCells F)) (k : ℕ) (c' : Fin k → F.Site F.top × Fin 4)
      (X' : Fin k → imaginaryQuaternions) (hk : 1 ≤ k) (hX' : AreUnitVectors X') :
      ‖bondDeriv (interpolatedFrame s T.a T.chainParams.ρA m d) V c' X'‖ ≤
        frameDerivBound T.chainParams k * Real.exp (-(T.chainParams.κ₂ * bondListDistance (enclosingCell d.1) c')) := by
    refine ((fr d hd).2.2 k c' X' hk hX').trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  obtain ⟨α, hα0, hαs, -, hαe, hαp, -⟩ := (hMof T.chainParams p).2 F s T.a T.chainParams.ρA T.chainParams.κ₂ m p
    V η w hper hκ₂.le hchart (fun y i h => (hsize V hV η hη' (y, i) (hchart _ h)).trans hε1) (fun d hd => (fr d hd).2.1) hdecay hunit
  set W₀ := interpolatedField s T.a T.chainParams.ρA m V η with hW₀
  have lower (W : F.GaugeField F.top) (hW : IsSmallCurvature (5 / 4 * T.σ) W)
      (ζ : StepVariable (finiteCells F)) (hζ : ∀ d, ‖ζ d‖ ≤ T.σ) :
      1 / 2 ≤ ‖contourAverage (interpolatedField s T.a T.chainParams.ρA m W ζ) c₀‖ :=
    _root_.YangMills.Construction.ContourKernels.UniformDerivativeBounds.half_le_norm_contourAverage
      hcon hoddF hs2 _ W hε0 (by nlinarith) (hsize W hW ζ hζ) c₀
  have hlow := lower V hV η hη'
  have hup : ‖contourAverage W₀ c₀‖ ≤ 1 := norm_contourAverage_le_one hoddF W₀ c₀
  obtain ⟨hsm, hbd⟩ := log_avg_along_motion hoddF hκ₂.le (hMof T.chainParams p).1 hlj c₀ w
    hper hbond hlow hup hα0 hαs hαp
  set G' : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ :=
    fun ζ V' => Real.log ‖contourAverage (interpolatedField s T.a T.chainParams.ρA m V' ζ) c₀‖ with hG'
  have hev : jointDisplacement G' η V b u c X =ᶠ[𝓝 0] fun τ =>
      Real.log ‖contourAverage (leftTranslate (α τ) W₀) c₀‖ := by
    rw [jointDisplacement_eq]; exact hαe.mono fun τ h => congrArg (fun W => Real.log ‖contourAverage W c₀‖) h
  refine ⟨?_, hsm.congr_of_eventuallyEq hev, ?_⟩
  · letI : Finite F.Cell := hF.finite_cells (by omega)
    have ht : Continuous fun τ : Fin (l + j) → ℝ => (fun i : Fin j => τ (Fin.natAdd l i)) :=
      continuous_pi fun _ => continuous_apply _
    have htV := (ht.tendsto' 0 0 rfl).eventually
      (ColdStepAtMirrorFrames.eventually_isSmallCurvature_of_bondSpread hV c X)
    let ζ := fun τ : Fin (l + j) → ℝ => displacedPoint η b u fun i => τ (Fin.castAdd j i)
    have hc : Continuous ζ := by
      unfold ζ displacedPoint; refine continuous_const.add (continuous_finsetSum _ fun i _ => ?_)
      exact continuous_const.update _ ((continuous_apply _).smul continuous_const)
    have hζ : ∀ᶠ τ in 𝓝 0, ∀ d, ‖ζ τ d‖ ≤ T.σ := Filter.eventually_all.2 fun d => by
      have h0 : ‖ζ 0 d‖ < T.σ := by
        simpa [ζ, displacedPoint] using (hη d).trans_lt (show T.σ / 64 < T.σ by linarith)
      exact ((((continuous_apply d).comp hc).norm.continuousAt).eventually_lt continuousAt_const h0).mono
        fun _ h => h.le
    filter_upwards [htV, hζ] with τ hW hτ using lower _ hW _ hτ
  show |iteratedFDeriv ℝ p (jointDisplacement G' η V b u c X) 0 (fun i => Pi.single i 1)| ≤ _
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev p).eq_of_nhds]
  rw [hFL] at hbd; refine hbd.trans ?_
  set Dm : ℕ := Finset.univ.sup fun l' => cellSupDist c₀.1 (w l').cell with hDm
  have hin (v) (hv : v ∈ ({c₀.1} ∪ chordBondCells b ∪ topBondCells c : Finset F.Cell)) : cellSupDist c₀.1 v ≤ Dm := by
    rw [Finset.union_assoc, ← perturbationCells_perturbationList b u c X] at hv
    rcases Finset.mem_union.1 hv with hv | hv
    · rw [Finset.mem_singleton.1 hv]; simp [cellSupDist]
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      exact Finset.le_sup (f := fun l' => cellSupDist c₀.1 (w l').cell) (Finset.mem_univ i)
  have hspan : cellSetDiameter ({c₀.1} ∪ chordBondCells b ∪ topBondCells c) ≤ 2 * Dm := by
    refine cellSetDiameter_le_of_pairwise fun v hv v' hv' => ?_; rw [two_mul]
    refine (PatchLocality.cellSupDist_triangle v c₀.1 v').trans (add_le_add ?_ (hin v' hv'))
    rw [BlockLines.cellSupDist_comm]; exact hin v hv
  have hspanR : (cellSetDiameter ({c₀.1} ∪ chordBondCells b ∪ topBondCells c) : ℝ) ≤ 2 * Dm := by
    exact_mod_cast hspan
  have hnum := partitionSum_nonneg T.L (hMof T.chainParams p).1 (Real.exp_pos T.chainParams.κ₂).le p
  refine mul_le_mul (le_add_of_nonneg_right zero_le_one) (Real.exp_le_exp.2 (neg_le_neg ?_))
    (Real.exp_pos _).le (add_nonneg hnum zero_le_one)
  exact (mul_le_mul_of_nonneg_left hspanR (by positivity : 0 ≤ 2 ^ 8 * T.κ)).trans
    (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg Dm)))
theorem interpolationKernelBoundsStatement_holds (hD : SummableBounds.interpolatedFrameDecayStatement)
    (hE : ResponseInTheExpansion.blockKernelBoundsStatement) (hC : contourKernelDerivBound)
    (hG : gapKernelBounds) : interpolationKernelBoundsStatement := by
  obtain ⟨Cz, -, hD⟩ := hD
  obtain ⟨⟨D₁, p₁, hE⟩, ⟨D₂, -, hC⟩, ⟨D₃, -, hG⟩⟩ := hE, hC, hG
  refine ⟨fun T k => 16 ^ k * |T.chainParams.Kk k| + 1,
    fun T l j => max (max (D₁ T l j) (D₂ T l j)) (D₃ T l j),
    fun T k => by positivity,
    fun T l j => (p₁ T l j).trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  refine EventuallyInParameters.mono (EventuallyInParameters.and hD (EventuallyInParameters.and hE
    (EventuallyInParameters.and hC hG))) ?_
  rintro T ⟨gD, gE, gC, gG⟩ x t F V s η hx hF hV hs hs' hη
  refine ⟨fun b hb => ((gD x t F V s hx hF hV hs hs' b hb).2.1), fun b hb k c X hk hX => ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans ((gD x t F V s hx hF hV hs hs' b hb).2.2 k c X hk hX) ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_left (le_abs_self (T.chainParams.Kk k)) (by positivity : 0 ≤ (16 : ℝ) ^ k)).trans
      (le_add_of_nonneg_right zero_le_one)
  · intro l j b u c X hl hu hX
    obtain ⟨g₁, g₂⟩ := (gE x t F V s η hx hF hV hs hs' hη l j b u c X (by omega) hu hX).1 hl
    refine ⟨g₁, ?_⟩; rw [Finset.empty_union]
    exact le_trans g₂ (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_pos _).le)
  · intro c₀ l j b u c X hl hu hX
    obtain ⟨-, g₁, g₂⟩ := gC x t F V s η hx hF hV hs hs' hη c₀ l j b u c X hl hu hX
    exact ⟨g₁, le_trans g₂ (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (Real.exp_pos _).le)⟩
  · intro c₀ l j b u c X hl hu hX
    obtain ⟨g₁, g₂⟩ := gG x t F V s η hx hF hV hs hs' hη c₀ l j b u c X hl hu hX
    exact ⟨g₁, le_trans g₂ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩
  · intro b₀ l j b u c X hl hu hX
    obtain ⟨g₁, g₂⟩ := (gE x t F V s η hx hF hV hs hs' hη l j b u c X hl hu hX).2.2 b₀
    exact ⟨g₁, le_trans g₂ (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_pos _).le)⟩
end YangMills.Construction.Interpolation
