import YangMills.Polymers.Frames.LevelOfTheCurvedChainOnATorusProof
import YangMills.Expansion.Coupling.LeastActionIsWellAtTheTopProof
import YangMills.Response.Frames.TreeResponseOfTheLeastCoordinatesProof
namespace YangMills.Construction.ColdStepAtMirrorFrames
open scoped Classical
open BlockAverages
open TorusFields in
theorem expansionAtMinimizingChainField_holds (hminAction : ConstantCurvatureMinimalAction)
    (habel : ConstantCurvatureChainAbelian) : ExpansionAtMinimizingChainField := by
  intro a L c σ δ E E₃ t n₀ m f ha hodd hc hσ hrow
  obtain ⟨γ₀, hγ₀, hleast⟩ := hminAction a L c ha hodd hc
  have hσA : 0 < c.σA := hc.positivity.2.2.2.1
  set s : ℝ := min c.σA σ with hs; have hspos : 0 < s := lt_min hσA hσ
  refine ⟨min γ₀ (min (s / 2) 1), lt_min hγ₀ (lt_min (by positivity) one_pos), ?_⟩
  intro X μ ν n l hsize hn₀ hX hμν hl; set F := torusFrame L t n with hF
  intro y; have hoddF : Odd F.blockSide := hodd
  have hn : ∀ i, F.extent i = n := fun _ => rfl; have hn0 : 0 < n := by omega
  obtain ⟨hlγ, hls, hl1⟩ := (le_min_iff.mp hl).imp id le_min_iff.mp
  have hmin := (hleast F X μ ν n l rfl hn hsize hX hμν hlγ).1
  obtain ⟨φ, hU⟩ := (habel F X μ ν n l hoddF hn hn0 hX hμν hl1 F.top le_rfl).1
  set V := constantCurvatureChain F X μ ν l F.top with hV
  have hflux : levelFlux F μ l F.top = 2 * Real.pi * l / (n : ℝ) ^ 2 := by simp [levelFlux, BlockFrame.period, hn]
  have hsmallV : IsSmallCurvature s V := fun p hp => by
    have h1 := LinearFlux.plaquetteDefect_of_linear_le hX hU hμν p hp
    rw [hflux, abs_of_nonneg (by positivity)] at h1; linarith
  have hcl := (hc.estimates F s V ⟨rfl, n, hsize, hn⟩ hspos (min_le_left _ _) hsmallV).minimizer
  have hπ : c.ρA < Real.pi := by linarith [Real.pi_gt_three, hc.classical.1.2.1]
  have heq := (TopLevelSites.minimizingCoordinates_cold hoddF hπ le_rfl hcl).2.2
  obtain ⟨w, hw, hcw, huniq⟩ := hcl
  have hsite : ∀ x : F.Site F.depth, x ∈ sitesOfCells (finiteCells F) F.depth :=
    fun x => blocksCoverLowerLevel F hoddF (fun i => by rw [hn]; exact hn0) x
  have hbond := FrameTorusAction.mem_innerBonds_of_all_sites hsite
  have hplaq := FrameTorusAction.mem_innerPlaquettes_iff_of_all_sites hsite
  have hlow : IsCubicTorusAbove L t n₀ F := ⟨rfl, rfl, n, hn, hn₀⟩
  have hsmallσ : IsSmallCurvature σ (chartedField w V) := fun p hp => by
    linarith [hcw p ((hplaq p).mpr hp), (min_le_right _ _ : s ≤ σ)]
  have hw' : w = minimizingCoordinates a (finiteCells F) V c.ρA :=
    heq w ⟨hw.1, fun b hb => (hw.2.1 b hb).trans (min_le_left _ _), hw.2.2⟩
  have hstep : fieldAboveFrame true a c.ρA m V (0 : StepVariable (finiteCells F)) = chartedField
    (minimizingCoordinates a (finiteCells F) V c.ρA) V := LocalDensityAtFrame.fieldAboveFrame_zero true a c.ρA m V
  obtain ⟨γ, _, hagree⟩ := huniq _ hmin
  have e : constantCurvatureChain F X μ ν l F.depth = gaugeTransform γ (chartedField w V) :=
    funext fun x => funext fun i => hagree (x, i) (hbond _)
  unfold centredExpansion subtractTrivial; rw [hstep, ← hw', e, hrow.gauge_invariant F hlow y _ γ hsmallσ]

private theorem reflectedField_uniform {F : BlockFrame} (m : ℕ) (y : F.Cell) :
    reflectedField m y (uniformField F F.top) = uniformField (reflectedFrame F m) (reflectedFrame F m).top := funext fun z => funext fun i => by
  simp [reflectedField, uniformField]
theorem stepFrame_uniformField_zero {a : ℝ} {L : ℕ} {c : ColdChainParameters} {m : ℕ} {F : BlockFrame}
    (hc : c.Admissible a L) (hm : 16 ≤ m) (hF : IsBlockTorus L F) (b : F.Site F.depth × Fin 4) :
    stepFrame false a c.ρA m b (uniformField F F.top) = 0 := by
  have hz := torusCoordinate_uniformField_zero hc hF.1 hF.2 b
  change bondFrameCoord a c.ρA m b (uniformField F F.top) = 0
  unfold bondFrameCoord; split_ifs
  · unfold reflectedBondCoord; rw [reflectedField_uniform]
    exact torusCoordinate_uniformField_zero (F := reflectedFrame F m) hc hF.1
      ⟨4 * m, by omega, fun _ => rfl⟩ (reflectedBond m b)
  · exact hz
theorem uniformAboveFrame : ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters) (m : ℕ), c.Admissible a L → 16 ≤ m →
      ∀ F : BlockFrame, IsBlockTorus L F →
        fieldAboveFrame false a c.ρA m (uniformField F F.top) 0 = uniformField F F.depth := by
  intro a L c m hc hm F hF
  exact fieldAboveFrame_uniform (F := F) false a c.ρA m (stepFrame_uniformField_zero hc hm hF)
end YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages YangMills.Construction.Interpolation
namespace YangMills.Construction.ColdStepAtMirrorFrames
variable {F : BlockFrame}
namespace FrameDensity
theorem cellSupDist_fineBondAt_le (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i)
    {r : ℕ} (Y : F.Cell) (u o : Fin 4 → ℤ) (i : Fin 4) (hu : WithinRadius r u) (ho : o ∈ centredCube F.blockSide) :
    cellSupDist Y (enclosingCell (fineBondAt Y u o i).1) ≤ r ∧
      cellSupDist Y (enclosingCell ((fineBondAt Y u o i).1 + unitStep F.depth i)) ≤ r + 1 := by
  have hd : cellSupDist Y (enclosingCell (fineBondAt Y u o i).1) ≤ r := by
    simp only [fineBondAt]; rw [BlockOffsets.enclosingCell_offset hL hs _ o ho, BlockLines.cellSupDist_comm]
    exact BlockWeights.cellSupDist_add_siteOfCoords_le Y u hu
  exact ⟨hd, (PatchLocality.cellSupDist_triangle Y _ _).trans (Nat.add_le_add hd
    (LumpContours.BlockLevels.cellSupDist_enclosingCell_step_le (Nat.le_succ _) hL (fineBondAt Y u o i).1 i))⟩
theorem mixedBondDerivative_zero {G : F.GaugeField F.top → ℝ} (W : F.GaugeField F.top) (c : Fin 0 → F.Site F.top × Fin 4) (X : Fin 0 → imaginaryQuaternions) :
    mixedBondDerivative G W c X = G W := bondDeriv_eq_of_order_zero _ _ _ _
end FrameDensity
open FrameDensity in
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
theorem frameDensityBoundsEventually_holds (hW : frameBoundsStatement)
    (hOne : FrameDensityOnTorus) (hTwo : ChartResponse.SharesAndContoursAgreeOnTwoTori) (hGS : CellEnergyShareInvariant)
    (hCmp : DerivativeInterpolation.DerivDiffLeOfCloseAlongLines) : frameDensityBoundsEventually := fun a ha => by
  classical
  refine ⟨2 ^ 40, fun L hL hL40 c hc => ?_⟩
  obtain ⟨Cf, C, σ₀, hCf, hC, hσ₀, hFH⟩ := hW a L c ha hL hL40 hc
  obtain ⟨Bk, hBk, hone⟩ := hOne a L c ha hL hL40 hc C hC; obtain ⟨C₂, hC₂, htwo⟩ := hTwo a L c ha hL hL40 hc
  obtain ⟨D, hD, hcmp⟩ := hCmp; let Cc := 2 * D
  have hCc : 0 < Cc := by positivity
  have hδ₁ : 0 < c.δ₁ := hc.positivity.1; have hδ₂ : 0 < c.δ₂ := hc.classical.1.2.2.2.1
  have hs₀ : 0 < c.s₀ := hc.classical.1.2.2.1
  have hlet : 2 ^ 6 * c.δ₂ ≤ c.δ₁ := hc.inequalities.2.1
  have hσA : 16 * c.s₀ ≤ c.σA := hc.inequalities.2.2.1
  have hLpos : 1 ≤ L := hL.pos; obtain ⟨Cw, hCw, hwt⟩ := torusDecayFactor_le_exp c.δ₂ hδ₂ L hLpos
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = C₂ + c.N 0 := ⟨_, rfl⟩
  have hN0 : 0 < c.N 0 := hc.positivity.2.2.2.2.2.1 0
  have hC₃0 : 0 < C₃ := by rw [hC₃]; linarith
  obtain ⟨Bb, hBb⟩ : ∃ Bb, Bb = Bk + C₃ / Cf ^ 3 := ⟨_, rfl⟩
  have hBb0 : 0 < Bb := by rw [hBb]; positivity
  let Ct₀ := max (2 * Bk * Cf * Cw) (Cc * Bb * Cf * Cw)
  obtain ⟨σ₁, hσ₁d⟩ : ∃ σ₁, σ₁ = min (σ₀ / 2) (min (2 / 5 * c.s₀) (min (2 / 5) (1 / (128 * (L : ℝ) * C)))) := ⟨_, rfl⟩
  have hCpos : 0 < C := by linarith
  have hσ₁0 : 0 < σ₁ := by
    rw [hσ₁d]; refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
  refine ⟨Ct₀, fun Ct hCt => ⟨c.δ₂ / 2 ^ 14, by positivity, fun κ hκ hκ' => ⟨1, one_pos,
    fun η₃ _ _ _ => ⟨0, fun b _ => ⟨σ₁, hσ₁0, fun σ hσ hσσ p _ => ⟨0, fun Cs _ E _ =>
      ⟨64, fun n₀ hn => ⟨0, fun CE _ => ?_⟩⟩⟩⟩⟩⟩⟩⟩
  obtain ⟨y₀, -, hy⟩ := SummableBounds.frameRadius_bounds Estimates.frameRadiusGrowth Cf C hσ hδ₂
  refine ⟨max y₀ 1, fun g hg t x hxg => ?_⟩
  obtain ⟨hy₀, hx⟩ := max_le_iff.mp (hg.trans hxg)
  let m := frameRadius x; let δ := κ / 2 ^ 10
  obtain ⟨hm, hgap, -, hx1, -⟩ := hy x hy₀; change frameDecayBound Cf c.δ₂ m ≤ _ at hgap
  change C * x ^ 2 * frameDecayBound Cf c.δ₂ m ≤ _ at hx1
  simp only [hσ₁d, le_min_iff] at hσσ; obtain ⟨hσa, hσb, hσc, hσd⟩ := hσσ
  obtain ⟨ω, hωd⟩ : ∃ ω, ω = frameDecayBound Cf c.δ₂ m := ⟨_, rfl⟩
  have hω0 : 0 < ω := by
    rw [hωd]; unfold frameDecayBound; positivity
  rw [← hωd] at hgap hx1
  have hωσ : ω ≤ σ := hgap.trans (mul_le_of_le_one_left hσ.le (show (2 : ℝ)⁻¹ ^ 10 ≤ 1 by norm_num))
  have hω1 : ω ≤ 1 := by linarith only [hωσ, hσc]
  have hδle : δ ≤ c.δ₂ / 64 := by
    unfold δ; have : (0 : ℝ) ≤ c.δ₂ := hδ₂.le
    norm_num at hκ' ⊢; linarith
  have hmr : (0 : ℝ) ≤ m := by positivity
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  -- The same exponential absorbs the spatial weight for both the near and far comparisons.
  have decay (n : ℕ) (z B : ℝ) (hB : 0 ≤ B) (hBC : B * Cf * Cw ≤ Ct) (hz : z + c.δ₂ / 32 * n ≤ c.δ₂ / 8 * m) :
      x * B * ω * Real.exp z ≤ Ct * x * Real.exp (-(c.δ₂ / 8 * m)) / torusDecayFactor L δ n := by
    rw [le_div_iff₀ (torusDecayFactor_positive _ _ _)]
    refine (mul_le_mul_of_nonneg_left (hwt δ hδle n) (by positivity : 0 ≤ x * B * ω * Real.exp z)).trans ?_
    rw [hωd, frameDecayBound]
    calc
      _ = (B * Cf * Cw) * x * Real.exp (-(c.δ₂ / 4 * m) + (z + c.δ₂ / 32 * n)) := by
        rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hBC hx0.le)
        (Real.exp_le_exp.mpr (by linarith only [hz])) (Real.exp_pos _).le
        (mul_nonneg ((show 0 ≤ B * Cf * Cw by positivity).trans hBC) hx0.le)
  have hTop : ∀ F : BlockFrame, IsCubicTopTorus L t n₀ F → IsBlockTorus L F ∧ Odd F.blockSide ∧ (∀ i, 2 ≤ F.extent i) ∧
      (∀ i j, F.extent i = F.extent j) ∧ F.depth = t := by
    rintro F ⟨h1, h2, n, h3, h4⟩
    refine ⟨⟨h1, n, by omega, h3⟩, by rw [h1]; exact hL, fun i => ?_, fun i j => ?_, h2⟩
    · rw [h3]; omega
    · rw [h3, h3]
  have hAt (σ' : ℝ) (h1 : σ ≤ σ') (h2 : σ' ≤ 2 * σ) (F : BlockFrame) (hF : IsCubicTopTorus L t n₀ F)
      (V : F.GaugeField F.top) (hV : IsSmallCurvature (5 / 4 * σ') V) :
      FrameBoundsAt a L c Cf C σ' x m t n₀ F V ∧ FramesNearAtTop L a σ' C ω c m V := by
    obtain ⟨hch, hodd, hs2, hcub, htt⟩ := hTop F hF
    have hgap' : frameDecayBound Cf c.δ₂ m ≤ 2⁻¹ ^ 10 * σ' :=
      hωd ▸ hgap.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have hH := hFH σ' x m t n₀ (lt_of_lt_of_le hσ h1) (by linarith only [h2, hσa]) hm hn hgap'
      (by rw [← hωd]; exact hx1) F V hF hV
    refine ⟨hH, ?_⟩; have hσ'1 : σ' ≤ 1 := by linarith only [h2, hσc]
    have hσ'0 : 0 ≤ σ' := by linarith only [h1, hσ]
    have hdiff := frameGap_norm_bounds hH.1 hH.2.1 hCf hδ₂.le hσ'0; rw [← hωd] at hdiff
    refine framesNearAtTop_of_bounds hodd (fun i => by have := hs2 i; omega) hH.2.1
      (fun b hb => (hdiff b hb).1.trans (mul_le_of_le_one_right hω0.le hσ'1)) (fun b hb => (hdiff b hb).2)
      ?_ ?_ hω0.le
    · calc C * σ' ≤ C * (2 * (1 / (128 * (L : ℝ) * C))) :=
            mul_le_mul_of_nonneg_left (h2.trans (by gcongr)) hCpos.le
           _ = _ := by field_simp; ring
    · linarith only [h2, hσb, hσA, hωσ, hσ, hs₀]
  have hOneAt (σ' : ℝ) (h1 : σ ≤ σ') (h2 : σ' ≤ 2 * σ) (F : BlockFrame) (hF : IsCubicTopTorus L t n₀ F)
      (V : F.GaugeField F.top) (hV : IsSmallCurvature (5 / 4 * σ') V) (Y : F.Cell) :=
    hone x σ' ω (5 / 4 * σ') m F V (by linarith only [hx]) (by linarith only [h1, hσ]) (by linarith only [h2, hσb]) hω0.le hω1 (hTop F hF).1 hV
      (hAt σ' h1 h2 F hF V hV).2 Y
  have hsmall : ∀ σ' : ℝ, σ ≤ σ' → σ' ≤ 2 * σ → ∀ F : BlockFrame, IsCubicTopTorus L t n₀ F → ∀ V : F.GaugeField F.top,
      IsSmallCurvature (5 / 4 * σ') V → IsAdmissibleChartPoint L c.σA (fun z i => stepFrame false a c.ρA m (z, i) V) V := by
    intro σ' h1 h2 F hF V hV
    simpa [interpolatedFrame] using (hAt σ' h1 h2 F hF V hV).2.between 1 ⟨zero_le_one, le_rfl⟩
  have hchain : ∀ (s : ℝ) (F : BlockFrame) (V : F.GaugeField F.top), IsBlockTorus L F → 0 < s → s ≤ c.s₀ →
      IsSmallCurvature s V → c.EstimatesAt a s V := fun s F V hch h0 h1 hV =>
    hc.estimates F s V hch h0 (by linarith only [h1, hσA, hs₀]) hV
  have hσs : 5 / 4 * σ ≤ c.s₀ := by linarith only [hσb, hs₀]
  have hσ2 : σ ≤ 2 * σ := by linarith only [hσ]
  have hσ54 : 0 < 5 / 4 * σ := by linarith only [hσ]
  have hCt2 : 2 * Bk * Cf * Cw ≤ Ct := (le_max_left _ _).trans hCt
  have hCt1 : Bk * Cf * Cw ≤ Ct := by linarith only [hCt2, show 0 ≤ Bk * Cf * Cw by positivity]
  have hCt3 : Cc * Bb * Cf * Cw ≤ Ct := (le_max_right _ _).trans hCt
  have larger {G : BlockFrame} {W : G.GaugeField G.top} (h : IsSmallCurvature (9 / 8 * σ) W) :
      IsSmallCurvature (5 / 4 * σ) W := fun p hp => (h p hp).trans_le (by linarith only [hσ])
  dsimp only [StepParameters.frameFamily, StepParameters.decayRate]
  refine ⟨⟨fun F hF Y V hV k e X => ?_, fun F hF Y V γ hV => ?_, fun F hF Y h V hV => ?_⟩,
    fun F hF Y V k e X hV hk1 hk3 hX => ?_, ?_⟩
  · exact ((hOneAt σ le_rfl hσ2 F hF V (larger hV) Y).1 k e X).contDiffAt
  · have hV := larger hV; obtain ⟨hch, hodd, hs2, hcub, htt⟩ := hTop F hF
    have hS := (hAt σ le_rfl hσ2 F hF V hV).1.2.1 false
    change frameDensity false a c.ρA x m Y (gaugeTransform γ V) = frameDensity false a c.ρA x m Y V
    unfold frameDensity
    rw [(hGS a L c ha hL hL40 hc F _ _ V hch (hsmall σ le_rfl hσ2 F hF V hV) Y).1 γ
      (fun b hb => hS.gauge_covariant b hb γ), (hchain _ F V hch hσ54 hσs hV).cellShares.2.2.2.1 Y γ]
  · have hV := larger hV; obtain ⟨hch, hodd, hs2, hcub, htt⟩ := hTop F hF
    have hS := (hAt σ le_rfl hσ2 F hF V hV).1.2.1 false
    change frameDensity false a c.ρA x m (Y + h) (translateField h V) = frameDensity false a c.ρA x m Y V
    unfold frameDensity
    rw [(hGS a L c ha hL hL40 hc F _ _ V hch (hsmall σ le_rfl hσ2 F hF V hV) Y).2 h
      (fun b hb => hS.translation_invariant b hb h), minimalCellShare_translate hs2 hcub (hchain _ F V hch hσ54 hσs hV).cellShares Y h]
  · have hV := larger hV; obtain ⟨hch, hodd, hs2, hcub, htt⟩ := hTop F hF
    have hspan : bondSpan Y e ≤ 2 * bondListDistance Y e :=
      bondSpan_le_twice_of_radius BlockLines.cellSupDist_comm PatchLocality.cellSupDist_triangle
        (fun l => Finset.le_sup (f := fun l => cellSupDist Y (e l).1) (Finset.mem_univ l))
    have hr : (bondSpan Y e : ℝ) ≤ 2 * bondListDistance Y e := by exact_mod_cast hspan
    refine ((hOneAt σ le_rfl hσ2 F hF V hV Y).2 k e X hk3 hX).trans
      (decay (bondSpan Y e) (-(c.δ₂ / 4 * bondListDistance Y e)) Bk hBk.le hCt1 ?_)
    linarith only [mul_le_mul_of_nonneg_left hr hδ₂.le, mul_nonneg hδ₂.le hmr,
      mul_nonneg hδ₂.le (Nat.cast_nonneg (α := ℝ) (bondListDistance Y e))]
  · intro F F' hF hF' Y Y' V V' r k h X hV hV' hA hk hb hX
    have hV := larger hV; have hV' := larger hV'
    obtain ⟨hch, hodd, hs2, hcub, htt⟩ := hTop F hF
    obtain ⟨hch', hodd', hs2', hcub', htt'⟩ := hTop F' hF'
    by_cases hr : r ≤ 4 * m
    · have h1 := (hOneAt σ le_rfl hσ2 F hF V hV Y).2 k (bondsAt Y h) X (by omega) hX
      have h2 := (hOneAt σ le_rfl hσ2 F' hF' V' hV' Y').2 k (bondsAt Y' h) X (by omega) hX
      have hxB : 0 ≤ x * Bk * ω := by positivity
      have he (d : ℕ) : Real.exp (-(c.δ₂ / 4 * d)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      refine ((abs_sub _ _).trans (add_le_add (h1.trans (mul_le_of_le_one_right hxB (he _)))
        (h2.trans (mul_le_of_le_one_right hxB (he _))))).trans ?_
      rw [← two_mul]; have hrr : (r : ℝ) ≤ 4 * m := by exact_mod_cast hr
      have h := decay r 0 (2 * Bk) (by positivity) hCt2 (by nlinarith only [hrr, hδ₂])
      rw [Real.exp_zero, mul_one] at h; exact (show 2 * (x * Bk * ω) = x * (2 * Bk) * ω by ring).trans_le h
    · have hr4 : 4 * m < r := by omega
      have hrr : 4 * (m : ℝ) < r := by exact_mod_cast hr4
      have hside : ∀ {G : BlockFrame}, (∀ i, 2 ≤ G.extent i) → (∀ i, G.extent i = 0 ∨ 2 * r + 2 < G.extent i) →
          ∀ i, 4 * m + 5 < G.extent i := fun {G} h1 h2 i => by
        have h3 := (h2 i).resolve_left (by have := h1 i; omega)
        omega
      have hbig := hside hs2 hA.1; have hbig' := hside hs2' hA.2.1
      obtain ⟨r', hr'⟩ : ∃ r', r' = r - m - 2 := ⟨_, rfl⟩; have hr'r : r' ≤ r := by omega
      have hr'1 : 1 ≤ r' := by omega
      have hr'2 : (r : ℝ) / 2 ≤ r' := by
        rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (show r ≤ r' * 2 by omega)
      have hrpos : (0 : ℝ) ≤ r := by positivity
      obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(c.δ₁ * ((r : ℝ) / 2))) := ⟨_, rfl⟩
      have hE0 : 0 < E := hE.symm ▸ Real.exp_pos _
      have hs2σ : 0 < 5 / 4 * (2 * σ) := by linarith only [hσ]
      have hs2σ' : 5 / 4 * (2 * σ) ≤ c.s₀ := by linarith only [hσb]
      have hval : ∀ (W : F.GaugeField F.top) (W' : F'.GaugeField F'.top), IsSmallCurvature (5 / 4 * (2 * σ)) W →
          IsSmallCurvature (5 / 4 * (2 * σ)) W' → AgreeOnBall (finiteCells F) W (finiteCells F') W' Y Y' r →
          |frameDensity false a c.ρA x m Y W - frameDensity false a c.ρA x m Y' W'| ≤ x * (C₃ * E) := fun W W' hW hW' hAg => by
        have hH := (hAt (2 * σ) hσ2 le_rfl F hF W hW).1
        have hsame := (hH.2.2.2 F' W' Y Y' r hF' hW' hAg false).eq_of_far rfl hbig hbig'
        have hchart : ∀ (h o : Fin 4 → ℤ) (i : Fin 4), WithinRadius r' h → o ∈ centredCube L → fineBondAt Y h o i ∈ chordBonds (finiteCells F) →
            (fun z i => stepFrame false a c.ρA m (z, i) W) (fineBondAt Y h o i).1 i =
              (fun z i => stepFrame false a c.ρA m (z, i) W') (fineBondAt Y' h o i).1 i := fun u o i b3 b1 b2 => by
          have b1' : o ∈ centredCube F.blockSide := by rw [hch.1]; exact b1
          obtain ⟨b4, b5⟩ := cellSupDist_fineBondAt_le hodd hs2 Y u o i b3 b1'
          have hb2 : IsFineBondWithinRadius Y r u o i := ⟨b1', b2, fun l => (b3 l).trans (by exact_mod_cast hr'r), by omega, by omega⟩
          have hm' : (m : ℝ) < (r : ℝ) - cellSupDist Y (enclosingCell (fineBondAt Y u o i).1) := by
            rw [lt_sub_iff_add_lt]
            exact_mod_cast (show m + cellSupDist Y (enclosingCell (fineBondAt Y u o i).1) < r by omega)
          exact (hsame u o i hb2 hm').1
        have hS := (htwo F F' _ _ W W' Y Y' r' hr'1 hch hch' (by rw [htt, htt']) (hsmall (2 * σ) hσ2 le_rfl F hF W hW)
          (hsmall (2 * σ) hσ2 le_rfl F' hF' W' hW') (hAg.mono hr'r) hchart).1
        have hloc2 := ((hchain _ F W hch hs2σ hs2σ' hW).locality F' W' Y Y' r (by rw [hch.1, hch'.1]) (by rw [htt, htt'])
          hch'.2 hW' hAg).1 0 Fin.elim0 Fin.elim0 (fun l => l.elim0) (fun l => l.elim0)
        rw [mixedBondDerivative_zero, mixedBondDerivative_zero] at hloc2
        have hfac : derivativeScale (5 / 4 * (2 * σ)) 0 * c.N 0 * Real.exp (-c.δ₁ * r) ≤ c.N 0 * E := by
          have h1 : derivativeScale (5 / 4 * (2 * σ)) 0 ≤ 1 := by
            simp only [derivativeScale, if_true]; nlinarith only [hσc, hσ]
          have h4 : Real.exp (-c.δ₁ * r) ≤ E := by
            rw [hE]; apply Real.exp_le_exp.mpr; nlinarith only [hrpos, hδ₁]
          exact mul_le_mul ((mul_le_of_le_one_left hN0.le h1)) h4 (Real.exp_pos _).le hN0.le
        have hS2 : C₂ * Real.exp (-(c.δ₁ * r')) ≤ C₂ * E := by
          refine mul_le_mul_of_nonneg_left ?_ hC₂.le; rw [hE]
          apply Real.exp_le_exp.mpr; nlinarith only [hr'2, hδ₁]
        unfold frameDensity; rw [← mul_sub, sub_sub_sub_comm, abs_mul, abs_neg, abs_of_pos hx0, hC₃, add_mul]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hS.trans hS2) (hloc2.trans hfac))) hx0.le
      -- Interpolating through order two only needs the third derivative.
      have third (G : BlockFrame) (hG : IsCubicTopTorus L t n₀ G) (Z : G.Cell) :
          DerivativeInterpolation.ThirdDerivativeControl
            (frameDensity false a c.ρA x m Z) (5 / 4 * (2 * σ)) (x * Bb) := by
        intro W hW; obtain ⟨ha, hd⟩ := hOneAt (2 * σ) hσ2 le_rfl G hG W hW Z
        refine ⟨fun n c X => (ha n c X).contDiffAt, fun e X hX => (hd 3 e X le_rfl hX).trans ?_⟩
        refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans ?_
        exact (mul_le_of_le_one_right (by positivity) hω1).trans
          (mul_le_mul_of_nonneg_left (by rw [hBb]; exact le_add_of_nonneg_right (by positivity)) hx0.le)
      -- Set the interpolation radius to the frame gap times the desired spatial decay.
      let d := Real.exp (-(c.δ₂ / 32 * r)); have hd : 0 < d := Real.exp_pos _
      have ht : ω * d ≤ ω := mul_le_of_le_one_right hω0.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      have hv : x * (C₃ * E) ≤ x * Bb * (ω * d) ^ 3 := by
        have hE3 : E ≤ (Real.exp (-(c.δ₂ / 4 * m)) * d) ^ 3 := by
          unfold d; rw [hE, ← Real.exp_add, ← Real.exp_nat_mul, Real.exp_le_exp]; push_cast
          linarith only [mul_le_mul_of_nonneg_right hlet hrpos,
            mul_le_mul_of_nonneg_left hrr.le hδ₂.le, mul_nonneg hδ₂.le hrpos]
        have hc3 : C₃ ≤ Bb * Cf ^ 3 := by
          rw [← div_le_iff₀ (by positivity : 0 < Cf ^ 3), hBb]; exact le_add_of_nonneg_left hBk.le
        rw [hωd, frameDecayBound]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul hc3 hE3 hE0.le (by positivity)) hx0.le).trans_eq (by ring)
      have hgap' : 5 / 4 * σ + 8 * (ω * d) ≤ 5 / 4 * (2 * σ) := by norm_num at hgap; linarith only [ht, hgap, hσ]
      have hM : 0 < x * Bb * (ω * d) ^ 3 := by positivity
      have hres := hcmp (G := frameDensity false a c.ρA x m Y) (G' := frameDensity false a c.ρA x m Y')
        hk (mul_pos hω0 hd) hgap' hM (show 0 ≤ x * Bb by positivity) hV hV' hA hb hX
        (third F hF Y) (third F' hF' Y') (fun W W' hW hW' hA => (hval W W' hW hW' hA).trans hv)
      have hstep := LandauKolmogorov.balance k (p := 3) (by norm_num) hM
        (show 0 < x * Bb by positivity) (mul_pos hω0 hd) rfl
      simp only [Nat.cast_ofNat] at hstep
      rw [← hstep, ← two_mul, ← mul_assoc, mul_comm D 2] at hres
      have hradius : x * Bb * (ω * d) ^ 3 / (ω * d) ^ k ≤ x * Bb * (ω * d) := by
        refine (div_le_div_of_nonneg_left hM.le (by positivity)
          (pow_le_pow_of_le_one (by positivity) (ht.trans hω1) hk)).trans_eq ?_
        field_simp
      refine (hres.trans (mul_le_mul_of_nonneg_left hradius hCc.le)).trans ?_
      rw [← mul_assoc Cc, show Cc * (x * Bb) * (ω * d) = x * (Cc * Bb) * ω * d by ring]
      exact decay r (-(c.δ₂ / 32 * r)) (Cc * Bb) (by positivity) hCt3 (by linarith only [mul_nonneg hδ₂.le hmr])
end YangMills.Construction.ColdStepAtMirrorFrames
