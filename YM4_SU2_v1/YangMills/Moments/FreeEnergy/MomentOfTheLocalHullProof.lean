import YangMills.Moments.FreeEnergy.SixteenOffsetsSeparatePlaces
import YangMills.Moments.Correlations.ObservablesOfTheExpansionCoincide
import YangMills.Moments.FreeEnergy.MeansOfTheLocalHull
import YangMills.Moments.FreeEnergy.CopiesByTranslationsOfTheChainProof
import YangMills.Moments.Correlations.TheChainMovesWithATranslationProof
open scoped Classical
open MeasureTheory
namespace YangMills.Construction.HullsInEveryVolume
open TorusFields TorusLumps RenormalizationStepParameters StepSettings StepReturn WeightedResponses HullTrees ChainNoise ChessboardGrids
theorem box_subset_cellSites {n : ℕ} [NeZero n] (z : TorusSite n) (R l : ℕ) (hR : 2 * R < l) (hl : l ≤ n) :
    HullTrees.box z R ⊆ (⟨l, fun i => ((z i).val : ℤ) - (R : ℤ) - 1⟩ : MirrorGrid).cellSites n 0 := by
  apply box_subset_cell_of_lower_corner
  · exact Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr (Nat.div_pos hl (show 0 < l by omega))
  · refine fun i => ⟨0, by simpa using hR, ?_⟩; simp
variable {ℓ : StepParameters} in
variable {β : ℝ} {u n M : ℕ} [NeZero n] in
theorem pairExpectation_le_norm (hCh : chessboardEstimateStatement) (hodd : Odd ℓ.side) (h16 : 2 ^ 16 ≤ ℓ.side)
    (hM : 2 ≤ M + u) (hb : 0 < β) (hn : n = 2 * ℓ.side ^ M) {g : MirrorGrid} (hg : IsGridOfTorus g ℓ.side M)
    {c : Fin 4 → ℕ} (hc : c ∈ g.cellIndices n) {Φ : TorusField (fineSide ℓ.side u n) × ChainNoise ℓ u n → ℝ}
    (hin : IsCellObservable ℓ g u n c Φ) : pairExpectation ℓ β u n Φ ≤
    (g.atDepth ℓ.side u).chessboardNormAt β (fineSide ℓ.side u n) c (noiseExpectation ℓ u n Φ) := by
  simpa only [Finset.prod_singleton, pairExpectation, id_eq] using
    separateCellsExpectation_atGrid ℓ β u n g hodd hCh h16 hb hM hn hg {c} id (fun _ => Φ)
      (fun _ h => by obtain rfl := Finset.mem_singleton.mp h; exact hc)
      (fun _ _ _ _ h => h) (fun _ h => by obtain rfl := Finset.mem_singleton.mp h; exact hin)
theorem localHullMomentBound_proof (hCh : chessboardEstimateStatement) (hCo : translatedCopiesBoundStatement)
    (hLo : localHullSubsetStatement) (hRe : localHullLocalityStatement)
    (hEx : totalSizeExpMomentStatement) (hNo : noiseRepresentationStatement)
    (hWh : ResponseInTheExpansion.chainMeasurabilityStatement) : localHullMomentBound := by
  obtain ⟨CE, hE⟩ := hEx; refine ⟨fun Tb => 16 * |CE Tb|, ?_⟩
  have H := HullTrees.EventuallyInParameters.inter (HullTrees.EventuallyInParameters.inter hLo hRe) (HullTrees.EventuallyInParameters.inter hE hNo)
  refine HullTrees.EventuallyInParameters.mono_above H fun Tb hD => ⟨0, ?_⟩
  rintro y _ Kr hfit hF _ ⟨⟨hLo', hRe'⟩, hE', hNo'⟩; intro g β K m T u n _ hAt z D hD0
  obtain ⟨⟨rule, hrule⟩, hLaw⟩ := hNo' g β K m T hAt.chain; obtain ⟨hBo, hCarry⟩ := hLaw rule hrule u n hAt
  have hflow := hAt.chain; have hLg : 2 ^ 16 ≤ (Tb.stepParameters y).side := hfit.L_ge
  have hL1 : 1 < (Tb.stepParameters y).side := by omega
  have hx1 := hfit.y₁_ge.trans (hflow.reads_flow.onFamily u hAt.le).le_coupling
  have hx : 0 < stageCoupling T u := zero_lt_one.trans_le hx1
  have hβ : 0 < β := zero_lt_one.trans_le (hfit.y₁_ge.trans (hflow.floor_le 0 (Nat.zero_le _)))
  obtain ⟨hm, hnM, -, -, -⟩ := hAt.dimensions hD; obtain ⟨hhot, -, hlaw⟩ := hWh
  have hl := hlaw (Tb.stepParameters y) hfit hfit.depth_lt T hflow.cutoff_bottom hflow.marks
  have hs₁ := (hF.s₁_pos hfit.a_ge).le; have hle := fun w => (hLo' g β K m T u n hAt w).1
  obtain ⟨B, hB⟩ := HullMeans.localWeight_bounded T Kr.s₁ hs₁ u n
  have hreach := hRe' g β K m T u n hAt rule hrule z D hD0; have hexp := hE' g β K m T u n hAt
  let ℓ := Tb.stepParameters y; let A := |CE Tb| * Real.log (stageCoupling T u)
  have hlog : 0 ≤ Real.log (stageCoupling T u) := Real.log_nonneg hx1
  have hA : 0 ≤ A := mul_nonneg (abs_nonneg _) hlog
  have hmoment : ∫ w, Real.exp (totalSize T Kr.s₁ u n w) ∂(markedSampleLaw T β u n) ≤
      Real.exp (A * (n : ℝ) ^ 4) := hexp.2.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hlog) (by positivity)))
  have hsizes (w) (z') := MomentLaw.siteSize_nonneg T hs₁ u n w z'
  have hbelow (z') (w) : localWeight T Kr.s₁ u n z' D w ≤ siteSize T Kr.s₁ u n w z' := by
    unfold localWeight; split
    next hy => exact (hle w _).2 z' hy
    · exact hsizes w z'
  have hr : 1 ≤ stageRange T u := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hx _)
  have hrR : (1 : ℝ) ≤ (stageRange T u : ℝ) := by exact_mod_cast hr
  set a : ℝ := 16 * D + 40 * (stageRange T u : ℝ) with ha'
  set R : ℕ := ⌊2 * D⌋₊ + 6 * stageRange T u with hRdef; have hc2 : 1 < 2 * R + 1 := by omega
  let p := Nat.clog (Tb.stepParameters y).side (2 * R + 1)
  have hR : 2 * R < (Tb.stepParameters y).side ^ p := Nat.le_pow_clog hL1 (2 * R + 1)
  have hup : (((Tb.stepParameters y).side ^ p : ℕ) : ℝ) ≤ ((Tb.stepParameters y).side : ℝ) * a := by
    have hnat := leastPowerAbove_le _ _ hL1 hc2; unfold leastPowerAbove at hnat
    refine le_trans (b := ((Tb.stepParameters y).side : ℝ) * ((2 * R + 1 : ℕ) : ℝ))
      (by exact_mod_cast hnat) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have h1 : ((⌊2 * D⌋₊ : ℕ) : ℝ) ≤ 2 * D := Nat.floor_le (by linarith)
    rw [hRdef, ha']; push_cast; linarith
  have hfin (v : ℕ) (hv : v ≤ 2 * ℓ.side ^ p) : Real.exp (A * (v : ℝ) ^ 4) ≤
      Real.exp (16 * |CE Tb| * Real.log (stageCoupling T u) * ((ℓ.side : ℝ) * a) ^ 4) := by
    have hv' : (v : ℝ) ≤ 2 * ((ℓ.side : ℝ) * a) :=
      (show (v : ℝ) ≤ 2 * ((ℓ.side ^ p : ℕ) : ℝ) by exact_mod_cast hv).trans
        (mul_le_mul_of_nonneg_left hup (by norm_num))
    refine Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg v) hv' 4) hA).trans_eq ?_)
    unfold A; ring
  by_cases h2 : 2 * (Tb.stepParameters y).side ^ p ≤ n
  · have hle' : (Tb.stepParameters y).side ^ p ≤ n := by omega
    have hspos : 0 < (Tb.stepParameters y).side ^ p := by omega
    have hbox := box_subset_cellSites z R _ hR hle'
    have hmem : (0 : Fin 4 → ℕ) ∈ (⟨(Tb.stepParameters y).side ^ p,
        fun i => ((z i).val : ℤ) - (R : ℤ) - 1⟩ : MirrorGrid).cellIndices n :=
      Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.div_pos hle' hspos)
    let G : MirrorGrid := ⟨ℓ.side ^ p, fun i => ((z i).val : ℤ) - (R : ℤ) - 1⟩
    have hg : IsGridOfTorus G ℓ.side (m + (K-u)) := isGrid_of_leastPower G hL1 hc2 rfl hnM h2
    have : IsProbabilityMeasure (wilsonLaw β (fineSide ℓ.side u n)) := (hl β 0 (fineSide ℓ.side u n)).1
    have := ChainNoise.chainNoiseLaw_isProbability ℓ u n
    have hborel := HullMeans.measurable_localWeight T Kr.s₁ u n hhot
      (ResponseInTheExpansion.stageStates_measurable _ hfit T 0) z D
    let Φ := fun y => localScore rule T Kr.s₁ u n y D
    have hin : IsCellObservable ℓ G u n 0 (Φ z) := by
      refine ⟨((hborel.comp hBo).div_const 16).exp, ⟨Real.exp (B / 16), ?_⟩, fun p => (Real.exp_pos _).le, ?_⟩
      · intro p'; simp only [Φ, localScore, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hB z D _).2 (by norm_num))
      · exact hreach.1.mono hbox
    have hn := pairExpectation_le_norm (ℓ := ℓ) hCh hfit.L_odd hLg (M := m + (K-u)) (u := u) (by omega) hβ hnM hg hmem hin
    refine le_trans (le_of_eq ?_) (hn.trans (le_trans ?_ (hfin G.side (Nat.le_mul_of_pos_left _ (by decide)))))
    · obtain ⟨B', hB'⟩ := hin.bounded
      have hint : Integrable (Φ z) ((wilsonLaw β (fineSide ℓ.side u n)).prod (chainNoiseLaw ℓ u n)) :=
        Integrable.of_bound hin.measurable.aestronglyMeasurable B' (Filter.Eventually.of_forall fun p' => by
          rw [Real.norm_eq_abs]
          exact hB' p')
      rw [← hCarry, integral_map hBo.aemeasurable
        (by rw [hCarry]; exact (hborel.div_const 16).exp.aestronglyMeasurable)]
      exact integral_prod _ hint
    · obtain ⟨Y, hne, hvol, -, hcop⟩ := separated_copies (ℓ := ℓ) hCo β (u := u) hnM hg z Φ hin hreach.2
      let Ψ := fun p' => ∏ y ∈ Y, Φ y p' ^ 16
      let Θ : TorusField (fineSide ℓ.side u n) × ChainNoise ℓ u n → ℝ :=
        fun p' => Real.exp (totalSize T Kr.s₁ u n (rule.chain T u n p'.1 p'.2))
      have hΨ0 (p') : 0 ≤ Ψ p' := Finset.prod_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _
      have hpt (p') : Ψ p' ≤ Θ p' := by
        let w := rule.chain T u n p'.1 p'.2
        have hsum : ∑ y ∈ Y, siteSize T Kr.s₁ u n w y ≤ totalSize T Kr.s₁ u n w :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hsizes w y
        refine le_trans ?_ (Real.exp_le_exp.mpr hsum); rw [Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (Real.exp_pos _).le _) fun y _ => ?_
        change Real.exp (localWeight T Kr.s₁ u n y D w / 16) ^ 16 ≤ _
        rw [← Real.exp_natCast_mul, Real.exp_le_exp]; push_cast; linarith [hbelow y w]
      have hΘi : Integrable Θ ((wilsonLaw β (fineSide ℓ.side u n)).prod (chainNoiseLaw ℓ u n)) := by
        have h := hexp.1; rw [← hCarry] at h; exact h.comp_measurable hBo
      have hmean : pairExpectation ℓ β u n Ψ ≤ Real.exp (A * (n : ℝ) ^ 4) := by
        have hle : pairExpectation ℓ β u n Ψ ≤ pairExpectation ℓ β u n Θ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun W => integral_nonneg fun U => hΨ0 (W, U))
            hΘi.integral_prod_left ?_
          filter_upwards [hΘi.prod_right_ae] with W hi
          exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun U => hΨ0 (W, U)) hi
            (Filter.Eventually.of_forall fun U => hpt (W, U))
        refine hle.trans ((integral_prod Θ hΘi).symm.le.trans ?_); have h := hmoment
        rw [← hCarry, integral_map hBo.aemeasurable
          (by rw [hCarry]; exact hexp.1.aestronglyMeasurable)] at h
        exact h
      refine le_of_pow_le_pow_left₀ (n := 16 * Y.card) (by positivity) (Real.exp_pos _).le
        (hcop.trans (hmean.trans_eq ?_))
      rw [hvol, ← Real.exp_natCast_mul]; congr 1
      push_cast; ring
  · refine le_trans ?_ (hfin n (not_le.mp h2).le)
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      hexp.1 (Filter.Eventually.of_forall fun w => ?_)).trans hmoment
    have hs : siteSize T Kr.s₁ u n w z ≤ totalSize T Kr.s₁ u n w :=
      Finset.single_le_sum (f := fun y => siteSize T Kr.s₁ u n w y) (fun y _ => hsizes w y) (Finset.mem_univ z)
    exact Real.exp_le_exp.mpr (by linarith [hsizes w z, hbelow z w])
end YangMills.Construction.HullsInEveryVolume
