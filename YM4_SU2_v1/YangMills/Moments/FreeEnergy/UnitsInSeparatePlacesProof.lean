import YangMills.Moments.FreeEnergy.CopiesByTranslationsOfTheChainProof
import YangMills.Moments.FreeEnergy.MeansOfTheLocalHull
import YangMills.Moments.Correlations.TheChainMovesWithATranslationProof
import YangMills.Moments.FreeEnergy.SixteenOffsetsSeparatePlaces
namespace YangMills.Construction.HullsInEveryVolume.UnitNormBound
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory
-- Measures
variable {ℓ : TorusLumps.StepParameters}
open Classical in
theorem chessboardNorm_pow_le_separated (hCop : ChainNoise.translatedCopiesBoundStatement)
    (T : WeightedResponses.StageTower ℓ) (rule : ChainNoise.NoiseRule ℓ) {β : ℝ} {u n M : ℕ} [NeZero n]
    (hnM : n = 2 * ℓ.side ^ M) (E : WeightedResponses.MarkedSample ℓ u n → TorusFields.TorusSite n → Prop)
    (G : ChessboardGrids.MirrorGrid) (hg : ChessboardGrids.IsGridOfTorus G ℓ.side M)
    (z : TorusFields.TorusSite n) {c : Fin 4 → ℕ}
    (hin : ChainNoise.IsCellObservable ℓ G u n c (eventIndicator rule T u n E z))
    (hA : ∀ z', MeasurableSet {w | E w z'})
    (hmove : ∀ (z' : TorusFields.TorusSite n) (w : Fin 4 → ℤ)
      (p : TorusFields.TorusField (WeightedResponses.fineSide ℓ.side u n) × ChainNoise.ChainNoise ℓ u n),
      eventIndicator rule T u n E z' (ChainNoise.pairTranslate ℓ u n (fun i => (ℓ.side : ℤ) * w i) p) =
        eventIndicator rule T u n E (z' + TorusFields.siteOfInt fun i => (ℓ.side : ℤ) * w i) p)
    (hw : IsProbabilityMeasure (WeightedResponses.wilsonLaw β (WeightedResponses.fineSide ℓ.side u n)))
    (hchain : Measurable (fun p : TorusFields.TorusField (WeightedResponses.fineSide ℓ.side u n) ×
        ChainNoise.ChainNoise ℓ u n => rule.chain T u n p.1 p.2))
    (hmap : ((WeightedResponses.wilsonLaw β (WeightedResponses.fineSide ℓ.side u n)).prod
      (ChainNoise.chainNoiseLaw ℓ u n)).map (fun p => rule.chain T u n p.1 p.2) =
      WeightedResponses.markedSampleLaw T β u n) :
    ∃ A : Finset (TorusFields.TorusSite n), A.Nonempty ∧
      (n : ℝ) ^ 4 = 16 * (A.card : ℝ) * (G.side : ℝ) ^ 4 ∧ HullTrees.Separated (2 * G.side) A ∧
      (G.atDepth ℓ.side u).chessboardNormAt β (WeightedResponses.fineSide ℓ.side u n) c
          (ChainNoise.noiseExpectation ℓ u n (eventIndicator rule T u n E z)) ^
          (16 * A.card) ≤
        (WeightedResponses.markedSampleLaw T β u n).real {w | ∀ z' ∈ A, E w z'} := by
  obtain ⟨A, hne, hvol, hsep, hcop⟩ :=
    ChainNoise.separated_copies hCop β (u := u) hnM hg z (eventIndicator rule T u n E) hin (hmove z)
  refine ⟨A, hne, hvol, hsep, hcop.trans_eq ?_⟩
  rw [measureReal_events_eq_integral T β u n rule hchain hmap E _ hA]
  change _ = ChainNoise.pairExpectation ℓ β u n (fun p => ∏ y ∈ A, eventIndicator rule T u n E y p)
  refine congrArg (ChainNoise.pairExpectation ℓ β u n) ?_
  refine funext fun p => Finset.prod_congr rfl fun y _ => ?_; unfold eventIndicator
  split_ifs <;> norm_num
end YangMills.Construction.HullsInEveryVolume.UnitNormBound

noncomputable section
open MeasureTheory
namespace YangMills.Construction.HullsInEveryVolume
open TorusFields TorusLumps RenormalizationStepParameters StepReturn ChainNoise HullTrees ChessboardGrids WeightedResponses
variable {ℓ : StepParameters}
attribute [local instance] chainNoiseLaw_isProbability
private lemma box_mono {n : ℕ} [NeZero n] (z : TorusSite n) {a b : ℕ} (h : a ≤ b) : box z a ⊆ box z b :=
  fun _ hx => mem_box_iff.mpr ((mem_box_iff.mp hx).trans h)
theorem separatedUnitsBound (hch : ChessboardGrids.chessboardEstimateStatement) (hre : HullTrees.unitIndicatorLocal)
    (hfa : HullTrees.separatedUnitsRareStatement) (hCop : ChainNoise.translatedCopiesBoundStatement)
    (hT : unitTranslationStatement) (hnc : ChainNoise.noiseRepresentationStatement)
    (hbo : ResponseInTheExpansion.chainMeasurabilityStatement) : HullTrees.separatedUnitsBoundStatement := by
  obtain ⟨CE, hfa⟩ := hfa
  refine HullTrees.EventuallyInParameters.mono_above (HullTrees.EventuallyInParameters.inter (HullTrees.EventuallyInParameters.inter
    (HullTrees.EventuallyInParameters.inter hre ChessboardGrids.offsetSeparationStatement_holds) (HullTrees.EventuallyInParameters.inter hfa hT)) hnc) fun Tb hD => ?_
  have hc := unitDecayRate_pos hD
  obtain ⟨Y, -, hY⟩ := exists_threshold_affine_log_range_le (unitDecayRate Tb)
    (|CE Tb| * (80 * (Tb.side : ℝ)) ^ 4) hc (by positivity)
  refine ⟨max Y 1, fun y hy Kr hfit _ _ hP => ?_⟩
  obtain ⟨⟨⟨hreach, hsix⟩, hfar, hmove⟩, hnoise⟩ := hP; obtain ⟨hyY, hy1⟩ := max_le_iff.mp hy
  intro g β K m T u n _ hat S hS
  have hx : y ≤ stageCoupling T u := (hat.chain.reads_flow.onFamily u hat.le).le_coupling
  have hx1 : 1 ≤ stageCoupling T u := hy1.trans hx
  have hx0 : 0 < stageCoupling T u := by linarith
  have hr16 : 2 ^ 16 ≤ stageRange T u :=
    hfit.range_ge.trans (WilsonExpansion.clusterRange_mono (zero_le_one.trans hy1) hx)
  -- The volume term is paid once for both a dense grid of copies and a small torus.
  have dense (A : Finset (TorusSite n)) (hne : A.Nonempty) (hsep : HullTrees.Separated (30 * stageRange T u) A)
      (hv : (n : ℝ) ^ 4 ≤ A.card * (80 * (Tb.side : ℝ) * (stageRange T u : ℝ)) ^ 4) :
      (markedSampleLaw T β u n).real {w | ∀ z ∈ A, HullTrees.IsUnit T u n w z} ≤
        Real.exp (-(unitDecayRate Tb * stageCoupling T u * A.card / 2)) := by
    refine (hfar g β K m T u n hat A hne (fun a ha b hb hab => le_trans (by omega) (hsep a ha b hb hab))).trans ?_
    exact UnitNormBound.unitCostBound (unitDecayRate Tb) (stageCoupling T u) (Real.log (stageCoupling T u))
      (CE Tb) Tb.side (stageRange T u) n A.card hne.card_pos (Real.log_nonneg hx1) hv (hY _ (hyY.trans hx))
  have hbo' := hbo.2.2 (Tb.stepParameters y) hfit hfit.depth_lt T hat.chain.cutoff_bottom hat.chain.marks β
  have hP1 : IsProbabilityMeasure (markedSampleLaw T β u n) := (hbo' u n).1
  have hP0 : IsProbabilityMeasure (wilsonLaw β (fineSide (Tb.stepParameters y).side u n)) :=
    (hbo' 0 (fineSide (Tb.stepParameters y).side u n)).1
  obtain ⟨⟨rule, hrule⟩, hlaw⟩ := hnoise g β K m T hat.chain
  obtain ⟨hchain, hlaw'⟩ := hlaw rule hrule u n hat; have hlocal := hreach g β K m T u n hat rule hrule hchain
  have hL16 : 2 ^ 16 ≤ Tb.side := hfit.L_ge; have hL1 : 1 < Tb.side := by omega
  have h40 : 1 < 40 * stageRange T u := by omega
  have hpr := (separatedUnitRate_pos hD).le
  by_cases hgrid : 2 * leastPowerAbove (Tb.stepParameters y).side (40 * stageRange T u) ≤ n
  · obtain ⟨G, I, hside, hIS, hcard, cf, hcf, hne⟩ := hsix g β K m T u n hat hgrid S hS
    obtain ⟨hm2, hn1, -, -, -⟩ := hat.dimensions hD
    have hβ : 0 < β := zero_lt_one.trans_le (hy1.trans (hat.chain.floor_le 0 (Nat.zero_le _)))
    have hIG := isGrid_of_leastPower G hL1 h40 hside hn1 hgrid
    have hlow : 40 * stageRange T u ≤ G.side := hside.symm ▸ Nat.le_pow_clog hL1 _
    have hhigh : G.side ≤ Tb.side * (40 * stageRange T u) := hside.symm ▸ leastPowerAbove_le _ _ hL1 h40
    have hmono : {w | ∀ z ∈ S, HullTrees.IsUnit T u n w z} ⊆ {w | ∀ z ∈ I, HullTrees.IsUnit T u n w z} :=
      fun w hw z hz => hw z (hIS hz)
    let ℓ := Tb.stepParameters y; let f := unitIndicator rule T u n
    have hin (z) (hz : z ∈ I) : IsCellObservable ℓ G u n (cf z) (f z) :=
      (hlocal z).2 G (cf z) ((box_mono z (by omega)).trans (hcf z hz).2)
    have hnorm (z) (hz : z ∈ I) : (G.atDepth ℓ.side u).chessboardNormAt β (fineSide ℓ.side u n)
      (cf z) (noiseExpectation ℓ u n (f z)) ≤ Real.exp (-(unitDecayRate Tb * stageCoupling T u / 32)) := by
      obtain ⟨A, hneA, hvol, happ, hle⟩ := UnitNormBound.chessboardNorm_pow_le_separated hCop T rule hn1
          (HullTrees.IsUnit T u n) G hIG z (hin z hz) (fun z' => (hlocal z').1)
          (hmove g β K m T u n hat rule hrule) hP0 hchain hlaw'
      have hn4 : (n : ℝ) ^ 4 ≤ A.card * (80 * (Tb.side : ℝ) * (HullTrees.stageRange T u : ℝ)) ^ 4 := by
        have hs : (G.side : ℝ) ≤ (Tb.side : ℝ) * (40 * (HullTrees.stageRange T u : ℝ)) := by exact_mod_cast hhigh
        rw [hvol]
        calc _ ≤ 16 * (A.card : ℝ) * ((Tb.side : ℝ) * (40 * (stageRange T u : ℝ))) ^ 4 := by gcongr
          _ = _ := by ring
      have hb := dense A hneA (fun a ha b hb hab => le_trans (by omega) (happ a ha b hb hab)) hn4
      refine le_of_pow_le_pow_left₀ (n := 16 * A.card) (by positivity) (Real.exp_pos _).le (hle.trans (hb.trans_eq ?_))
      rw [← Real.exp_nat_mul]; congr 1
      push_cast; ring
    have hinj : Set.InjOn cf ↑I := by
      exact @fun z hz z' hz' e => Decidable.byContradiction fun h => hne z hz z' hz' h e
    have hbound : (markedSampleLaw T β u n).real {w | ∀ z ∈ I, HullTrees.IsUnit T u n w z} ≤
        Real.exp (-(unitDecayRate Tb * stageCoupling T u / 32 * (I.card : ℝ))) := by
      rw [UnitNormBound.measureReal_events_eq_integral T β u n rule hchain hlaw' (HullTrees.IsUnit T u n) I
        (fun z => (hlocal z).1)]
      refine (separateCellsExpectation_atGrid ℓ β u n G hfit.L_odd hch hfit.L_ge hβ
        (M := m + (K - u)) (by omega) hn1 hIG I cf f
        (fun z hz => (hcf z hz).1) hinj hin).trans ?_
      refine (Finset.prod_le_prod₀ (fun z hz => ?_) hnorm).trans_eq ?_
      · exact Real.rpow_nonneg (integral_nonneg fun W => Finset.prod_nonneg fun c _ =>
          integral_nonneg fun U => (hin z hz).nonneg (_, U)) _
      · rw [← Real.exp_sum, Finset.sum_const, nsmul_eq_mul]; ring_nf
    refine (measureReal_mono hmono).trans (hbound.trans (Real.exp_le_exp.mpr ?_))
    have hcard' : (S.card : ℝ) ≤ 16 * (2 * (Tb.side : ℝ)) ^ 4 * (I.card : ℝ) := hcard
    have e : separatedUnitRate Tb * stageCoupling T u * (16 * (2 * (Tb.side : ℝ)) ^ 4 * (I.card : ℝ)) =
        unitDecayRate Tb * stageCoupling T u / 32 * (I.card : ℝ) := by
      unfold separatedUnitRate; field_simp; ring
    suffices h7 : separatedUnitRate Tb * stageCoupling T u * (S.card : ℝ) ≤
        unitDecayRate Tb * stageCoupling T u / 32 * (I.card : ℝ) by linarith
    · rw [← e]; exact mul_le_mul_of_nonneg_left hcard' (mul_nonneg hpr hx0.le)
  · have hgrid' : n < 2 * leastPowerAbove Tb.side (40 * stageRange T u) := not_le.mp hgrid
    have hlp := leastPowerAbove_le Tb.side (40 * stageRange T u) hL1 h40
    have e80 : 80 * Tb.side * stageRange T u = 2 * (Tb.side * (40 * stageRange T u)) := by ring
    have hn80 : n ≤ 80 * Tb.side * stageRange T u := by omega
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [Finset.card_empty, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero]; exact measureReal_le_one
    have hv : (n : ℝ) ^ 4 ≤ S.card * (80 * (Tb.side : ℝ) * (stageRange T u : ℝ)) ^ 4 := by
      have ha : (1 : ℝ) ≤ S.card := by exact_mod_cast hne.card_pos
      have hd : (n : ℝ) ≤ 80 * (Tb.side : ℝ) * (stageRange T u : ℝ) := by exact_mod_cast hn80
      refine (pow_le_pow_left₀ (Nat.cast_nonneg n) hd 4).trans ?_; exact le_mul_of_one_le_left (by positivity) ha
    refine (dense S hne hS hv).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hL : (1 : ℝ) ≤ Tb.side := by exact_mod_cast hL1.le
    have hrate : separatedUnitRate Tb ≤ unitDecayRate Tb / 2 := by
      refine div_le_div_of_nonneg_left hc.le (by norm_num) ?_; linarith [one_le_pow₀ hL (n := 4)]
    rw [show unitDecayRate Tb * stageCoupling T u * S.card / 2 =
      unitDecayRate Tb / 2 * stageCoupling T u * S.card by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrate hx0.le) (Nat.cast_nonneg _)
end YangMills.Construction.HullsInEveryVolume
end
