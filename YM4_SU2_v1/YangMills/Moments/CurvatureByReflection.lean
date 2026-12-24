import YangMills.Flow.HotPlaquettesAtFarPlacesAreRare
import YangMills.Moments.FreeEnergy.UnitsInSeparatePlacesProof
import YangMills.Moments.FreeEnergy.MomentOfTheLocalHullProof
open MeasureTheory
namespace YangMills.Construction.ResponseInTheExpansion
open TorusFields TorusLumps RenormalizationStepParameters WeightedResponses ChainNoise ChessboardGrids
  HullsInEveryVolume HullsInEveryVolume.UnitNormBound
variable {ℓ : StepParameters}
private theorem topField_translate (rule : NoiseRule ℓ) (T : StageTower ℓ) (hr : rule.IsAdmissible T) :
    ∀ (s n : ℕ) [NeZero n] (v : Fin 4 → ℤ) (W : TorusField (fineSide ℓ.side s n)) (U : ChainNoise ℓ s n),
      topField ℓ s n (rule.chain T s n
        (TorusFields.translate (siteOfInt fun i => (ℓ.side : ℤ) ^ s * v i) W) (noiseTranslate ℓ s n v U)) =
      TorusFields.translate (siteOfInt v) (topField ℓ s n (rule.chain T s n W U)) := fun s => by
  induction s with
  | zero => intro n _ v W U; simp only [pow_zero, one_mul]; rfl
  | succ s ih =>
    intro n _ v W U; simp only [pow_succ, mul_assoc]
    let v' := fun i => (ℓ.side : ℤ) * v i
    change (rule.stepOutcome T s n (topField ℓ s (n * ℓ.side) (rule.chain T s (n * ℓ.side)
        (TorusFields.translate (siteOfInt fun i => (ℓ.side : ℤ) ^ s * v' i) W)
        (noiseTranslate ℓ s (n * ℓ.side) v' U.1))) _).2.1 = _
    erw [ih (n * ℓ.side) v' W U.1]
    exact MomentLaw.ChainTranslation.stepOutcome_field_translate rule T hr s n v _ U.2

/-- A translated plaquette is determined by a fixed cell, independently of renormalisation depth. -/
private theorem singlePlaquette_copies (hCh : chessboardEstimateStatement) (hCop : translatedCopiesBoundStatement)
    (hDraw : ruleDrawsChainStatement) (hRule : existsNoiseRuleStatement) (hfit : ℓ.Admissible)
    (T : StageTower ℓ) (hcut : ColdStepAtMirrorFrames.IsCutoff (ℓ.threshold / 64) T.base.barrierFn)
    (hm : T.MarksMeasurable) {β : ℝ} (hβ : 0 < β) {u n M : ℕ} [NeZero n] (hM : 2 ≤ M) (hnM : n = 2 * ℓ.side ^ M)
    (hw : IsProbabilityMeasure (wilsonLaw β (fineSide ℓ.side u n)))
    (hk : IsProbabilityMeasure (markedSampleLaw T β u n)) (z : TorusSite n) (i j : Fin 4) (t : ℝ) :
    ∃ A : Finset (TorusSite n), A.Nonempty ∧ HullTrees.Separated (2 ^ 16) A ∧
      (n : ℝ)^4 = 16 * (A.card : ℝ) * (ℓ.side : ℝ)^4 ∧
      (markedSampleLaw T β u n).real {w | t < curvature (topField ℓ u n w) z i j ^ 2} ^ (16 * A.card) ≤
        (markedSampleLaw T β u n).real {w | ∀ z' ∈ A, t < curvature (topField ℓ u n w) z' i j ^ 2} := by
  classical
  have hL := hfit.L_ge
  have hs : 2 * ℓ.side ≤ n := hnM.symm ▸ Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
  have hd : ℓ.side ∣ n := hnM.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  obtain ⟨rule, hr⟩ := hRule ℓ hfit T
  obtain ⟨hchain, hmap⟩ := hDraw ℓ hfit T rule β hcut hm hr u n hd (by omega)
  have := chainNoiseLaw_isProbability ℓ u n
  let G : MirrorGrid := ⟨ℓ.side, fun b => ((z b).val : ℤ) - 9 - 1⟩
  let E := fun w (a : TorusSite n) => t < curvature (topField ℓ u n w) a i j ^ 2
  let Φ := eventIndicator rule T u n E
  have hset (a) : MeasurableSet {w | E w a} :=
    measurableSet_lt measurable_const (((continuous_curvature _ _ _).measurable.comp
      (MarkedSample.measurable_topField ℓ u n)).pow_const 2)
  have hb (a) : Measurable (Φ a) := Measurable.ite (hchain (hset a)) measurable_const measurable_const
  have hloc : IsCellObservable ℓ G u n 0 (Φ z) := by
    refine ⟨hb _, ⟨1, fun p => ?_⟩, fun p => ?_, ?_⟩
    · unfold Φ eventIndicator; split_ifs <;> norm_num
    · unfold Φ eventIndicator; split_ifs <;> norm_num
    intro W W' U U' hW hU; let P := (plaquetteVertices z i j).toFinset
    have hsub : thickening 5 P ⊆ G.cellSites n 0 := by
      refine Finset.Subset.trans (@fun a ha => ?_) (box_subset_cellSites z 9 ℓ.side (by omega) (by omega))
      obtain ⟨x, hx, hd⟩ := (mem_thickening _ _ _).mp ha
      have hz := supDist_le_four_of_mem_plaquetteVertices (z, i, j) (List.mem_toFinset.mp hx)
        (show z ∈ plaquetteVertices z i j by simp [plaquetteVertices])
      exact (mem_thickening _ _ _).mpr ⟨z, Finset.mem_singleton_self _,
        (supDist_triangle a x z).trans (Nat.add_le_add hd hz)⟩
    have h := topField_depends rule T hr (by omega) u n P _ W W' U U' hsub hW hU
    have he := holonomy_eq_on_vertices (P := fun x => x ∈ P) (fun x b => h (x, b))
      (x := z) (μ := i) (ν := j) (fun x hx => List.mem_toFinset.mpr hx)
    simp only [Φ, eventIndicator, E, curvature, he]
  have hmove (a : TorusSite n) (w : Fin 4 → ℤ) (p) : Φ a (pairTranslate ℓ u n (fun b => (ℓ.side : ℤ) * w b) p) =
        Φ (a + siteOfInt fun b => (ℓ.side : ℤ) * w b) p := by
    simp only [Φ, eventIndicator, E, pairTranslate, topField_translate rule T hr, curvature_translate]
  have hc : 0 ∈ G.cellIndices n := by
    exact Fintype.mem_piFinset.mpr fun b => Finset.mem_range.mpr
      (Nat.div_pos (show G.side ≤ n by dsimp [G]; omega) (NeZero.pos _))
  have hg : IsGridOfTorus G ℓ.side M := ⟨1, le_rfl, by omega, (pow_one _).symm⟩
  obtain ⟨A, hne, hvol, happ, hle⟩ :=
    chessboardNorm_pow_le_separated hCop T rule hnM E G hg z hloc hset hmove hw hchain hmap
  refine ⟨A, hne, fun a ha b hb hne => Nat.le_trans (show 2 ^ 16 ≤ 2 * G.side by dsimp [G]; omega)
    (happ a ha b hb hne), hvol, ?_⟩
  have hmean := pairExpectation_le_norm hCh hfit.L_odd hL (M := M) (u := u) (by omega) hβ hnM hg hc hloc
  refine le_trans (pow_le_pow_left₀ (measureReal_nonneg) (le_trans (le_of_eq ?_) hmean) _) hle
  change (markedSampleLaw T β u n).real {w | E w z} = _
  simpa only [Finset.mem_singleton, forall_eq, Finset.prod_singleton, pairExpectation, noiseExpectation] using
    measureReal_events_eq_integral T β u n rule hchain hmap E {z} hset

open Filter
private theorem plaquettePower_threshold (q : ℕ) (c K t₀ : ℝ) (hK : 0 < K) (ht : 0 < t₀) (L : ℕ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      let a := -(1 / 2 : ℝ) + 2 / 10000
      1 ≤ x ∧ (x ^ a) ^ 2 ≤ t₀ ∧ ∀ y : ℝ, 1 ≤ y → x / 2 ≤ y → y ≤ 2 * x →
        c * (Real.log y + 1) * (16 * (L : ℝ) ^ 4) - K * y * (x ^ a) ^ 2 ≤ 16 * (Real.log x * ((q : ℝ) * a)) := by
  let a := -(1 / 2 : ℝ) + 2 / 10000
  let B := |c| * (16 * (L : ℝ)^4)
  have hε : 0 < 1 + a * 2 := by norm_num [a]
  have hl := ((isLittleO_log_rpow_atTop hε).const_mul_left (3 * B - 16 * ((q : ℝ) * a))).bound (half_pos hK)
  have hr := (tendsto_rpow_neg_atTop (show 0 < -(a * 2) by norm_num [a])).eventually_lt_const ht
  refine eventually_atTop.mp ?_
  filter_upwards [hl, hr, eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (2 : ℝ)] with x hl ht hx hx'
  have hx0 : 0 < x := by linarith
  have hx1 := Real.log_le_log (Real.exp_pos _) hx; rw [Real.log_exp] at hx1
  have hs : (x ^ a)^2 = x ^ (a * 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  simp only [neg_neg] at ht; refine ⟨by linarith, hs.le.trans ht.le, fun y hy hyx hxy => ?_⟩
  have hu := Real.log_le_log (by linarith : 0 < y) hxy; rw [Real.log_mul (by norm_num) hx0.ne'] at hu
  have hlog : Real.log y + 1 ≤ 3 * Real.log x := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hb : c * (Real.log y + 1) * (16 * (L : ℝ) ^ 4) ≤ B * (3 * Real.log x) := by
    have h := mul_le_mul (le_abs_self c) hlog (by linarith [Real.log_nonneg hy]) (abs_nonneg c)
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 16 * (L : ℝ)^4)).trans_eq (by dsimp [B]; ring)
  have he : x ^ (1 + a * 2) = x * (x ^ a)^2 := by rw [hs, Real.rpow_add hx0, Real.rpow_one]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _), he] at hl
  have hc := (le_abs_self _).trans hl
  change _ - K * y * (x ^ a)^2 ≤ 16 * (Real.log x * ((q : ℝ) * a))
  refine (sub_le_sub hb (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyx hK.le) (sq_nonneg (x ^ a)))).trans ?_
  calc
    _ = 16 * (Real.log x * ((q : ℝ) * a)) +
        ((3 * B - 16 * ((q : ℝ) * a)) * Real.log x - K / 2 * (x * (x ^ a) ^ 2)) := by ring
    _ ≤ _ := add_le_of_nonpos_right (sub_nonpos.mpr hc)

theorem integrable_curvature_pow {Ω : Type} [MeasurableSpace Ω] {n : ℕ} [NeZero n] (P : Measure Ω) [IsFiniteMeasure P]
    {W : Ω → TorusField n} (hW : Measurable W) (z : TorusSite n) (i j : Fin 4) (q : ℕ) : Integrable
    (fun w => curvature (W w) z i j ^ q) P := (((continuous_curvature z i j).pow q).integrable_of_hasCompactSupport
    (μ := P.map W) (HasCompactSupport.of_compactSpace _)).comp_measurable hW

def finitePlaquetteAt (Tb : ParameterAssignment) (y : ℝ) : Prop :=
  ∀ q : ℕ, ∃ X : ℝ, ∀ (T : StageTower (Tb.stepParameters y)) (β x : ℝ) (u n M : ℕ) [NeZero n],
    IsTowerAtParameters Tb y T β u → T.MarksMeasurable →
    ColdStepAtMirrorFrames.IsCutoff ((Tb.stepParameters y).threshold / 64) T.base.barrierFn →
    0 < β → IsBlockTorusSide (Tb.stepParameters y) n → 2 ≤ M → n = 2 * Tb.side ^ M →
    IsProbabilityMeasure (wilsonLaw β (fineSide Tb.side u n)) → IsProbabilityMeasure (markedSampleLaw T β u n) →
    X ≤ x → x / 2 ≤ (couplingFlow (Tb.stepParameters y) β u).1 → (couplingFlow (Tb.stepParameters y) β u).1 ≤ 2 * x →
    ∀ (z : TorusSite n) (i j : Fin 4), i < j →
    (∫ w, curvature (topField (Tb.stepParameters y) u n w) z i j ^ q ∂(markedSampleLaw T β u n)) ≤
      ((|1| * 2) ^ q + 2 ^ q) * x ^ ((q : ℝ) * (-(1 / 2 : ℝ) + 2 / 10000))

theorem finitePlaquette (hRare : simultaneousHotPlaquettesRareStatement) (hCh : chessboardEstimateStatement)
    (hCop : translatedCopiesBoundStatement) (hDraw : ruleDrawsChainStatement)
    (hRule : existsNoiseRuleStatement) : HoldsOnParameterFamilies finitePlaquetteAt := by
  intro a ha; obtain ⟨L₀, r, hr, H⟩ := hRare a ha
  refine ⟨L₀, r, 0, hr, fun L ho hL Tb hTa hTL hD _ _ hrt _ => ?_⟩
  obtain ⟨y₀, HY⟩ := H L ho hL Tb hTa hTL hD hrt; refine ⟨max y₀ Tb.floorMin, fun y hy hR hW q => ?_⟩
  obtain ⟨hy₀, hyF⟩ := max_le_iff.mp hy; obtain ⟨c, t₀, X₀, ht₀, H⟩ := HY y hy₀ hR hW
  obtain ⟨X, hX⟩ := plaquettePower_threshold q c Tb.coercivity t₀ hD.cK_pos ht₀ Tb.side
  refine ⟨max X (2 * max X₀ 1), fun T β x u n M _ hT hm hcut hβ hs hM hnM hw hk hx hyx hxy z i j hij => ?_⟩
  let ρ := (couplingFlow (Tb.stepParameters y) β u).1
  have hρ : max X₀ 1 ≤ ρ := by dsimp [ρ]; linarith [(le_max_right _ _).trans hx]
  have he := hX x ((le_max_left _ _).trans hx); have hx0 : 0 < x := zero_lt_one.trans_le he.1
  let a := -(1 / 2 : ℝ) + 2 / 10000
  let r := x ^ a; let ℓ := Tb.stepParameters y
  let P := markedSampleLaw T β u n
  let F := fun w => curvature (topField ℓ u n w) z i j; let E := {w | r ^ 2 < F w ^ 2}
  have hF : Measurable F := (continuous_curvature _ _ _).measurable.comp (MarkedSample.measurable_topField ℓ u n)
  have hE : MeasurableSet E := measurableSet_lt measurable_const (hF.pow_const 2)
  have hr : 0 < r := Real.rpow_pos_of_pos hx0 _
  have htail : P.real E ≤ x ^ ((q : ℝ) * a) := by
    obtain ⟨A, hA, hsep, hn4, hpow⟩ := singlePlaquette_copies hCh hCop hDraw hRule (hD.fits y hyF)
      T hcut hm hβ hM hnM hw hk z i j (r ^ 2)
    have hs' := H T β u n hT hm ((le_max_left _ _).trans hρ) hs A hsep i j hij _ (sq_pos_of_pos hr) he.2.1
    have hnum := he.2.2 ρ ((le_max_right _ _).trans hρ) hyx hxy
    by_contra! hcon
    have hlt := pow_lt_pow_left₀ hcon (Real.rpow_nonneg hx0.le _) (show 16 * A.card ≠ 0 by positivity)
    apply (not_lt_of_ge ((hpow.trans hs').trans ?_)) hlt
    rw [Real.rpow_def_of_pos hx0, ← Real.exp_nat_mul, Real.exp_le_exp, hn4]; push_cast
    change c * (Real.log ρ + 1) * (16 * (A.card : ℝ) * (Tb.side : ℝ)^4) -
      Tb.coercivity * ρ * (x ^ a)^2 * (A.card : ℝ) ≤ _
    dsimp only [a]; linarith only [mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg (α := ℝ) A.card)]
  have hf0 (w) : 0 ≤ F w := norm_nonneg _
  have hf2 (w) : F w ≤ 2 := by
    have h := norm_sub_le ((TorusFields.holonomy (topField ℓ u n w) z i j : BlockAverages.UnitQuaternion) : Quaternion ℝ) 1
    rwa [BlockAverages.norm_coe_unitQuaternion, norm_one, one_add_one_eq_two] at h
  have hfi : Integrable (fun w => F w ^ q) P :=
    integrable_curvature_pow P (MarkedSample.measurable_topField ℓ u n) z i j q
  have hb := integral_mono hfi
    ((integrable_const (r ^ q)).add ((integrable_const ((2 : ℝ) ^ q)).indicator hE)) (fun w => by
      by_cases h : r^2 < F w ^ 2
      · rw [Pi.add_apply, Set.indicator_of_mem (show w ∈ E from h)]
        exact (pow_le_pow_left₀ (hf0 w) (hf2 w) _).trans (le_add_of_nonneg_left (by positivity))
      · rw [Pi.add_apply, Set.indicator_of_notMem (show w ∉ E from h), add_zero]
        exact pow_le_pow_left₀ (hf0 w) (le_of_sq_le_sq (le_of_not_gt h) (by positivity)) _)
  refine hb.trans ?_; simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hE), integral_const,
    integral_indicator hE, setIntegral_const, probReal_univ, one_smul, smul_eq_mul]
  have hrq : r ^ q = x ^ ((q : ℝ) * a) := by dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, mul_comm a]
  change _ ≤ _ * x ^ ((q : ℝ) * a); rw [hrq, add_mul, abs_one, one_mul]
  exact add_le_add (le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) (one_le_pow₀ (by norm_num)))
    ((mul_le_mul_of_nonneg_right htail (by positivity)).trans_eq (mul_comm _ _))

end YangMills.Construction.ResponseInTheExpansion
