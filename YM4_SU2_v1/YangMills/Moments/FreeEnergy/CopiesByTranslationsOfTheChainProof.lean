import YangMills.Moments.FreeEnergy.ReachOfAUnit
import YangMills.Moments.FreeEnergy.EvenTranslatesBoundACopyProof
open scoped unitInterval Classical
open MeasureTheory
namespace YangMills.Construction.ChainNoise
attribute [local instance] chainNoiseLaw_isProbability
open ChessboardGrids TorusFields TorusLumps WeightedResponses
-- Cells
private noncomputable def shiftPreimage {n : ℕ} [NeZero n] (h : Fin 4 → ℤ) (Q : Finset (TorusSite n)) : Finset (TorusSite n) :=
  Q.image fun x => x + siteOfInt h
private theorem noiseAgreeAbove_noiseTranslate (ℓ : StepParameters) : ∀ (u n : ℕ) [NeZero n]
    (Q : Finset (TorusSite n)) (h : Fin 4 → ℤ)
    (U U' : ChainNoise ℓ u n), NoiseAgreeAbove ℓ u n (shiftPreimage h Q) U U' →
      NoiseAgreeAbove ℓ u n Q (noiseTranslate ℓ u n h U) (noiseTranslate ℓ u n h U')
  | 0, _, _, _, _, _, _, _ => trivial
  | u + 1, n, _, Q, h, U, U', e => by
    have hb (b : TorusSite (n * ℓ.side)) (hb : parentBlock ℓ.side b ∈ Q) :
        parentBlock ℓ.side (b + siteOfInt fun i => (ℓ.side : ℤ) * h i) ∈ shiftPreimage h Q := by
      rw [ClusterExpansionOfAStep.TranslationInvariance.parentBlock_add_scale]
      exact Finset.mem_image_of_mem _ hb
    have hsub : shiftPreimage (fun i => (ℓ.side : ℤ) * h i) (sitesInBlocks ℓ.side Q) ⊆
      sitesInBlocks ℓ.side (shiftPreimage h Q) := Finset.image_subset_iff.mpr fun b hq =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb b (Finset.mem_filter.mp hq).2⟩
    exact ⟨noiseAgreeAbove_noiseTranslate ℓ u (n * ℓ.side) _ _ _ _ (noiseAgreeAbove_anti ℓ u (n * ℓ.side) hsub _ _ e.1),
      fun y hy => e.2.1 _ (Finset.mem_image_of_mem _ hy),
      fun c hc => e.2.2.1 (c.1 + siteOfInt h, c.2) (Finset.mem_image_of_mem _ hc),
      fun b hb' => e.2.2.2 (b.1 + siteOfInt (fun i => (ℓ.side : ℤ) * h i), b.2) (hb _ hb')⟩

private theorem separated_even_shifts {n D : ℕ} [NeZero n] (g : MirrorGrid) (hs : 0 < g.side)
    (hD : n = 2 * g.side * D) (z : TorusSite n) :
    let site (e : Fin 4 → ℕ) := z + siteOfInt fun i => 2 * (g.side : ℤ) * (e i : ℤ)
    ∀ e ∈ g.evenTranslations n, ∀ e' ∈ g.evenTranslations n, e ≠ e' → 2 * g.side ≤ supDist (site e) (site e') := by
  intro site e he e' he' hne
  refine evenTranslations_separated hD hs g rfl site ?_ e e' he he' hne
  intro a b i; simp only [site, Pi.add_apply, siteOfInt]
  push_cast; ring
private theorem shiftPreimage_disjoint {n : ℕ} [NeZero n] (g : MirrorGrid) (hs : 0 < g.side) (hn : 2 * g.side ∣ n)
    (c : Fin 4 → ℕ) {e e' : Fin 4 → ℕ} (he : e ∈ g.evenTranslations n) (he' : e' ∈ g.evenTranslations n)
    (hne : e ≠ e') : Disjoint (shiftPreimage (fun i => 2 * (g.side : ℤ) * (e i : ℤ)) (g.cellSites n c))
      (shiftPreimage (fun i => 2 * (g.side : ℤ) * (e' i : ℤ)) (g.cellSites n c)) := by
  refine Finset.disjoint_left.mpr fun y hy hy' => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hy'; obtain ⟨D, hD⟩ := hn
  -- If the translates intersect, their two preimages in a single cell
  -- are themselves even translates of a common origin.
  let d (a : Fin 4 → ℕ) : TorusSite n := siteOfInt fun i => 2 * (g.side : ℤ) * (a i : ℤ)
  have hfar := separated_even_shifts g hs hD (u - d e') e' he' e he hne.symm
  change v + d e' = u + d e at hvu
  change 2 * g.side ≤ supDist (u - d e' + d e') (u - d e' + d e) at hfar
  rw [sub_add_cancel, sub_add_eq_add_sub, ← hvu, add_sub_cancel_right] at hfar
  have := cellSites_supDist_lt_side hs hu hv; omega
section Main
variable (ℓ : StepParameters)
theorem measurable_pairTranslate (u n : ℕ) [NeZero n] (h : Fin 4 → ℤ) : Measurable (pairTranslate ℓ u n h) :=
  ((measurable_fieldTranslate _).comp measurable_fst).prodMk
    ((measurePreserving_noiseTranslate ℓ u n h).measurable.comp measurable_snd)
private theorem integral_pow_sixteen_le {u n : ℕ} [NeZero n] (f : ChainNoise ℓ u n → ℝ) (hf : Measurable f)
    (h0 : ∀ U, 0 ≤ f U) {C : ℝ} (hC : ∀ U, |f U| ≤ C) :
    (∫ U, f U ∂(chainNoiseLaw ℓ u n)) ^ 16 ≤ ∫ U, f U ^ 16 ∂(chainNoiseLaw ℓ u n) := by
  have hf16 : MemLp f (16 : ℕ) (chainNoiseLaw ℓ u n) :=
    MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  exact (convexOn_pow 16).map_integral_le (g := fun x : ℝ => x ^ 16) (continuous_pow 16).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall h0) (hf16.integrable (by norm_num))
    (by simpa only [Function.comp_def, fun U => Real.norm_of_nonneg (h0 U)] using hf16.integrable_norm_pow')
private theorem prod_translates_le_noiseExpectation {u n : ℕ} [NeZero n] (g : MirrorGrid) (hs : 0 < g.side)
    (hn : 2 * g.side ∣ n) {c₀ : Fin 4 → ℕ}
    {Φ : TorusField (fineSide ℓ.side u n) × ChainNoise ℓ u n → ℝ} (hΦ : IsCellObservable ℓ g u n c₀ Φ)
    (W : TorusField (fineSide ℓ.side u n)) : ∏ e ∈ g.evenTranslations n, noiseExpectation ℓ u n Φ
        (TorusFields.translate (siteOfInt fun i => (ℓ.side : ℤ) ^ u * (2 * (g.side : ℤ) * (e i : ℤ))) W) ^ 16 ≤
      noiseExpectation ℓ u n (fun p => ∏ e ∈ g.evenTranslations n,
        Φ (pairTranslate ℓ u n (fun i => 2 * (g.side : ℤ) * (e i : ℤ)) p) ^ 16) W := by
  obtain ⟨C, hC⟩ := hΦ.bounded
  let w : (Fin 4 → ℕ) → Fin 4 → ℤ := fun e i => 2 * (g.side : ℤ) * (e i : ℤ)
  let f : (Fin 4 → ℕ) → ChainNoise ℓ u n → ℝ := fun e U => Φ (pairTranslate ℓ u n (w e) (W, U)) ^ 16
  have hfm (e) : Measurable (f e) :=
    (hΦ.measurable.comp ((measurable_pairTranslate ℓ u n (w e)).comp measurable_prodMk_left)).pow_const 16
  have hprod : noiseExpectation ℓ u n (fun p => ∏ e ∈ g.evenTranslations n, Φ (pairTranslate ℓ u n (w e) p) ^ 16) W =
      ∏ e ∈ g.evenTranslations n, ∫ U, f e U ∂(chainNoiseLaw ℓ u n) :=
    integral_prod_of_disjoint_noise_regions ℓ (g.evenTranslations n) (fun e => shiftPreimage (w e) (g.cellSites n c₀))
      (fun e he e' he' hne => shiftPreimage_disjoint g hs hn c₀ he he' hne) f (fun e _ => hfm e)
      (fun e _ ξ ξ' h => by
        have h1 := noiseAgreeAbove_noiseTranslate ℓ u n (g.cellSites n c₀) (w e) ξ ξ' h
        have h2 := hΦ.depends (pairTranslate ℓ u n (w e) (W, ξ)).1 (pairTranslate ℓ u n (w e) (W, ξ)).1 _ _
          (fun _ _ _ => rfl) h1
        exact congrArg (· ^ 16) h2)
  refine le_of_le_of_eq ?_ hprod.symm
  refine Finset.prod_le_prod₀ (fun e _ => pow_nonneg ?_ 16) fun e _ => ?_
  · exact integral_nonneg fun U => hΦ.nonneg _
  set V := TorusFields.translate (siteOfInt fun i => (ℓ.side : ℤ) ^ u * w e i) W with hV
  have hm : Measurable fun U => Φ (V, U) := hΦ.measurable.comp measurable_prodMk_left
  have a1 := integral_pow_sixteen_le ℓ (fun U => Φ (V, U)) hm (fun U => hΦ.nonneg _) (fun U => hC _)
  suffices a2 : ∫ U, Φ (V, U) ^ 16 ∂(chainNoiseLaw ℓ u n) = ∫ U, f e U ∂(chainNoiseLaw ℓ u n) from a1.trans a2.le
  · have mp := measurePreserving_noiseTranslate ℓ u n (w e)
    conv_lhs => rw [← mp.map_eq]
    rw [integral_map mp.measurable.aemeasurable (hm.pow_const 16).aestronglyMeasurable]; rfl
end Main
theorem translatedCopiesBound_of_evenTranslatesBound (hE : evenTranslatesBoundStatement) :
    translatedCopiesBoundStatement := by
  intro ℓ β u n _ g hs hn c₀ Φ hΦ; have hLp : 0 < ℓ.side ^ u := pow_pos (NeZero.pos _) _
  have hSide : 0 < ((g.atDepth ℓ.side u).recentre c₀).side := Nat.mul_pos hs hLp
  have hDiv : 2 * ((g.atDepth ℓ.side u).recentre c₀).side ∣ fineSide ℓ.side u n := by
    change 2 * (g.side * ℓ.side ^ u) ∣ fineSide ℓ.side u n
    rw [fineSide_eq, ← Nat.mul_assoc]; exact Nat.mul_dvd_mul_right hn _
  obtain ⟨C, hC⟩ := hΦ.bounded
  have key := hE _ β _ hSide hDiv _ (measurable_noiseExpectation ℓ hΦ.measurable)
    ⟨C, abs_noiseExpectation_le ℓ hC⟩ fun W => integral_nonneg fun U => hΦ.nonneg _
  have hGs : ((g.atDepth ℓ.side u).recentre c₀).side = g.side * ℓ.side ^ u := rfl
  have hdiv (l : ℕ) : fineSide ℓ.side u n / (l * ℓ.side ^ u) = n / l := by
    rw [fineSide_eq]; exact Nat.mul_div_mul_right _ _ hLp
  have hcard : (((g.atDepth ℓ.side u).recentre c₀).cellIndices (fineSide ℓ.side u n)).card = numCells n g.side := by
    simp only [MirrorGrid.cellIndices, hGs, hdiv, numCells, Fintype.card_piFinset, Finset.card_range,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hev : ((g.atDepth ℓ.side u).recentre c₀).evenTranslations (fineSide ℓ.side u n) = g.evenTranslations n := by
    simp only [MirrorGrid.evenTranslations, hGs, ← Nat.mul_assoc 2, hdiv]
  rw [hcard, hev] at key; refine key.trans ?_
  have := QuaternionWilson.wilsonLaw_isProbabilityMeasure (n := fineSide ℓ.side u n) β
  let Ψ : TorusField (fineSide ℓ.side u n) × ChainNoise ℓ u n → ℝ := fun p => ∏ e ∈ g.evenTranslations n,
    Φ (pairTranslate ℓ u n (fun i => 2 * (g.side : ℤ) * (e i : ℤ)) p) ^ 16
  have hΨm : Measurable Ψ := Finset.measurable_prod _ fun e _ =>
    (hΦ.measurable.comp (measurable_pairTranslate ℓ u n _)).pow_const 16
  have hΨb (p) : |Ψ p| ≤ ∏ _e ∈ g.evenTranslations n, C ^ 16 := by
    simp only [Ψ]; rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun e _ => abs_nonneg _) fun e _ => ?_
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC _) 16
  have hint : Integrable (noiseExpectation ℓ u n Ψ) (wilsonLaw β (fineSide ℓ.side u n)) :=
    Integrable.of_bound (measurable_noiseExpectation ℓ hΨm).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun W => abs_noiseExpectation_le ℓ hΨb W)
  have hw (e : Fin 4 → ℕ) : (fun i => 2 * (((g.atDepth ℓ.side u).recentre c₀).side : ℤ) * (e i : ℤ)) =
      fun i => (ℓ.side : ℤ) ^ u * (2 * (g.side : ℤ) * (e i : ℤ)) := funext fun i => by
    rw [hGs]; push_cast; ring
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun W => Finset.prod_nonneg fun e _ =>
    pow_nonneg (integral_nonneg fun U => hΦ.nonneg _) 16) hint (Filter.Eventually.of_forall fun W => ?_)
  have := prod_translates_le_noiseExpectation ℓ g hs hn hΦ W; simpa only [hw] using! this

/-- Even translates of a covariant score can be indexed by separated sites.
This applies both to local moments and to indicators of bad units. -/
theorem separated_copies (hCo : translatedCopiesBoundStatement)
    {ℓ : StepParameters} (β : ℝ) {u n M : ℕ} [NeZero n] {g : MirrorGrid}
    (hN : n = 2 * ℓ.side ^ M) (hg : IsGridOfTorus g ℓ.side M) (z : TorusSite n) {c : Fin 4 → ℕ}
    (Φ : TorusSite n → TorusField (fineSide ℓ.side u n) × ChainNoise ℓ u n → ℝ) (hf : IsCellObservable ℓ g u n c (Φ z))
    (hm : ∀ (w : Fin 4 → ℤ) p, Φ z (pairTranslate ℓ u n (fun i => (ℓ.side : ℤ) * w i) p) =
      Φ (z + siteOfInt fun i => (ℓ.side : ℤ) * w i) p) :
    ∃ A : Finset (TorusSite n), A.Nonempty ∧ (n : ℝ) ^ 4 = 16 * (A.card : ℝ) * (g.side : ℝ) ^ 4 ∧
      HullTrees.Separated (2 * g.side) A ∧ (g.atDepth ℓ.side u).chessboardNormAt β (fineSide ℓ.side u n) c
        (noiseExpectation ℓ u n (Φ z)) ^ (16 * A.card) ≤ pairExpectation ℓ β u n fun p => ∏ y ∈ A, Φ y p ^ 16 := by
  obtain ⟨p, hp, hpM, hs'⟩ := hg
  let q := ℓ.side ^ (M - p)
  have hq : 0 < q := pow_pos (NeZero.pos _) _
  have hn : n = 2 * g.side * q := by unfold q; rw [hN, hs', mul_assoc, ← pow_add, Nat.add_sub_cancel' hpM]
  have hs : 0 < g.side := hs'.symm ▸ pow_pos (NeZero.pos _) _
  have hd : ℓ.side ∣ g.side := hs'.symm ▸ dvd_pow_self _ (by omega : p ≠ 0)
  let shift (e : Fin 4 → ℕ) := fun i => 2 * (g.side : ℤ) * (e i : ℤ)
  let site (e : Fin 4 → ℕ) : TorusSite n := z + siteOfInt (shift e)
  have hsep := separated_even_shifts g hs hn z
  have hinj := injOn_evenTranslations_of_sep hs hsep
  let A := (g.evenTranslations n).image site
  have hcard : A.card = q ^ 4 := by
    have hdiv : n / (2 * g.side) = q := by rw [hn]; exact Nat.mul_div_cancel_left _ (by omega)
    unfold A; rw [Finset.card_image_of_injOn hinj]
    simp [MirrorGrid.evenTranslations, Fintype.card_piFinset, hdiv]
  have hcount : numCells n g.side = 16 * A.card := by
    have hdiv : n / g.side = 2 * q := by
      rw [hn, show 2 * g.side * q = g.side * (2 * q) by ring]; exact Nat.mul_div_cancel_left _ hs
    rw [numCells, hdiv, hcard]; ring
  refine ⟨A, Finset.card_pos.mp (by rw [hcard]; positivity), ?_, ?_, ?_⟩
  · rw [hcard, hn]; push_cast; ring
  · intro a ha b hb hab; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hb; exact hsep e he e' he' fun h => hab (congrArg site h)
  · rw [← hcount]
    refine (hCo ℓ β u n g hs ⟨q, hn⟩ c _ hf).trans_eq (congrArg (pairExpectation ℓ β u n) (funext fun p => ?_))
    unfold A; rw [Finset.prod_image hinj]; refine Finset.prod_congr rfl fun e _ => ?_
    obtain ⟨d, hd⟩ := hd; let w (i : Fin 4) : ℤ := 2 * d * (e i : ℤ)
    have hw : shift e = fun i => (ℓ.side : ℤ) * w i := funext fun i => by
      simp only [shift, w, hd]; push_cast; ring
    change Φ z (pairTranslate ℓ u n (shift e) p) ^ 16 = Φ (z + siteOfInt (shift e)) p ^ 16; rw [hw, hm]
end YangMills.Construction.ChainNoise
