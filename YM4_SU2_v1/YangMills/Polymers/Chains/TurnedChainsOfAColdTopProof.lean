import YangMills.Polymers.Chains.ChartCoordinatesOfACriticalChainProof
open scoped Quaternion Matrix.Norms.L2Operator
open Filter Topology
namespace YangMills.Construction
open BlockAverages.AgreeingPairs (realFamilyChart)
namespace ColdTopTwistedChains
open BlockAverages GaugeMap Analytic CoordinateSeminorms
  YangMills.Construction.BlockAverages.ChartCoordinates
  YangMills.Construction.BlockAverages.ComplexChartCoordinates SpanVariations ComplexFamilies
open TwistedTops
variable {F : BlockFrame}
structure PairData (a θ del Ct cT CT Ca c C C₀ r r' s : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) {k : ℕ}
    (b : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (Wf : (Fin k → ℂ) → ComplexChainChart F) : Prop where
  side_odd : Odd F.blockSide
  del_pos : 0 < del
  Ct_pos : 0 < Ct
  Ca_pos : 0 < Ca
  C_pos : 0 < C
  C₀_pos : 0 < C₀
  s_pos : 0 < s
  r_pos : 0 < r
  r'_pos : 0 < r'
  r'_le_r : r' ≤ r
  r_le_c : r ≤ c
  taylor : ActionTaylorBounds a θ del Ct cT CT s S V
  twisted : TwistedTotalBounds a θ del Ca c C s S V b X
  family : IsComplexCriticalFamily a θ del C₀ r r' S V b X Wf
variable {a θ del Ct cT CT Ca c C C₀ r r' s : ℝ} {S : Finset F.Cell} {V : F.GaugeField F.top} {k : ℕ}
  {b : Fin k → F.Site F.top × Fin 4} {X : Fin k → imaginaryQuaternions} {Wf : (Fin k → ℂ) → ComplexChainChart F}
theorem sum_norm_ofRealVec (ζ : Fin k → ℝ) : ∑ l, ‖ofRealVec ζ l‖ = ∑ l, |ζ l| := by
  simp [SpanVariations.ofRealVec, Complex.norm_real]
theorem realPartChart_isCriticalAlong (h : PairData a θ del Ct cT CT Ca c C C₀ r r' s S V b X Wf)
    {ζ : Fin k → ℝ} (hζ : ∑ l, |ζ l| < r') (A : ChainChart F)
    (hA : InGaugeSlice S V (referenceFieldChain S V 0) A.fine) :
    IsStationaryAlong a S (referenceFieldChain S V) (rotatedField (bondSpread b X ζ) V) (realFamilyChart Wf ζ) A := by
  have hζ' : ∑ l, ‖ofRealVec ζ l‖ < r' := by rwa [sum_norm_ofRealVec]
  have h1 : supWeightedNorm S del (referenceFieldChain S V) (realFamilyChart Wf ζ) ≤ r :=
    (le_add_of_nonneg_right (supWeightedNorm_nonneg _ _ _ _)).trans (h.family.small (ofRealVec ζ) hζ')
  have hr := hasDerivAt_chartAction_of_complexFirstVariation h.twisted ζ
    (hζ.le.trans (h.r'_le_r.trans h.r_le_c)) (realFamilyChart Wf ζ) A (h1.trans h.r_le_c)
  have he : realChart (realFamilyChart Wf ζ) = Wf (ofRealVec ζ) := by
    change (⟨(Wf (ofRealVec ζ)).re, zeroChart F⟩ : ComplexChainChart F) = _
    rw [← show (Wf (ofRealVec ζ)).im = zeroChart F from h.family.real ζ hζ]
  have hc := hr.1
  have hz := h.family.critical (ofRealVec ζ) hζ' A hA
  rw [he] at hc; unfold ofRealVec at hc hz
  rw [hz] at hc; simpa [IsStationaryAlong] using hc
/-- The bound at the zero chart and weighted stability already control the entire
solution with a constant independent of the block side. -/
theorem weightedNorm_realPartChart_le (h : PairData a θ del Ct cT CT Ca c C C₀ r r' s S V b X Wf) {ζ : Fin k → ℝ}
    (hζ : ∑ l, |ζ l| < r') (p : F.Site 0) (y : F.Cell) (θ' : ℝ) (hθ' : θ' = θ ∨ θ' = 0) :
    BlockAverages.weightedNorm S (referenceFieldChain S V) (realFamilyChart Wf ζ) (decayWeights F del θ' p y) ≤
      C₀ * (Ct + Ca) * (s + ∑ l, |ζ l|) := by
  let R := referenceFieldChain S V
  let Z := realChart (zeroChart F); let W := Wf (ofRealVec ζ)
  have hCt := h.Ct_pos; have hCa := h.Ca_pos
  have hC₀ := h.C₀_pos; have hs := h.s_pos
  have hz : ∑ l, ‖ofRealVec ζ l‖ < r' := by rwa [sum_norm_ofRealVec]
  have hZ : complexSupWeightedNorm S del R Z = 0 := by
    simp only [Z, complexSupWeightedNorm_realChart, supWeightedNorm_zeroChart]
  have hZs : InGaugeSlice S V (R 0) (zeroChart F).fine := fun x _ => CoordinateSeminorms.gaugeMap_zero S V (R 0) x
  have hsl := h.family.mem_slice _ hz
  have hb := h.family.stable (fun x => -del * (cellSupDist x y : ℝ)) θ' p (hθ'.elim Or.inl fun e => Or.inr (Or.inl e))
    (abs_neg_mul_cellSupDist_sub_le del h.del_pos.le y) (ofRealVec ζ) W Z
    (Ct * s + Ca * ∑ l, ‖ofRealVec ζ l‖) hz (by positivity) hsl.1 hsl.2 hZs hZs
    (h.family.small _ hz) (hZ.le.trans h.r_pos.le) (fun A hA => by
      rw [show complexFirstVariation a S R W (complexTwistedTop b X (ofRealVec ζ) V) A = 0 from
        h.family.critical _ hz A hA, zero_sub, norm_neg]
      exact ComplexCriticalFamilies.norm_complexFirstVariation_zero_le h.taylor h.twisted
        (h.r_pos.le.trans h.r_le_c) _ (hz.le.trans (h.r'_le_r.trans h.r_le_c)) A p y θ' hθ')
  rw [show complexChartSub W Z = W from complexChartSub_zero W] at hb
  have hn := CoordinateSeminorms.weightedNorm_nonneg S R W.im (decayWeights F del θ' p y)
  refine (le_add_of_nonneg_right hn).trans (hb.trans ?_); rw [sum_norm_ofRealVec, mul_assoc C₀]
  have hσ : 0 ≤ ∑ l, |ζ l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hCt.le hσ, mul_nonneg hCa.le hs.le]) (by positivity)
noncomputable def mixedDecayConstant (del C C₀ r' : ℝ) (m : ℕ) : ℝ :=
  C₀ * (C * r' * Real.exp (3 * del)) * Real.exp (3 * del) * (((m : ℝ) + 1) / r') ^ m
theorem localNorm_chartMixedDeriv_le (h : PairData a θ del Ct cT CT Ca c C C₀ r r' s S V b X Wf)
    (hMix : CauchyMixedDerivativeDifferenceProperty) {m : ℕ} (e : Fin m ↪ Fin k) (z : F.Cell) (hm : 1 ≤ m) :
    localNorm S (referenceFieldChain S V) (chartMixedDeriv (realFamilyChart Wf) e) (oneSiteWeights F) z ≤
      mixedDecayConstant del C C₀ r' m * Real.exp (-del * bondListDistance z (b ∘ e)) := by
  have hdel := h.del_pos
  have hC := h.C_pos; have hr' := h.r'_pos
  obtain ⟨ℓ, hℓ1, hℓ2⟩ := exists_linear_chartValues_le_localNorm (S := S) (referenceFieldChain S V)
    (constOneWeights F) (fun _ _ => zero_le_one) z (chartMixedDeriv (realFamilyChart Wf) e)
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨l₀, -, hl₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun l : Fin m => cellSupDist z ((b ∘ e) l).1)
  set i := e l₀ with hi; set y₀ := (b i).1 with hy₀
  have hD : bondListDistance z (b ∘ e) = cellSupDist z y₀ := hl₀
  set φ : F.Cell → ℝ := fun y => del * (cellSupDist y y₀ : ℝ) with hφ
  set g : (Fin k → ℂ) → ℂ := fun ζ => (ℓ (chartValues S (Wf ζ).re) : ℂ) +
    Complex.I * (ℓ (chartValues S (Wf ζ).im) : ℂ) with hg
  set M := Real.exp (3 * del - del * (cellSupDist z y₀ : ℝ)) * (C₀ * (C * r' * Real.exp (3 * del))) with hM
  have hb : ∀ ζ : Fin k → ℂ, ∑ l, ‖ζ l‖ < r' → ‖g ζ - g (Function.update ζ i 0)‖ ≤ M := fun ζ hζ => by
    set ζ' := Function.update ζ i 0 with hζ'
    have hζ'r : ∑ l, ‖ζ' l‖ < r' := by
      refine lt_of_le_of_lt (Finset.sum_le_sum fun l _ => ?_) hζ
      rcases (open Classical in Decidable.em (l = i)) with rfl | hl
      · simp [hζ']
      · simp [hζ', hl]
    have hi_le : ‖ζ i‖ ≤ r' := by
      refine (Finset.single_le_sum (f := fun l => ‖ζ l‖) (fun l _ => norm_nonneg _) (Finset.mem_univ i)).trans hζ.le
    have hstable := h.family.stable φ 0 0 (Or.inr (Or.inl rfl))
      (fun y y' => abs_mul_cellSupDist_sub_le del hdel.le y₀ y y') ζ
      (Wf ζ) (Wf ζ') (C * r' * Real.exp (3 * del)) hζ (by positivity) (h.family.mem_slice ζ hζ).1 (h.family.mem_slice ζ hζ).2
      (h.family.mem_slice ζ' hζ'r).1 (h.family.mem_slice ζ' hζ'r).2 (h.family.small ζ hζ) (h.family.small ζ' hζ'r) (by
        intro A hA; have h1 := h.family.critical ζ hζ A hA
        have h3 := h.twisted.localTwist (Wf ζ') ζ ζ' i ((h.family.small ζ' hζ'r).trans h.r_le_c)
          (hζ.le.trans (h.r'_le_r.trans h.r_le_c)) (hζ'r.le.trans (h.r'_le_r.trans h.r_le_c)) (fun l' hl' => by
            simp [hζ', hl']) A
        rw [h.family.critical ζ' hζ'r A hA, sub_zero] at h3; rw [h1, zero_sub, norm_neg]
        rw [show ζ i - ζ' i = ζ i by simp [hζ']] at h3; refine h3.trans ?_
        have h4 := AgreeingPairs.localNorm_le_exp_mul_weighted (S := S) (-del) (referenceFieldChain S V) A y₀ y₀
        simp only [abs_neg, abs_of_nonneg hdel.le, BlockLines.cellSupDist_self, Nat.cast_zero, mul_zero,
          sub_zero, neg_mul] at h4
        rw [mul_assoc (C * r'), CoordinateCutoffs.invertedWeights_classWeight]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hi_le hC.le) h4 (localNorm_nonneg _ _ _ _ _) (by positivity))
    set D := complexChartSub (Wf ζ) (Wf ζ') with hDd
    have e1 : g ζ - g ζ' = ((ℓ (chartValues S D.re) : ℝ) : ℂ) + Complex.I * ((ℓ (chartValues S D.im) : ℝ) : ℂ) := by
      simp only [hDd, complexChartSub, chartValues_chartMove, map_add, map_smul, smul_eq_mul, hg]
      push_cast; ring
    rw [e1]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have bound (A : ChainChart F) := (hℓ2 A).trans
      (AgreeingPairs.localNorm_le_exp_mul_weighted (S := S) del (referenceFieldChain S V) A y₀ z)
    rw [hM]; refine le_trans ?_ (mul_le_mul_of_nonneg_left hstable (Real.exp_pos _).le)
    simpa only [hDd, hφ, abs_of_nonneg hdel.le, complexWeightedNorm, mul_add] using add_le_add (bound D.re) (bound D.im)
  have hcont : Continuous fun x : Fin k → ℝ => ∑ l, |x l| := by fun_prop
  have hev : ∀ᶠ x : Fin k → ℝ in 𝓝 0, ∑ l, |x l| < r' :=
    hcont.continuousAt.eventually_lt continuousAt_const (by simpa using h.r'_pos)
  have hmix := hMix k m (fun l => e l) l₀ g (fun ζ => ℓ (chartValues S (realFamilyChart Wf ζ))) r' M hr'
    (fun ζ hζ => h.family.analytic ζ hζ ℓ)
    (Filter.Eventually.mono hev fun x hx => by
      have e : chartValues S (Wf fun l => (x l : ℂ)).im = 0 := by rw [h.family.real x hx]; rfl
      simp only [g, realFamilyChart, e, map_zero, Complex.ofReal_zero, mul_zero, add_zero]
      rfl)
    hb
  rw [← BlockAverages.AgreeingPairs.linear_chartValues_chartMixedDeriv h.family h.r'_pos e ℓ, hℓ1] at hmix
  have hnear : localNorm S (referenceFieldChain S V) (chartMixedDeriv (realFamilyChart Wf) e) (oneSiteWeights F) z ≤
      M * (((m : ℝ) + 1) / r') ^ m := (le_abs_self _).trans hmix
  refine hnear.trans (le_of_eq ?_); rw [hD, hM]; unfold mixedDecayConstant
  suffices e4 : Real.exp (3 * del - del * (cellSupDist z y₀ : ℝ)) =
      Real.exp (3 * del) * Real.exp (-del * (cellSupDist z y₀ : ℝ)) from e4.symm ▸ (by ring)
  rw [← Real.exp_add]; congr 1; ring
private theorem at_zero {j : ℕ} {b₀ : Fin j → F.Site F.top × Fin 4} {X₀ : Fin j → imaginaryQuaternions}
    {W₀ : (Fin j → ℂ) → ComplexChainChart F} (h : PairData a θ del Ct cT CT Ca c C C₀ r r' s S V b X Wf)
    (h₀ : PairData a θ del Ct cT CT Ca c C C₀ r r' s S V b₀ X₀ W₀) :
    ChartEqOnBonds S (realFamilyChart Wf 0) (realFamilyChart W₀ 0) := by
  have hz : ∑ l : Fin k, ‖(0 : Fin k → ℂ) l‖ < r' := by simpa using h.r'_pos
  have hz₀ : ∑ l : Fin j, ‖(0 : Fin j → ℂ) l‖ < r' := by simpa using h.r'_pos
  have hsl := h.family.mem_slice 0 hz
  have hsl₀ := h₀.family.mem_slice 0 hz₀
  have hd := h.family.stable (fun _ => 0) 0 0 (Or.inr (Or.inl rfl))
    (fun _ _ => by rw [sub_self, abs_zero]; exact mul_nonneg h.del_pos.le (Nat.cast_nonneg _))
    0 (Wf 0) (W₀ 0) 0 hz le_rfl hsl.1 hsl.2 hsl₀.1 hsl₀.2 (h.family.small _ hz) (h₀.family.small _ hz₀)
    (fun A hA => by
      have e := h₀.family.critical _ hz₀ A hA; rw [complexTwistedTop_zero] at e
      rw [h.family.critical _ hz A hA, complexTwistedTop_zero, e]
      simp)
  rw [mul_zero, CoordinateSeminorms.classWeight_zero] at hd
  have hn : BlockAverages.weightedNorm S (referenceFieldChain S V)
      (chartMove (Wf 0).re (W₀ 0).re (-1)) (oneSiteWeights F) = 0 :=
    le_antisymm ((le_add_of_nonneg_right (CoordinateSeminorms.weightedNorm_nonneg _ _ _ _)).trans hd)
      (CoordinateSeminorms.weightedNorm_nonneg _ _ _ _)
  have hh := chartEq_zero_of_weightedNorm_eq_zero S h.side_odd _ _ _ (fun _ _ => one_pos) hn
  have e {n : ℕ} : ofRealVec (0 : Fin n → ℝ) = 0 := funext fun i => by simp [ofRealVec]
  simp only [realFamilyChart, e]; refine ⟨fun y hy => ?_, fun l hl y hy => ?_⟩
  · simpa only [chartMove, zeroChart, BlockAverages.AgreeingPairs.neg_one_smul_imag, ← sub_eq_add_neg, sub_eq_zero] using hh.1 y hy
  · simpa only [chartMove, zeroChart, BlockAverages.AgreeingPairs.neg_one_smul_imag, ← sub_eq_add_neg, sub_eq_zero] using hh.2 l hl y hy
end ColdTopTwistedChains
open ColdTopTwistedChains BlockAverages GaugeMap Analytic CoordinateSeminorms TwistedTops SpanVariations ComplexFamilies in
theorem ColdTopTwistedChains.coldTopTwistedChainsStatement_holds (hC0 : complexCriticalFamiliesStatement)
    (hAny : sliceCriticalImpliesCriticalStatement) (hLB : twistedTopLocalBoundsStatement)
    (hMix : CauchyMixedDerivativeDifferenceProperty) : coldTopTwistedChainsStatement := by
  intro a θ del Ca₄ ha hθ hθ8 hdel hdel8 hCa₄ hEl
  obtain ⟨Ca, Ct, C₀, hCa, hCt, hC₀, L₂, hC0'⟩ := hC0 a θ del Ca₄ ha hθ hθ8 hdel hdel8 hCa₄ hEl
  obtain ⟨L₅, hAny'⟩ := hAny a del θ ha hdel hdel8 hθ
  have hCa' : 0 < C₀ * (Ct + Ca) := by positivity
  obtain ⟨L₆, hLB'⟩ := hLB θ del (C₀ * (Ct + Ca)) hdel hdel8 hCa'
  refine ⟨C₀ * (Ct + Ca), hCa', max L₂ (max L₅ L₆), fun L hL hLge => ?_⟩
  obtain ⟨hL2, hL56⟩ := max_le_iff.mp hLge; obtain ⟨hL5, hL6⟩ := max_le_iff.mp hL56
  obtain ⟨c₀, cB, cT, C, CT, hc₀, hC, hCT, hFam⟩ := hC0' L hL hL2
  obtain ⟨c₄, hc₄, hAnyL⟩ := hAny' L hL hL5
  let r := c₀; have hr : 0 < r := hc₀
  obtain ⟨r', s₀, hr'0, hr'r, hs₀, hrB, hFamL⟩ := hFam r hr le_rfl
  obtain ⟨sB, C₂, hsB, hC₂, hLBL⟩ := hLB' L hL hL6
  let s₂ := min sB (c₄ / (C₀ * (Ct + Ca))); have h2B : s₂ ≤ sB := min_le_left _ _
  have h2c : C₀ * (Ct + Ca) * s₂ ≤ c₄ := (le_div_iff₀' hCa').mp (min_le_right _ _)
  refine ⟨min (min s₀ (s₂ / 2)) c₄, C₂, mixedDecayConstant del C C₀ r',
    lt_min (lt_min hs₀ (by positivity)) hc₄, hC₂, fun m => by unfold mixedDecayConstant; positivity, ?_⟩
  intro F m S hFL hamb hm hreg s V hs hsle hcold; have hLF : Odd F.blockSide := hFL ▸ hL
  obtain ⟨⟨hs₀', hs₂'⟩, hs4⟩ := (le_min_iff.mp hsle).imp le_min_iff.mp id
  obtain ⟨hTp, hFamilies⟩ := hFamL F m S hFL hamb hm hreg s V hs hs₀' hcold
  have hAnyP := hAnyL F m S hFL hamb hm hreg s V
  have hsize {t : ℝ} (ht : t ≤ s₂) : C₀ * (Ct + Ca) * t ≤ c₄ := (mul_le_mul_of_nonneg_left ht hCa'.le).trans h2c
  have hlt : s < s₂ := by linarith only [hs₂', hs]
  have hctx (k : ℕ) (b : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X) :
      ∃ Wf, PairData a θ del Ct cT CT Ca cB C C₀ r r' s S V b X Wf := by
    obtain ⟨hBp, Wf, hfam⟩ := hFamilies k b X hX
    exact ⟨Wf, {
      side_odd := hLF, del_pos := hdel, Ct_pos := hCt, Ca_pos := hCa, C_pos := hC, C₀_pos := hC₀,
      s_pos := hs, r_pos := hr, r'_pos := hr'0, r'_le_r := hr'r,
      r_le_c := hrB, taylor := hTp, twisted := hBp, family := hfam }⟩
  obtain ⟨W₀, h₀⟩ := hctx 0 Fin.elim0 Fin.elim0 (fun l => l.elim0)
  have hz0 : ∑ l : Fin 0, |(0 : Fin 0 → ℝ) l| < r' := by simpa using hr'0
  have hsl₀ : InGaugeSlice S V (referenceFieldChain S V 0) (realFamilyChart W₀ 0).fine :=
    (h₀.family.mem_slice _ (by rw [sum_norm_ofRealVec]; exact hz0)).1
  have hw₀ : WeightedChartBound S (referenceFieldChain S V) (realFamilyChart W₀ 0) del θ (C₀ * (Ct + Ca) * s) :=
    fun p y t ht => by simpa using weightedNorm_realPartChart_le h₀ hz0 p y t ht
  have hcrit₀ (A : ChainChart F) (hA : InGaugeSlice S V (referenceFieldChain S V 0) A.fine) :
      IsStationaryAlong a S (referenceFieldChain S V) V (realFamilyChart W₀ 0) A := by
    have := realPartChart_isCriticalAlong h₀ hz0 A hA
    rwa [_root_.YangMills.Construction.BlockAverages.AgreeingPairs.rotatedField_zero] at this
  have hslice : IsSliceCriticalPoint a θ del (C₀ * (Ct + Ca)) s S V (realFamilyChart W₀ 0) :=
    {
      mem_slice := hsl₀
      critical := hAnyP V hs hs4 hcold _ (fun p y t ht => (hw₀ p y t ht).trans (hsize hlt.le)) hcrit₀
      weighted := hw₀ }
  refine ⟨realFamilyChart W₀ 0, hslice, ?_, fun k b X _ hX => ?_⟩
  · have hzero := hLBL F m S hFL hamb hm hreg s V (fun _ _ => 0) hs (hlt.le.trans h2B) hcold
      (fun _ _ => by simpa using hs.le) (realFamilyChart W₀ 0)
    rw [BlockAverages.AnalyticCellShares.rotatedField_zero] at hzero; exact hzero hslice.weighted
  · obtain ⟨Wf, h⟩ := hctx k b X hX; refine ⟨realFamilyChart Wf, ?_⟩
    have hcont : Continuous fun x : Fin k → ℝ => ∑ l, |x l| := by fun_prop
    have hev : ∀ᶠ x : Fin k → ℝ in 𝓝 0, ∑ l, |x l| < r' :=
      hcont.continuousAt.eventually_lt continuousAt_const (by simpa using h.r'_pos)
    have han := BlockAverages.AgreeingPairs.analyticAt_realFamilyValues h.family h.r'_pos
    have hc := analyticAt_pi_iff.1 (analyticAt_snd.comp han)
    exact {
      eq_zero := at_zero h h₀
      analytic_fine := fun x hx => (analyticAt_pi_iff.1 (analyticAt_fst.comp han)) ⟨x, hx⟩
      analytic_coarse := fun j hj x hx => by
        exact (analyticAt_pi_iff.1 (hc ⟨j, F.lt_depth_iff.2 (by omega)⟩)) ⟨x, hx⟩
      mem_gaugeSlice := hev.mono fun ζ hζ => (h.family.mem_slice (ofRealVec ζ) (by rwa [sum_norm_ofRealVec])).1
      isCritical := fun σ hσ => by
        have hcsum : Continuous fun ζ : Fin k → ℝ => s + ∑ l, |ζ l| := continuous_const.add hcont
        have below : ∀ᶠ ζ : Fin k → ℝ in 𝓝 0, s + ∑ l, |ζ l| < min σ s₂ :=
          hcsum.continuousAt.eventually_lt continuousAt_const (by simpa using lt_min hσ hlt)
        filter_upwards [hev, below] with ζ hζ hlim
        let s' := s + ∑ l, |ζ l|
        have hss : s ≤ s' := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        have hs' : 0 < s' := hs.trans_le hss
        have hcold' : IsCold S F.top s' V := fun p hp => (hcold p hp).trans_le hss
        have hb (y i) : ‖bondSpread b X ζ y i‖ ≤ s' :=
          (norm_sum_matching_smul_le b hX ζ (y, i)).trans (le_add_of_nonneg_left hs.le)
        have hw := weightedNorm_realPartChart_le h hζ
        have hs'le : s' ≤ s₂ := hlim.le.trans (min_le_right _ _)
        have hd := hAnyP (rotatedField (bondSpread b X ζ) V) hs hs4 hcold _
          (fun p y t ht => (hw p y t ht).trans (hsize hs'le)) (realPartChart_isCriticalAlong h hζ)
        have hlb := hLBL F m S hFL hamb hm hreg s' V (bondSpread b X ζ) hs' (hs'le.trans h2B) hcold' hb _ hw
        exact ⟨s', hs', hlim.le.trans (min_le_left _ _), hcold', hb, hd, hw, hlb⟩
      mixedDeriv_decay := fun m e z hm => localNorm_chartMixedDeriv_le h hMix e z hm }
end YangMills.Construction
