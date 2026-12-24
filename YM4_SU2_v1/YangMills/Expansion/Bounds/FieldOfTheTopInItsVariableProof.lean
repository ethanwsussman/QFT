import YangMills.Expansion.Bounds.BlockExpansionHasTheConditionsOfThirdOrderProof
noncomputable section
open scoped Quaternion Topology
open YangMills.Construction.BlockAverages hiding bondSpread
open YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.IteratedDerivative YangMills.Construction.Estimates
namespace YangMills.Construction.Interpolation
open ExponentConvexity (imaginaryCLM imaginaryCLM_apply)
namespace CoordsSmoothness
def imaginaryCoordsCLM : imaginaryQuaternions →L[ℝ] BondVector :=
  _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondImaginaryIsometry.symm.toLinearIsometry.toContinuousLinearMap
theorem imaginaryCoordsCLM_apply (w : imaginaryQuaternions) : imaginaryCoordsCLM w = _root_.YangMills.Construction.Interpolation.imaginaryCoords w := rfl
variable {k : ℕ}
-- Shift
def shiftedField (Th : imaginaryQuaternions → imaginaryQuaternions →L[ℝ] imaginaryQuaternions)
    (Ψ : (Fin k → ℝ) → imaginaryQuaternions) (X : imaginaryQuaternions) (p : BondVector × (Fin k → ℝ)) :
    imaginaryQuaternions := Th (Ψ p.2 + imaginaryCLM p.1) X
theorem shiftedField_contDiffAt {n : ℕ} {Th : imaginaryQuaternions → imaginaryQuaternions →L[ℝ] imaginaryQuaternions}
    {Ψ : (Fin k → ℝ) → imaginaryQuaternions} (X : imaginaryQuaternions) (hTh : ∀ w : imaginaryQuaternions,
    ‖w‖ < Real.pi → ContDiffAt ℝ (n : WithTop ℕ∞) Th w) (hΨ : ContDiffAt ℝ (n : WithTop ℕ∞) Ψ 0) (v : BondVector)
    (hv : ‖Ψ 0 + imaginaryCLM v‖ < Real.pi) : ContDiffAt ℝ (n : WithTop ℕ∞) (shiftedField Th Ψ X) (v, 0) := by
  have h1 : ContDiffAt ℝ (n : WithTop ℕ∞) (fun p : BondVector × (Fin k → ℝ) => Ψ p.2 + imaginaryCLM p.1) (v, 0) :=
    (ContDiffAt.comp (g := Ψ) (f := Prod.snd) (v, 0) hΨ contDiffAt_snd).add
      (imaginaryCLM.contDiff.contDiffAt.comp _ contDiffAt_fst)
  exact (ContDiffAt.comp (g := Th) (f := fun p : BondVector × (Fin k → ℝ) => Ψ p.2 + imaginaryCLM p.1) (v, 0)
    (hTh _ hv) h1).clm_apply contDiffAt_const
theorem shiftedField_jets (hL : DerivAlongRulesHold)
    {Th : imaginaryQuaternions → imaginaryQuaternions →L[ℝ] imaginaryQuaternions}
    {Ψ : (Fin k → ℝ) → imaginaryQuaternions} (X : imaginaryQuaternions)
    (hTh : ∀ w : imaginaryQuaternions, ‖w‖ < Real.pi → ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) Th w)
    (hΨ : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) Ψ 0) (v₀ : BondVector) (hv : ‖Ψ 0 + imaginaryCLM v₀‖ < Real.pi)
    (hk : k ≤ 2) : ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞)
      (fun v => iteratedFDeriv ℝ k (fun τ : Fin k → ℝ => shiftedField Th Ψ X (v, τ)) 0 (fun l => Pi.single l 1)) v₀ ∧
    ∀ e : BondVector, fderiv ℝ (fun v => iteratedFDeriv ℝ k (fun τ : Fin k → ℝ => shiftedField Th Ψ X (v, τ)) 0
        (fun l => Pi.single l 1)) v₀ e =
      iteratedFDeriv ℝ k (fun τ : Fin k → ℝ => fderiv ℝ Th (Ψ τ + imaginaryCLM v₀) (imaginaryCLM e) X) 0
        (fun l => Pi.single l 1) := by
  have hp : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (shiftedField Th Ψ X) (v₀, 0) :=
    (shiftedField_contDiffAt X hTh hΨ v₀ hv).of_le (by exact_mod_cast (show k + 1 ≤ 3 by omega))
  refine ⟨contDiffAt_iteratedFDeriv_snd_slice hL (shiftedField Th Ψ X) v₀ 0 (fun l => Pi.single l 1)
    (by simpa [Nat.add_comm] using hp), fun e => ?_⟩
  rw [fderiv_iteratedFDeriv_snd_slice_comm hL (shiftedField Th Ψ X) v₀ 0 e (fun l => Pi.single l 1) hp]
  have hcΨ : ContinuousAt (fun τ => ‖Ψ τ + imaginaryCLM v₀‖) 0 := by
    have := hΨ.continuousAt; fun_prop
  have e1 : (fun τ : Fin k → ℝ => fderiv ℝ (fun v' => shiftedField Th Ψ X (v', τ)) v₀ e) =ᶠ[𝓝 0]
      fun τ => fderiv ℝ Th (Ψ τ + imaginaryCLM v₀) (imaginaryCLM e) X := by
    filter_upwards [hcΨ.eventually (gt_mem_nhds hv)] with τ hτ
    have hd : DifferentiableAt ℝ Th (Ψ τ + imaginaryCLM v₀) := (hTh _ hτ).differentiableAt (by simp)
    have hpt : HasFDerivAt (fun v' => Ψ τ + imaginaryCLM v') imaginaryCLM v₀ := imaginaryCLM.hasFDerivAt.const_add _
    have hA : HasFDerivAt (fun v' => Th (Ψ τ + imaginaryCLM v'))
        ((fderiv ℝ Th (Ψ τ + imaginaryCLM v₀)).comp imaginaryCLM) v₀ :=
      HasFDerivAt.comp (g := Th) (f := fun v' => Ψ τ + imaginaryCLM v') v₀ hd.hasFDerivAt hpt
    have h3 := hA.clm_apply (hasFDerivAt_const X v₀)
    change fderiv ℝ (fun v' => Th (Ψ τ + imaginaryCLM v') X) v₀ e = _; rw [h3.fderiv]; simp
  exact (Filter.EventuallyEq.iteratedFDeriv ℝ e1 k).self_of_nhds ▸ rfl
abbrev ShiftRule := imaginaryQuaternions → imaginaryQuaternions →L[ℝ] imaginaryQuaternions
private def shiftD (Th : ShiftRule) (e : BondVector) : ShiftRule := fun w => fderiv ℝ Th w (imaginaryCLM e)

private structure ShiftBounds (CT : ℝ) (n : ℕ) (Th : ShiftRule) : Prop where
  smooth : ∀ w, ‖w‖ < Real.pi → ContDiffAt ℝ n Th w
  bound : ∀ w j, ‖w‖ ≤ 1 → j ≤ n → ‖iteratedFDeriv ℝ j Th w‖ ≤ CT

private theorem ShiftBounds.direction {CT : ℝ} {n : ℕ} {Th : ShiftRule}
    (h : ShiftBounds CT (n+1) Th) {e : BondVector} (he : ‖e‖ = 1) : ShiftBounds CT n (shiftD Th e) := by
  have hd w hw := (h.smooth w hw).fderiv_right (m := n) (by simp)
  refine ⟨fun w hw => (hd w hw).clm_apply contDiffAt_const, fun w j hw hj => ?_⟩
  have hπ : ‖w‖ < Real.pi := lt_of_le_of_lt hw (by linarith [Real.pi_gt_three])
  refine (norm_iteratedFDeriv_clm_apply_const (c := imaginaryCLM e) (n := j) (hd w hπ) (by exact_mod_cast hj)).trans ?_
  rw [imaginaryCLM_apply, ExponentBoundSteps.norm_toImaginary, he, one_mul, norm_iteratedFDeriv_fderiv]
  exact h.bound w (j + 1) hw (by omega)

/-- Differentiating a translated jet in a field coordinate only changes the
translation rule. The same decay estimate therefore applies up to order two. -/
private def inCoords (Ψ : (Fin k → ℝ) → imaginaryQuaternions) (X A : imaginaryQuaternions)
    (G : ShiftRule) (v : BondVector) : BondVector :=
  imaginaryCoordsCLM (A + iteratedFDeriv ℝ k (fun τ => G (Ψ τ + imaginaryCLM v) X) 0 (fun i => Pi.single i 1))

private theorem inCoords_deriv (hL : DerivAlongRulesHold) {Ψ : (Fin k → ℝ) → imaginaryQuaternions}
    (hΨ : ContDiffAt ℝ (3 : ℕ) Ψ 0) (hk : k ≤ 2) {v : BondVector} (hv : ‖Ψ 0 + imaginaryCLM v‖ < Real.pi)
    (X A : imaginaryQuaternions) {Th : ShiftRule} (hs : ∀ w, ‖w‖ < Real.pi → ContDiffAt ℝ (3 : ℕ) Th w)
    (e : BondVector) : fderiv ℝ (inCoords Ψ X A Th) v e = inCoords Ψ X 0 (shiftD Th e) v := by
  obtain ⟨hj1, hj2⟩ := shiftedField_jets hL X hs hΨ v hv hk
  have hd := (hj1.differentiableAt (by simp)).hasFDerivAt
  exact (DFunLike.congr_fun ((imaginaryCoordsCLM.hasFDerivAt.comp v (hd.const_add A)).fderiv) e).trans (by
    simp only [ContinuousLinearMap.comp_apply, hj2 e, inCoords, zero_add, shiftD])
end CoordsSmoothness
open CoordsSmoothness in
theorem topVariationCoordsSmooth_of_bounds (hL : DerivAlongRulesHold) (hT : TranslatedDerivativeBound)
    : TopVariationCoordsSmooth := by
  classical
  obtain ⟨M, hM0, hM⟩ := hT; refine ⟨M, hM0, ?_⟩
  intro F s a ρA r CT m V Th K b c X v hper hr hK hCT hThs hThb hAn hdec hvb hX
  set f := interpolatedFrame s a ρA m b with hf; set z : F.Cell := enclosingCell b.1 with hz
  have hπ : ∀ w : imaginaryQuaternions, ‖w‖ ≤ 1 → ‖w‖ < Real.pi := fun w hw =>
    lt_of_le_of_lt hw (by linarith [Real.pi_gt_three])
  have hTh2 : ∀ w : imaginaryQuaternions, ‖w‖ ≤ 1 → ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) Th w := fun w hw =>
    (hThs w (hπ w hw)).of_le (by norm_num)
  have hThb2 : ∀ (w : imaginaryQuaternions) (j : ℕ), ‖w‖ ≤ 1 → j ≤ 2 → ‖iteratedFDeriv ℝ j Th w‖ ≤ CT :=
    fun w j hw hj => hThb w j hw (by omega)
  have hu : ‖f V + toImaginary v‖ ≤ 1 := by
    have := norm_add_le (f V) (toImaginary v)
    rw [ExponentBoundSteps.norm_toImaginary] at this; linarith
  have hK1 := hK 1; have hK2 := hK 2
  have hK3 := hK 3; have hKs : 0 ≤ K 1 + K 2 + K 3 := by positivity
  have hB0 : 0 ≤ M * (K 1 + K 2 + K 3) := mul_nonneg hM0 hKs
  have hC0 : 0 ≤ CT * (1 + K 1 + K 1 ^ 2 + K 2) := by positivity
  let Y := crossingVector b c X
  have coords (V' : F.GaugeField F.top) (v' : BondVector) : topVariationCoords Th s a ρA m c X b V' v' =
        imaginaryCoords (bondDeriv f V' (fun _ : Fin 1 => c) (fun _ => X) + Th (f V' + imaginaryCLM v') Y) := by
    by_cases h : IsCrossingBond b ∧ (enclosingCell b.1, b.2) = c
    · simp only [topVariationCoords, topVariationField, Y, crossingVector, if_pos h]; rfl
    · simp only [topVariationCoords, topVariationField, Y, crossingVector, if_neg h, map_zero]; rfl
  intro k c' X' hk hX'
  · set Ψ : (Fin k → ℝ) → imaginaryQuaternions := fun τ => f (leftTranslate (bondSpread c' X' τ) V) with hΨd
    have hΨ4 : ContDiffAt ℝ (4 : ℕ) Ψ 0 := (hAn k c' X').contDiffAt
    have hΨ : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) Ψ 0 := (hAn k c' X').contDiffAt
    have hΨ0 : Ψ 0 = f V := by simp only [hΨd, TopVariation.leftTranslate_bondSpread_zero]
    set A : (Fin k → ℝ) → imaginaryQuaternions := fun τ =>
      bondDeriv f (leftTranslate (bondSpread c' X' τ) V) (fun _ : Fin 1 => c) (fun _ => X) with hAd
    let L := bondListDistance z (Fin.cons c c' : Fin (k + 1) → F.Site F.top × Fin 4)
    let Ed := Real.exp (-(r * (L : ℝ))); have hE0 : 0 < Ed := Real.exp_pos _
    obtain ⟨hHs, hHb⟩ := hM F F.top k f V c X c' X' (fun i bs => K i * Real.exp (-(r * bondListDistance z bs)))
      ((K 1 + K 2 + K 3) * Ed) hk hper hX hX' (mul_nonneg hKs hE0.le) (fun q bs Xs => (hAn q bs Xs).contDiffAt)
      (fun i bs Xs h1 _ hXs => hdec i bs Xs h1 hXs) (fun i bs h1 h3' hall => by
        have hLb : L ≤ bondListDistance z bs := Finset.sup_le fun l _ => by
          obtain ⟨m', hm⟩ := hall l
          exact hm.symm ▸ Finset.le_sup (f := fun l => cellSupDist z (bs l).1) (Finset.mem_univ m')
        have hLb' : (L : ℝ) ≤ bondListDistance z bs := by exact_mod_cast hLb
        have hex : Real.exp (-(r * (bondListDistance z bs : ℝ))) ≤ Real.exp (-(r * (L : ℝ))) :=
          Real.exp_le_exp.2 (by nlinarith)
        have hKi : K i ≤ K 1 + K 2 + K 3 := by interval_cases i <;> linarith only [hK1, hK2, hK3]
        exact mul_le_mul hKi hex (Real.exp_pos _).le hKs)
    have hAk : ContDiffAt ℝ (k : WithTop ℕ∞) A 0 := hHs
    have shifted (G : imaginaryQuaternions → imaginaryQuaternions →L[ℝ] imaginaryQuaternions)
        (hs : ∀ w : imaginaryQuaternions, ‖w‖ ≤ 1 → ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) G w)
        (hb : ∀ (w : imaginaryQuaternions) (j : ℕ), ‖w‖ ≤ 1 → j ≤ 2 → ‖iteratedFDeriv ℝ j G w‖ ≤ CT) :
        ‖iteratedFDeriv ℝ k (fun τ => G (Ψ τ + imaginaryCLM v) Y) 0 (fun l => Pi.single l 1)‖ ≤
          CT * (1 + K 1 + K 1 ^ 2 + K 2) * Ed := by
      by_cases hcr : IsCrossingBond b ∧ (enclosingCell b.1, b.2) = c
      · have hSb := TopVariationFieldDecay.shifted_term_bound f V z c' X' (toImaginary v) X hk hr hK hCT hs hb hΨ hdec hu hX hX'
        have hLL : (L : ℝ) ≤ bondListDistance z c' := by
          suffices L ≤ bondListDistance z c' by exact_mod_cast this
          · refine Finset.sup_le fun l _ => ?_; refine Fin.cases ?_ (fun i => ?_) l
            · simp [(show c.1 = z from by rw [← hcr.2]), cellSupDist]
            · have h := Finset.le_sup (f := fun l => cellSupDist z (c' l).1) (Finset.mem_univ i)
              simpa [bondListDistance] using h
        have hex : Real.exp (-(r * (bondListDistance z c' : ℝ))) ≤ Real.exp (-(r * (L : ℝ))) :=
          Real.exp_le_exp.2 (by nlinarith)
        simpa only [Y, crossingVector, if_pos hcr] using! hSb.trans (mul_le_mul_of_nonneg_left hex hC0)
      · simpa [Y, crossingVector, hcr] using mul_nonneg hC0 hE0.le
    let A₀ := iteratedFDeriv ℝ k A 0 (fun l => Pi.single l 1)
    let J (v' : BondVector) := iteratedFDeriv ℝ k (fun τ : Fin k → ℝ => shiftedField Th Ψ Y (v', τ))
      0 (fun l => Pi.single l 1)
    have hA₀ : ‖A₀‖ ≤ M * ((K 1 + K 2 + K 3) * Ed) := hHb
    have hJ : ‖J v‖ ≤ CT * (1 + K 1 + K 1 ^ 2 + K 2) * Ed := shifted Th hTh2 hThb2
    have hpi (v' : BondVector) (hv' : ‖Ψ 0 + imaginaryCLM v'‖ < Real.pi) : ContDiffAt ℝ (k : WithTop ℕ∞)
        (fun τ : Fin k → ℝ => shiftedField Th Ψ Y (v', τ)) 0 := by
      have h1 := shiftedField_contDiffAt Y hThs hΨ4 v' hv'
      exact (ContDiffAt.comp (g := shiftedField Th Ψ Y)
        (f := fun τ : Fin k → ℝ => ((v', τ) : BondVector × (Fin k → ℝ)))
        (0 : Fin k → ℝ) h1 (contDiff_const.prodMk contDiff_id).contDiffAt).of_le
        (by exact_mod_cast (show k ≤ 4 by omega))
    have hv0 : ‖Ψ 0 + imaginaryCLM v‖ < Real.pi := hΨ0.symm ▸ hπ _ hu
    -- Slices
    have e1 (v' : BondVector) : (fun τ : Fin k → ℝ =>
        topVariationCoords Th s a ρA m c X b (leftTranslate (bondSpread c' X' τ) V) v') =
        imaginaryCoordsCLM ∘ (fun τ => A τ + shiftedField Th Ψ Y (v', τ)) :=
      funext fun τ => coords _ v'
    have evJ : (fun v' => bondDeriv (fun V' => topVariationCoords Th s a ρA m c X b V' v') V c' X') =ᶠ[𝓝 v]
        fun v' => imaginaryCoordsCLM (A₀ + J v') := by
      have hnear := (show ContinuousAt (fun v' => ‖Ψ 0 + imaginaryCLM v'‖) v by fun_prop).eventually (gt_mem_nhds hv0)
      filter_upwards [hnear] with v' hv'
      change iteratedFDeriv ℝ k (fun τ : Fin k → ℝ =>
        topVariationCoords Th s a ρA m c X b (leftTranslate (bondSpread c' X' τ) V) v') 0
        (fun l => Pi.single l 1) = imaginaryCoords (A₀ + J v')
      rw [e1, imaginaryCoordsCLM.iteratedFDeriv_comp_left (hAk.add (hpi v' hv')) (i := k) le_rfl,
        fun_iteratedFDeriv_add_apply hAk (hpi v' hv')]
      rfl
    have hJ2 : ContDiffAt ℝ 2 J v :=
      contDiffAt_iteratedFDeriv_snd_slice hL (shiftedField Th Ψ Y) v 0 (fun l => Pi.single l 1)
        ((shiftedField_contDiffAt Y hThs hΨ4 v hv0).of_le (by exact_mod_cast (show 2+k ≤ 4 by omega)))
    have hsJ : ContDiffAt ℝ 2 (fun v' => imaginaryCoordsCLM (A₀ + J v')) v :=
      imaginaryCoordsCLM.contDiff.contDiffAt.comp v (contDiffAt_const.add hJ2)
    let B := variationFieldConstant M CT K * Ed
    have hb : CT * (1 + K 1 + K 1 ^ 2 + K 2) * Ed ≤ B :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by nlinarith only [hB0])) hE0.le
    have hB := (mul_nonneg hC0 hE0.le).trans hb
    have hshift {n : ℕ} (G : ShiftRule) (h : ShiftBounds CT n G) (hn : 2 ≤ n) : ‖inCoords Ψ Y 0 G v‖ ≤ B := by
      rw [inCoords, zero_add, imaginaryCoordsCLM_apply, BlockExpansionThirdOrder.norm_imaginaryCoords]
      exact (shifted G (fun w hw => (h.smooth w (hπ w hw)).of_le (by exact_mod_cast hn))
        (fun w i hw hi => h.bound w i hw (hi.trans hn))).trans hb
    have h4 : ShiftBounds CT 4 Th := ⟨hThs, hThb⟩
    have hd (e : BondVector) :
        (fun u => fderiv ℝ (fun v' => bondDeriv (fun V' =>
          topVariationCoords Th s a ρA m c X b V' v') V c' X') u e) =ᶠ[𝓝 v]
            inCoords Ψ Y 0 (shiftD Th e) := by
      have hnear := (show ContinuousAt (fun v' => ‖Ψ 0 + imaginaryCLM v'‖) v by fun_prop).eventually (gt_mem_nhds hv0)
      filter_upwards [hnear, evJ.eventuallyEq_nhds] with u hu' he
      rw [he.fderiv_eq]; exact inCoords_deriv hL hΨ hk hu' Y A₀ (fun w hw => (hThs w hw).of_le (by norm_num)) e
    refine ⟨?_, hsJ.congr_of_eventuallyEq evJ, ?_, ?_, @fun e he => ?_⟩
    · rw [e1]; exact imaginaryCoordsCLM.contDiff.contDiffAt.comp (0 : Fin k → ℝ) (hAk.add (hpi v hv0))
    · have heq := evJ.self_of_nhds; dsimp only at heq
      rw [heq, imaginaryCoordsCLM_apply, BlockExpansionThirdOrder.norm_imaginaryCoords]
      refine (norm_add_le _ _).trans ((add_le_add hA₀ hJ).trans ?_)
      unfold variationFieldConstant; nlinarith only [mul_nonneg hB0 hE0.le]
    · refine ContinuousLinearMap.opNorm_le_of_unit_norm hB fun e he => ?_
      exact (congrArg norm (hd e).eq_of_nhds).trans_le (hshift _ (h4.direction he) (by decide))
    · rw [(hd e).fderiv_eq]; refine ContinuousLinearMap.opNorm_le_of_unit_norm hB fun u hu => ?_
      have h3 := h4.direction he
      rw [inCoords_deriv hL hΨ hk hv0 Y 0 h3.smooth]; exact hshift _ (h3.direction hu) le_rfl
end YangMills.Construction.Interpolation
end
