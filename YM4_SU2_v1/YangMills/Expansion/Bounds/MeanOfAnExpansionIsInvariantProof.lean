import YangMills.Expansion.Bounds.KernelsOfTheGapAboveTheFrames
import YangMills.Response.Bounds.ExponentBetweenBoundsProof
import YangMills.Response.Bounds.MeanInTheLaw
noncomputable section
namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames MeasureTheory
abbrev Estimates.ExpansionMean.StepVars (F : BlockFrame) : Type := StepVariable (finiteCells F)

namespace Interpolation
open TorusComparison
variable {F : BlockFrame}
namespace RemainderInvariance
open Estimates.ExpansionMean
private theorem cutoffMean_comp {ρ : ℝ} {p : ℝ → ℝ} {R : StepVars F → StepVars F}
    (hR : MeasurePreserving R volume volume) (hemb : MeasurableEmbedding R) (hcut : ∀ η, cutoffWeight ρ p
    (R η) = cutoffWeight ρ p η) {Ψ Ψ' H H' : StepVars F → ℝ} (hΨ : ∀ η, (∀ b, ‖η b‖ < ρ) → Ψ' (R η) = Ψ η)
    (hH : ∀ η, (∀ b, ‖η b‖ < ρ) → H' (R η) = H η) : cutoffMean ρ p Ψ' H' = cutoffMean ρ p Ψ H := by
  have integral_eq (G G' : StepVars F → ℝ) (hG : ∀ η, (∀ b, ‖η b‖ < ρ) → G' (R η) = G η) :
    ∫ η, G' η * (cutoffWeight ρ p η * Real.exp (- Ψ' η)) = ∫ η, G η * (cutoffWeight ρ p η * Real.exp (- Ψ η)) := by
    rw [← hR.integral_comp hemb]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    if h : cutoffWeight ρ p η = 0 then simp only [hcut, h, zero_mul, mul_zero] else ?neg
    · have hb := norm_lt_of_radial_prod_ne_zero (ρ := ρ) (r := cutoffFactor ρ p) (x := η)
        (fun u hu => by simp [cutoffFactor, not_lt.mpr hu]) h
      simp only [hcut, hΨ η hb, hG η hb]
  unfold cutoffMean; refine congrArg₂ (fun x y : ℝ => x / y) (integral_eq H H' hH) ?_
  simpa only [one_mul] using integral_eq (fun _ => 1) (fun _ => 1) (fun _ _ => rfl)
structure TermPreservingChange (s a ρA ρ lam x : ℝ) (m : ℕ) (p : ℝ → ℝ) (V V' : F.GaugeField F.top)
    (Y Y' : F.Cell) (R : StepVariable (finiteCells F) → StepVariable (finiteCells F)) : Prop where
  measurePreserving : MeasurePreserving R volume volume
  measurableEmbedding : MeasurableEmbedding R
  cutoffWeight_eq : ∀ η, cutoffWeight ρ p (R η) = cutoffWeight ρ p η
  totalQuadratic_eq : ∀ η, totalQuadratic lam x (R η) = totalQuadratic lam x η
  cellQuadratic_eq : ∀ η, cellQuadratic lam x Y' (R η) = cellQuadratic lam x Y η
  exponent_eq : ∀ η, interpolatedExponent s a ρA x m V' (R η) = interpolatedExponent s a ρA x m V η
  block_eq : ∀ η, interpolatedBlockExponent s a ρA x m Y' V' (R η) = interpolatedBlockExponent s a ρA x m Y V η
theorem TermPreservingChange.expectation_eq {s a ρA ρ lam x : ℝ} {m : ℕ} {p : ℝ → ℝ}
    {V V' : F.GaugeField F.top} {Y Y' : F.Cell} {R : StepVars F → StepVars F}
    (M : TermPreservingChange s a ρA ρ lam x m p V V' Y Y' R) (f : LocalFamily) {H H' : StepVars F → ℝ}
    (hrow : ∀ (η : StepVars F), (∀ b, ‖η b‖ < ρ) →
      ∑ y ∈ sitesOfCells (finiteCells F) F.depth, interpolatedExpansion s a ρA m f y (R η) V' =
      ∑ y ∈ sitesOfCells (finiteCells F) F.depth, interpolatedExpansion s a ρA m f y η V)
    (hH : ∀ (η : StepVars F), (∀ b, ‖η b‖ < ρ) → H' (R η) = H η) :
    ballExpectation (cutoffFactor ρ p) (familyLawExponent s a ρA x m f V') H' =
      ballExpectation (cutoffFactor ρ p) (familyLawExponent s a ρA x m f V) H :=
  cutoffMean_comp (Ψ := familyLawExponent s a ρA x m f V) (Ψ' := familyLawExponent s a ρA x m f V')
    M.measurePreserving M.measurableEmbedding M.cutoffWeight_eq
    (fun η hη => congrArg₂ (· - ·) (M.exponent_eq η) (hrow η hη)) hH
private theorem cutoffMean_eq {s a ρA ρ lam x : ℝ} {m : ℕ} {p : ℝ → ℝ} {V V' : F.GaugeField F.top}
    {Y Y' : F.Cell} {R : StepVars F → StepVars F} (M : TermPreservingChange s a ρA ρ lam x m p V V' Y Y' R) (τ : ℝ) :
    cutoffMean ρ p (weightLawExponent s a ρA lam x m τ V') (cellExponentRemainder s a ρA lam x m Y' V') =
      cutoffMean ρ p (weightLawExponent s a ρA lam x m τ V) (cellExponentRemainder s a ρA lam x m Y V) :=
  cutoffMean_comp M.measurePreserving M.measurableEmbedding M.cutoffWeight_eq
    (fun η hη => by simp only [weightLawExponent, M.exponent_eq η, M.totalQuadratic_eq η])
    (fun η hη => by simp only [cellExponentRemainder, M.block_eq η, M.cellQuadratic_eq η])
section Gauge
variable {s a ρA x : ℝ} {m : ℕ} {V : F.GaugeField F.top} {γ : F.Cell → UnitQuaternion}
theorem chartedEnergy_gauge (hM : ChartEquivariance F a) {w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    (hw : ∀ y i, ¬ IsAxialTreeBond (y, i) → w' y i = ColdStepAtMirrorFrames.adjointAction (γ (enclosingCell y)) (w y i)) :
    chartedEnergy a w' (gaugeTransform γ V) = chartedEnergy a w V := by
  unfold chartedEnergy
  rw [chartedField_eq_of_agree_off_tree (gaugeTransform γ V) hw, hM.chartedField_gaugeTransform, hM.energy_gaugeTransform]
private theorem chartedSlope_gauge (hM : ChartEquivariance F a) {w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    (hw : ∀ y i, ¬ IsAxialTreeBond (y, i) → w' y i = ColdStepAtMirrorFrames.adjointAction (γ (enclosingCell y)) (w y i))
    (b : F.Site F.depth × Fin 4) (hb : ¬ IsAxialTreeBond b) (e : imaginaryQuaternions) :
    chartedSlope a w' (gaugeTransform γ V) b (ColdStepAtMirrorFrames.adjointAction (γ (enclosingCell b.1)) e) = chartedSlope a w V b e := by
  unfold chartedSlope; refine congrArg (fun f : ℝ → ℝ => deriv f 0) ?_
  refine funext fun u => chartedEnergy_gauge hM fun y i hnt => ?_
  by_cases hy : y = b.1
  · subst y; by_cases hi : i = b.2
    · subst i
      simp only [Function.update_self, hw _ _ hb, GaugeCovariance.adjointAction_add, GaugeCovariance.adjointAction_smul]
    · simpa only [Function.update_self, Function.update_of_ne hi] using hw _ _ hnt
  · simpa only [Function.update_of_ne hy] using hw _ _ hnt
def _root_.YangMills.Construction.Estimates.ExpansionMean.rotateBonds (A : ↥(chordBonds (finiteCells F)) → BondVector ≃ₗᵢ[ℝ] BondVector) (η : StepVars F) :
    StepVars F :=
  fun b => A b (η b)
theorem rotateBonds_zero {A : ↥(chordBonds (finiteCells F)) → BondVector ≃ₗᵢ[ℝ] BondVector} :
    rotateBonds A (0 : StepVars F) = 0 := funext fun b => by simp [rotateBonds]
theorem not_axialTree_of_chord (b : ↥(chordBonds (finiteCells F))) : ¬ IsAxialTreeBond b.1 := by
  classical
  exact (Finset.mem_filter.mp b.2).2
variable (hM : ChartEquivariance F a)
    (hfr : ∀ b ∈ chordBonds (finiteCells F), interpolatedFrame s a ρA m b (gaugeTransform γ V) =
      ColdStepAtMirrorFrames.adjointAction (γ (enclosingCell b.1)) (interpolatedFrame s a ρA m b V))
    {A : ↥(chordBonds (finiteCells F)) → BondVector ≃ₗᵢ[ℝ] BondVector}
    (hA : ∀ b v, toImaginary (A b v) = ColdStepAtMirrorFrames.adjointAction (γ (enclosingCell b.1.1)) (toImaginary v))
include hM hfr A hA
section
variable (η : StepVars F)
include η
theorem interpolatedCoords_gauge (y : F.Site F.depth) (i : Fin 4) (hnt : ¬ IsAxialTreeBond (y, i)) :
    interpolatedCoords s a ρA m (gaugeTransform γ V) (rotateBonds A η) y i =
      ColdStepAtMirrorFrames.adjointAction (γ (enclosingCell y)) (interpolatedCoords s a ρA m V η y i) := by
  have hb : (y, i) ∈ chordBonds (finiteCells F) := hM.mem_chordBonds_of_not_tree _ hnt
  unfold interpolatedCoords stepCoordinates
  rw [dif_pos hb, dif_pos hb, hfr _ hb, GaugeCovariance.adjointAction_add]
  congr 1; exact hA ⟨(y, i), hb⟩ (η ⟨(y, i), hb⟩)
theorem interpolatedField_gauge : interpolatedField s a ρA m (gaugeTransform γ V) (rotateBonds A η) =
      gaugeTransform (blockConstantGauge γ) (interpolatedField s a ρA m V η) := by
  unfold interpolatedField
  rw [chartedField_eq_of_agree_off_tree (gaugeTransform γ V) (interpolatedCoords_gauge hM hfr hA η), hM.chartedField_gaugeTransform]
private theorem haarGapExcess_gauge (c : F.Site F.top × Fin 4) : haarGapExcess a x (interpolatedField s a ρA m
    (gaugeTransform γ V) (rotateBonds A η)) c = haarGapExcess a x (interpolatedField s a ρA m V η) c := by
  unfold haarGapExcess; rw [interpolatedField_gauge hM hfr hA, hM.norm_contourAverage_gaugeTransform]
private theorem haarLogRatio_gauge (b : FrameChordBond F) :
    haarLogRatio (interpolatedCoords s a ρA m (gaugeTransform γ V) (rotateBonds A η) b.1.1 b.1.2) =
      haarLogRatio (interpolatedCoords s a ρA m V η b.1.1 b.1.2) := by
  unfold haarLogRatio
  rw [interpolatedCoords_gauge hM hfr hA η _ _ (not_axialTree_of_chord b), GaugeCovariance.norm_adjointAction]
end
theorem gauge_termPreserving {ρ lam : ℝ} {p : ℝ → ℝ} (Y : F.Cell) :
    TermPreservingChange s a ρA ρ lam x m p V (gaugeTransform γ V) Y Y (rotateBonds A) := by
  have hpres : MeasurePreserving (rotateBonds A) volume volume :=
    measurePreserving_pi _ _ fun b => (A b).measurePreserving
  have hemb : MeasurableEmbedding (rotateBonds A) :=
    (Homeomorph.piCongrRight fun b => (A b).toHomeomorph).measurableEmbedding
  have hnorm (η : StepVars F) (b) : ‖rotateBonds A η b‖ = ‖η b‖ := (A b).norm_map _
  refine ⟨hpres, hemb, fun η => ?_, fun η => ?_, fun η => ?_, fun η => ?_, fun η => ?_⟩
  · simp only [cutoffWeight, hnorm]
  · simp only [totalQuadratic, hnorm]
  · simp only [cellQuadratic, hnorm]
  · have henergy (ζ : StepVars F) := chartedEnergy_gauge (V := V) hM (interpolatedCoords_gauge hM hfr hA ζ)
    have h0 := henergy 0; rw [rotateBonds_zero] at h0
    simp only [interpolatedExponent, henergy η, h0, haarGapExcess_gauge (x := x) hM hfr hA η, haarLogRatio_gauge hM hfr hA η]
  · have hs (b : FrameChordBond F) (v : ℝ) : chartedSlope a (interpolatedCoords s a ρA m (gaugeTransform γ V)
      (v • rotateBonds A η)) (gaugeTransform γ V) b.1 (toImaginary (rotateBonds A η b)) =
      chartedSlope a (interpolatedCoords s a ρA m V (v • η)) V b.1 (toImaginary (η b)) := by
      have hdir : toImaginary (rotateBonds A η b) =
          ColdStepAtMirrorFrames.adjointAction (γ (enclosingCell b.1.1)) (toImaginary (η b)) := hA b _
      rw [show v • rotateBonds A η = rotateBonds A (v • η) by funext b; simp [rotateBonds], hdir]
      exact chartedSlope_gauge hM (interpolatedCoords_gauge hM hfr hA (v • η)) b.1 (not_axialTree_of_chord b) _
    simp only [interpolatedBlockExponent, hs, haarGapExcess_gauge (x := x) hM hfr hA η, haarLogRatio_gauge hM hfr hA η]
end Gauge
-- Shift
variable {s a ρA x : ℝ} {m : ℕ} {V : F.GaugeField F.top} {h : F.Cell}
def _root_.YangMills.Construction.Estimates.ExpansionMean.chordTranslate (hM : ChartEquivariance F a) (h : F.Cell) :
    ↥(chordBonds (finiteCells F)) ≃ ↥(chordBonds (finiteCells F)) where
  toFun b := ⟨(b.1.1 + cellCentre F.depth h, b.1.2), (hM.chordBonds_translate h b.1).mpr b.2⟩
  invFun b := ⟨(b.1.1 - cellCentre F.depth h, b.1.2),
    (hM.chordBonds_translate h (b.1.1 - cellCentre F.depth h, b.1.2)).mp (by simpa using b.2)⟩
  left_inv b := Subtype.ext (by simp)
  right_inv b := Subtype.ext (by simp)
def _root_.YangMills.Construction.Estimates.ExpansionMean.translateVars (e : ↥(chordBonds (finiteCells F)) ≃ ↥(chordBonds (finiteCells F))) (η : StepVars F) :
    StepVars F :=
  fun b => η (e.symm b)
private theorem translateVars_eq (e : ↥(chordBonds (finiteCells F)) ≃ ↥(chordBonds (finiteCells F))) : translateVars e =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : ↥(chordBonds (finiteCells F)) => BondVector) e) := funext fun η => funext fun b => by
  obtain ⟨b', rfl⟩ := e.surjective b
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]; simp [translateVars]
private theorem chartedEnergy_shift (hM : ChartEquivariance F a) {w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    (hw : ∀ y i, ¬ IsAxialTreeBond (y, i) → w' y i = w (y - cellCentre F.depth h) i) :
    chartedEnergy a w' (translateField h V) = chartedEnergy a w V := by
  unfold chartedEnergy
  rw [chartedField_eq_of_agree_off_tree (translateField h V) hw, hM.chartedField_translate, hM.energy_translate]
theorem chartedSlope_shift (hM : ChartEquivariance F a) {w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    (hw : ∀ y i, ¬ IsAxialTreeBond (y, i) → w' y i = w (y - cellCentre F.depth h) i)
    (b : F.Site F.depth × Fin 4) (e : imaginaryQuaternions) :
    chartedSlope a w' (translateField h V) (b.1 + cellCentre F.depth h, b.2) e = chartedSlope a w V b e := by
  unfold chartedSlope; refine congrArg (fun f : ℝ → ℝ => deriv f 0) ?_
  refine funext fun u => chartedEnergy_shift hM fun y i hnt => ?_
  by_cases hy : y = b.1 + cellCentre F.depth h
  · subst y; simp only [add_sub_cancel_right, Function.update_self]
    by_cases hi : i = b.2
    · subst i; simp only [Function.update_self, hw _ _ hnt, add_sub_cancel_right]
    · simp only [Function.update_of_ne hi, hw _ _ hnt, add_sub_cancel_right]
  · have hne : y - cellCentre F.depth h ≠ b.1 := mt sub_eq_iff_eq_add.mp hy
    simpa only [Function.update_of_ne hy, Function.update_of_ne hne] using hw _ _ hnt
private theorem sum_innerBonds_sub (hM : ChartEquivariance F a) (h : F.Cell) (G : F.Site F.top × Fin 4 → ℝ) :
    ∑ c ∈ innerBonds (finiteCells F) F.top, G (c.1 - h, c.2) = ∑ c ∈ innerBonds (finiteCells F) F.top, G c := by
  symm
  refine Finset.sum_equiv ((Equiv.addRight h).prodCongr (Equiv.refl (Fin 4)))
    (fun _ => iff_of_true (hM.top_bonds _) (hM.top_bonds _)) fun c _ => ?_
  change G c = G (c.1 + h - h, c.2); rw [add_sub_cancel_right]
theorem translateVars_zero (e : ↥(chordBonds (finiteCells F)) ≃ ↥(chordBonds (finiteCells F))) :
    translateVars e (0 : StepVars F) = 0 := rfl
variable (hM : ChartEquivariance F a) (hcar : ∀ b ∈ chordBonds (finiteCells F),
      interpolatedFrame s a ρA m (b.1 + cellCentre F.depth h, b.2) (translateField h V) = interpolatedFrame s a ρA m b V)
include hM hcar
theorem interpolatedCoords_shift (η : StepVars F) (y : F.Site F.depth) (i : Fin 4) (hnt : ¬ IsAxialTreeBond (y, i)) :
    interpolatedCoords s a ρA m (translateField h V) (translateVars (chordTranslate hM h) η) y i =
      interpolatedCoords s a ρA m V η (y - cellCentre F.depth h) i := by
  have hb : (y, i) ∈ chordBonds (finiteCells F) := hM.mem_chordBonds_of_not_tree _ hnt
  have hb0 : (y - cellCentre F.depth h, i) ∈ chordBonds (finiteCells F) :=
    (hM.chordBonds_translate h (y - cellCentre F.depth h, i)).mp (by simpa using hb)
  have hf := hcar _ hb0; simp only [sub_add_cancel] at hf
  unfold interpolatedCoords stepCoordinates; rw [dif_pos hb, dif_pos hb0, hf]; rfl
theorem interpolatedField_shift (η : StepVars F) : interpolatedField s a ρA m (translateField h V) (translateVars
    (chordTranslate hM h) η) = translateField (cellCentre F.depth h) (interpolatedField s a ρA m V η) := by
  unfold interpolatedField
  rw [chartedField_eq_of_agree_off_tree (translateField h V) (interpolatedCoords_shift hM hcar η), hM.chartedField_translate]
private theorem haarGapExcess_shift (η : StepVars F) (c : F.Site F.top × Fin 4) :
    haarGapExcess a x (interpolatedField s a ρA m (translateField h V) (translateVars (chordTranslate hM h) η)) c =
      haarGapExcess a x (interpolatedField s a ρA m V η) (c.1 - h, c.2) := by
  unfold haarGapExcess; rw [interpolatedField_shift hM hcar, hM.contourAverage_translate]
theorem translate_termPreserving {ρ lam : ℝ} {p : ℝ → ℝ} (Y : F.Cell) :
    TermPreservingChange s a ρA ρ lam x m p V (translateField h V) Y (Y + h) (translateVars (chordTranslate hM h)) := by
  set e := chordTranslate hM h with he
  have happ (η : StepVars F) (b) : translateVars e η (e b) = η b := by simp [translateVars]
  have hcell (b : ↥(chordBonds (finiteCells F))) : enclosingCell (e b).1.1 = enclosingCell b.1.1 + h :=
    hM.enclosingCell_translate h b.1.1
  have hY (Z : F.Cell) : Z + h = Y + h ↔ Z = Y := add_left_inj h
  have hhaarAt (η : StepVars F) (b : ↥(chordBonds (finiteCells F))) :
      haarLogRatio (interpolatedCoords s a ρA m (translateField h V) (translateVars e η) (e b).1.1 (e b).1.2) =
        haarLogRatio (interpolatedCoords s a ρA m V η b.1.1 b.1.2) := by
    apply congrArg haarLogRatio
    simpa only [he, chordTranslate, Equiv.coe_fn_mk, add_sub_cancel_right] using
      interpolatedCoords_shift hM hcar η (e b).1.1 (e b).1.2 (not_axialTree_of_chord (e b))
  refine ⟨?_, ?_, fun η => ?_, fun η => ?_, fun η => ?_, fun η => ?_, fun η => ?_⟩
  · rw [translateVars_eq]; exact volume_measurePreserving_piCongrLeft _ e
  · rw [translateVars_eq]; exact MeasurableEquiv.measurableEmbedding _
  · unfold cutoffWeight; rw [← Equiv.prod_comp e]
    exact Finset.prod_congr rfl fun b _ => by rw [happ]
  · unfold totalQuadratic; rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun b _ => by rw [happ]
  · unfold cellQuadratic; rw [← Equiv.sum_comp e]; simp only [hcell, hY, happ]
  · unfold interpolatedExponent
    have hzero (ζ : StepVars F) := chartedEnergy_shift (V := V) hM (interpolatedCoords_shift hM hcar ζ)
    have h0 := hzero 0; rw [translateVars_zero] at h0
    rw [hzero η, h0]; refine congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl ?_) ?_
    · simp only [he, haarGapExcess_shift hM hcar η]
      exact sum_innerBonds_sub hM h fun c => haarGapExcess a x (interpolatedField s a ρA m V η) c
    · rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun b _ => hhaarAt η b
  · unfold interpolatedBlockExponent; refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_
    · refine congrArg (fun z : ℝ => x * z) ?_; rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun b _ => ?_; simp only [hcell, hY, happ]; split_ifs
      · exact intervalIntegral.integral_congr fun v _ =>
          chartedSlope_shift hM (interpolatedCoords_shift hM hcar (v • η)) b.1 _
      · rfl
    · rw [Finset.sum_filter, Finset.sum_filter,
        ← sum_innerBonds_sub hM h fun c => if c.1 = Y then haarGapExcess a x (interpolatedField s a ρA m V η) c else 0]
      refine Finset.sum_congr rfl fun c _ => ?_; simp only [he, sub_eq_iff_eq_add, haarGapExcess_shift hM hcar η]
    · rw [← Equiv.sum_comp e]; simp only [hcell, hY, hhaarAt]
end RemainderInvariance
open RemainderInvariance in
theorem remainderMeansInvariant_holds (hW : interpolatedFramesStatement)
    (hCh : chartEquivarianceStatement) (hAd : AdjointActionLinearIsometry) : remainderMeansInvariant := by
  obtain ⟨Cq, Cz, Cr, hW⟩ := hW
  refine EventuallyInParameters.mono_ordered (EventuallyInParameters.and (.size_floor 2) hW) ?_
  rintro T hT ⟨hn₂, hfr⟩ t x s τ F V hx hs hs1 hF hV
  have small := ((hfr t x hx).one_torus F V s hF hV hs hs1).small
  have hM := hCh F T.a (hF.1 ▸ hT.odd_L) (hF.extent_ge hn₂)
  refine ⟨fun Y γ => ?_, fun Y h => ?_⟩
  · choose A hA using fun b : ↥(chordBonds (finiteCells F)) => hAd (γ (enclosingCell b.1.1))
    exact cutoffMean_eq (gauge_termPreserving (s := s) (ρA := T.chainParams.ρA) (V := V) (γ := γ) (m := frameRadius x)
      (lam := T.chainParams.lam) hM (fun b hb => Subtype.ext (small.gauge_covariant b hb γ)) hA Y) τ
  · exact cutoffMean_eq (translate_termPreserving (s := s) (ρA := T.chainParams.ρA) (V := V) (h := h)
      (m := frameRadius x) (lam := T.chainParams.lam) hM (fun b hb => small.translation_invariant b hb h) Y) τ
end Interpolation

namespace Estimates.ExpansionMean
open Interpolation Interpolation.RemainderInvariance
variable {F : BlockFrame}
section Gauge
variable {s a ρA x : ℝ} {m : ℕ} {V : F.GaugeField F.top} {γ : F.Cell → UnitQuaternion}
variable (hM : ChartEquivariance F a)
    (hfr : ∀ b ∈ chordBonds (finiteCells F), interpolatedFrame s a ρA m b (gaugeTransform γ V) =
      ColdStepAtMirrorFrames.adjointAction (γ (enclosingCell b.1)) (interpolatedFrame s a ρA m b V))
    {A : (FrameChordBond F) → BondVector ≃ₗᵢ[ℝ] BondVector}
    (hA : ∀ b v, toImaginary (A b v) = ColdStepAtMirrorFrames.adjointAction (γ (enclosingCell b.1.1)) (toImaginary v))
include hM hfr A hA
theorem interpolatedExpansion_gauge {ρ σ : ℝ} {g : LocalFamily}
    (hcold : ∀ η : StepVars F, (∀ b, ‖η b‖ < ρ) → IsSmallCurvature σ (interpolatedField s a ρA m V η))
    (hg : ∀ y W γ', IsSmallCurvature σ W → g F y (gaugeTransform γ' W) = g F y W)
    (y : F.Site F.depth) (η : StepVars F) (hη : ∀ b, ‖η b‖ < ρ) : interpolatedExpansion s a ρA m g y
    (rotateBonds A η) (gaugeTransform γ V) = interpolatedExpansion s a ρA m g y η V := by
  unfold interpolatedExpansion subtractTrivial
  rw [interpolatedField_gauge hM hfr hA, hg y _ (blockConstantGauge γ) (hcold η hη)]
theorem expectation_gauge {r : ℝ} {q : ℝ → ℝ} {φ : LocalFamily} (hφ : ∀ (y : F.Site F.depth) (η : StepVars F),
    (∀ b, ‖η b‖ < r) → interpolatedExpansion s a ρA m φ y (rotateBonds A η) (gaugeTransform γ V) =
    interpolatedExpansion s a ρA m φ y η V) {H H' : StepVars F → ℝ} (hH : ∀ η : StepVars F, (∀ b, ‖η b‖ < r) →
    H' (rotateBonds A η) = H η) : ballExpectation (cutoffFactor r q) (familyLawExponent s a ρA x m φ
    (gaugeTransform γ V)) H' = ballExpectation (cutoffFactor r q) (familyLawExponent s a ρA x m φ V) H := by
  have M := Interpolation.RemainderInvariance.gauge_termPreserving (x := x) (lam := 0) (ρ := r) (p := q) hM hfr hA (0 : F.Cell)
  exact M.expectation_eq φ (fun η hη => Finset.sum_congr rfl fun y _ => hφ y η hη) hH
end Gauge
-- Shift
variable {s a ρA x : ℝ} {m : ℕ} {V : F.GaugeField F.top} {h : F.Cell}
theorem sum_sitesOfCells_sub (hM : ChartEquivariance F a) (h : F.Cell) (G : F.Site F.depth → ℝ) : ∑ y ∈ sitesOfCells
    (finiteCells F) F.depth, G (y - cellCentre F.depth h) = ∑ y ∈ sitesOfCells (finiteCells F) F.depth, G y := by
  symm
  refine Finset.sum_equiv (Equiv.addRight (cellCentre F.depth h))
    (fun _ => iff_of_true (hM.depth_sites _) (hM.depth_sites _)) fun y _ => ?_
  change G y = G (y + cellCentre F.depth h - cellCentre F.depth h); rw [add_sub_cancel_right]
variable (hM : ChartEquivariance F a) (hcar : ∀ b ∈ chordBonds (finiteCells F),
      interpolatedFrame s a ρA m (b.1 + cellCentre F.depth h, b.2) (translateField h V) = interpolatedFrame s a ρA m b V)
include hM hcar
theorem interpolatedExpansion_translate {ρ σ : ℝ} {g : LocalFamily}
    (hcold : ∀ η : StepVars F, (∀ b, ‖η b‖ < ρ) → IsSmallCurvature σ (interpolatedField s a ρA m V η))
    (hflat : IsSmallCurvature σ (uniformField F F.depth))
    (hg : ∀ y h' W, IsSmallCurvature σ W → g F (y + h') (translateField h' W) = g F y W)
    (y : F.Site F.depth) (η : StepVars F) (hη : ∀ b, ‖η b‖ < ρ) :
    interpolatedExpansion s a ρA m g y (translateVars (chordTranslate hM h) η) (translateField h V) =
      interpolatedExpansion s a ρA m g (y - cellCentre F.depth h) η V := by
  have h1 := hg (y - cellCentre F.depth h) (cellCentre F.depth h) _ (hcold η hη)
  have h2 := hg (y - cellCentre F.depth h) (cellCentre F.depth h) _ hflat; rw [sub_add_cancel] at h1 h2
  unfold interpolatedExpansion subtractTrivial
  simpa only [interpolatedField_shift hM hcar] using! congrArg₂ (· - ·) h1 h2
theorem expectation_translate {r : ℝ} {q : ℝ → ℝ} {φ : LocalFamily}
    (hφ : ∀ (y : F.Site F.depth) (η : StepVars F), (∀ b, ‖η b‖ < r) →
      interpolatedExpansion s a ρA m φ y (translateVars (chordTranslate hM h) η) (translateField h V) =
        interpolatedExpansion s a ρA m φ (y - cellCentre F.depth h) η V)
    {H H' : StepVars F → ℝ}
    (hH : ∀ η : StepVars F, (∀ b, ‖η b‖ < r) → H' (translateVars (chordTranslate hM h) η) = H η) :
    ballExpectation (cutoffFactor r q) (familyLawExponent s a ρA x m φ (translateField h V)) H' =
      ballExpectation (cutoffFactor r q) (familyLawExponent s a ρA x m φ V) H := by
  have M := Interpolation.RemainderInvariance.translate_termPreserving (x := x) (lam := 0) (ρ := r) (p := q) hM hcar (0 : F.Cell)
  refine M.expectation_eq φ (fun η hη => ?_) hH
  exact (Finset.sum_congr rfl fun y _ => hφ y η hη).trans
    (sum_sitesOfCells_sub hM h fun y => interpolatedExpansion s a ρA m φ y η V)
end Estimates.ExpansionMean
end YangMills.Construction
end
