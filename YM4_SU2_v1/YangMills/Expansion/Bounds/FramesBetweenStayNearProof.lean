import YangMills.Expansion.Coupling.LeastActionIsWellAtTheTopProof
noncomputable section
open scoped Quaternion
namespace YangMills.Construction.Interpolation
open BlockAverages hiding bondSpread
open ColdStepAtMirrorFrames
variable {F : BlockFrame}
open SummableBounds (norm_convex_comb_le)
private theorem norm_interpolatedFrame_deriv_sub_le {F : BlockFrame} {s a ρA B : ℝ} {m k : ℕ}
    {d : F.Site F.depth × Fin 4} {V : F.GaugeField F.top} {c : Fin k → F.Site F.top × Fin 4}
    {X : Fin k → imaginaryQuaternions} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h₁ : IsBondAnalyticAt (stepFrame true a ρA m d) V)
    (h₂ : IsBondAnalyticAt (stepFrame false a ρA m d) V) (hb : ‖bondDeriv (frameGap a ρA m d) V c X‖ ≤ B) :
    ‖bondDeriv (interpolatedFrame s a ρA m d) V c X - bondDeriv (stepFrame true a ρA m d) V c X‖ ≤ B := by
  let g (τ : Fin k → ℝ) := leftTranslate (bondSpread c X τ) V
  have hG : ContDiffAt ℝ k (fun τ => stepFrame true a ρA m d (g τ)) 0 := (h₁ k c X).contDiffAt
  have hD : ContDiffAt ℝ k (fun τ => frameGap a ρA m d (g τ)) 0 := ((h₂ k c X).sub (h₁ k c X)).contDiffAt
  have he : bondDeriv (interpolatedFrame s a ρA m d) V c X =
      bondDeriv (stepFrame true a ρA m d) V c X + s • bondDeriv (frameGap a ρA m d) V c X := by
    simp only [bondDeriv, FrameCurves.interpolatedFrame_eq]
    rw [fun_iteratedFDeriv_add_apply hG (hD.const_smul s), iteratedFDeriv_const_smul_apply' (a := s) hD]; rfl
  rw [he, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans hb
private theorem interpolatedFrame_small {a ρ δ₂ κ₂ C Cs σ s : ℝ} {m : ℕ} {V : F.GaugeField F.top} {Kk : ℕ → ℝ}
    (hch : ∀ z i, ¬ IsAxialTreeBond (z, i) → (z, i) ∈ chordBonds (finiteCells F))
    (hnear : ∀ b ∈ chordBonds (finiteCells F), ‖frameGap a ρ m b V‖ ≤ 2⁻¹ ^ 10 * σ)
    (hsm : ∀ star, FrameSmallness star a ρ δ₂ κ₂ C σ Kk m V) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hσ : 0 < σ) (hCs : C + 9 * F.blockSide * (2⁻¹ ^ 10) ≤ Cs) : InterpolatedFrameSmall s a ρ Cs σ m V := by
  have hC0 : C ≤ Cs := by linarith [(show (0 : ℝ) ≤ 9 * F.blockSide * (2⁻¹ ^ 10) by positivity)]
  have hmove (z) (i) (hz : ¬ IsAxialTreeBond (z, i)) :
      ‖interpolatedFrame s a ρ m (z, i) V - stepFrame true a ρ m (z, i) V‖ ≤ 2⁻¹ ^ 10 * σ := by
    rw [FrameCurves.interpolatedFrame_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans (hnear _ (hch z i hz))
  have hε : (0 : ℝ) ≤ 2⁻¹ ^ 10 * σ := by positivity
  have hfield : interpolatedField s a ρ m V 0 = chartedField (fun z i => interpolatedFrame s a ρ m (z, i) V) V := by
    unfold interpolatedField; congr 1; funext z i
    simp [interpolatedCoords, _root_.YangMills.SharedProofs.stepCoordinates_zero]
  have hclose := ChartShift.defect_bounds V (fun z i => interpolatedFrame s a ρ m (z, i) V)
    (frameCoordField true a ρ m V) hε hmove
  have hcold0 : IsSmallCurvature (41 / 64 * σ) (interpolatedField s a ρ m V 0) := fun p hp => by
    rw [hfield]; have h1 := hclose.1 p
    have h2 := (hsm true).small_curvature p hp; simp only [if_true] at h2
    have : plaquetteDefect (chartedField (frameCoordField true a ρ m V) V) p < 5 / 8 * σ := h2
    have h3 : (2 : ℝ)⁻¹ ^ 10 = 1 / 1024 := by norm_num
    rw [h3] at h1; linarith
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun c h π hh => ?_,
    fun b hb h => ?_, fun b hb γ => ?_, hcold0, fun η hη p hp => ?_⟩
  · exact (norm_convex_comb_le hs0 hs1 ((hsm true).norm_le b hb) ((hsm false).norm_le b hb)).trans (by gcongr)
  · exact le_sub_iff_add_le.mp (norm_convex_comb_le hs0 hs1 (le_sub_iff_add_le.mpr ((hsm true).norm_add_le b hb))
      (le_sub_iff_add_le.mpr ((hsm false).norm_add_le b hb)))
  · refine (hclose.2 c h π hh).trans ?_
    refine (add_le_add ((hsm true).holonomy_ratio c h π hh) le_rfl).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hCs hσ.le, (show (0 : ℝ) ≤ F.blockSide * σ by positivity)]
  · simp only [interpolatedFrame, (hsm true).translation_invariant b hb h, (hsm false).translation_invariant b hb h]
  · simp only [interpolatedFrame, Submodule.coe_add, Submodule.coe_smul, (hsm true).gauge_covariant b hb γ,
      (hsm false).gauge_covariant b hb γ]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  · have h1 := (ChartShift.defect_bounds V (interpolatedCoords s a ρ m V η) (interpolatedCoords s a ρ m V 0)
      (r := σ / 64) (by positivity) (fun z i _ => by
        simp only [interpolatedCoords, _root_.YangMills.SharedProofs.stepCoordinates_zero, add_zero, add_sub_cancel_left]
        exact ChartShift.norm_stepCoordinates_le η hη (by positivity) z i)).1 p
    have h2 := hcold0 p hp
    have h3 : plaquetteDefect (interpolatedField s a ρ m V η) p ≤
        plaquetteDefect (interpolatedField s a ρ m V 0) p + 4 * (σ / 64) := h1
    linarith
private theorem interpolatedFrame_local {a ρ δ₂ C Cs σ s : ℝ} {m r : ℕ} {F' : BlockFrame}
    {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell}
    (hloc : ∀ star, FrameLocality star a ρ δ₂ C σ m V V' Y Y' r) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hσ : 0 < σ) (hC : C ≤ Cs) : InterpolatedFrameLocal s a ρ δ₂ Cs σ m V V' Y Y' r := by
  refine ⟨fun h o i hb => ?_⟩
  · have e : interpolatedFrame s a ρ m (fineBondAt Y h o i) V - interpolatedFrame s a ρ m (fineBondAt Y' h o i) V' =
        (1 - s) • (stepFrame true a ρ m (fineBondAt Y h o i) V - stepFrame true a ρ m (fineBondAt Y' h o i) V') +
        s • (stepFrame false a ρ m (fineBondAt Y h o i) V - stepFrame false a ρ m (fineBondAt Y' h o i) V') := by
      simp only [interpolatedFrame]; module
    rw [e]; have h1 := (hloc true).value h o i hb
    have h2 := (hloc false).value h o i hb; rw [← Submodule.coe_sub, Submodule.norm_coe] at h1 h2
    refine (norm_convex_comb_le hs0 hs1 h1 h2).trans ?_; gcongr
theorem interpolatedFramesControlled_holds (hW : frameBoundsStatement) : interpolatedFramesControlled := by
  apply EventuallyInParameters.mono_ordered (frameBoundsEventually_holds hW)
  rintro T hT ⟨Cf, C, hCf, -, ⟨hCfT, hCs, hgap⟩, hCT, -, hn, -, -, -, -, -, -, -, hWb⟩ t x hx
  have hσ := hT.σ_pos; have hδ := hT.chain_admissible.classical.1.2.2.2.1
  refine ⟨fun G U s ht hcold hs0 hs1 => ?_, fun G G' U U' Y Y' r s ht ht' hcold hcold' hag hs0 hs1 => ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := hWb t x G U hx ht hcold; have hd := frameGap_norm_bounds h1 h2 hCf hδ.le hσ.le
    refine ⟨fun b hb e X hX => ?_, ?_⟩
    · refine norm_interpolatedFrame_deriv_sub_le hs0 hs1 ((h2 true).analytic b hb) ((h2 false).analytic b hb) ?_
      have key := (hd b hb).2 1 ![e] ![X] le_rfl (by norm_num) (fun i => by fin_cases i; exact hX)
      have hc : 0 ≤ frameDecayBound Cf T.chainParams.δ₂ (frameRadius x) := by unfold frameDecayBound; positivity
      refine key.trans ((mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans ?_)
      unfold frameDecayBound frameGapBound; gcongr
    have hodd : Odd G.blockSide := ht.1 ▸ hT.odd_L
    have hsides := ht.extent_ge (m := 2) (by omega)
    refine interpolatedFrame_small (fun z i => (SharedProofs.mem_chordBonds_iff hsides hodd (z, i)).mpr)
      (fun b hb => (hd b hb).1.trans (mul_le_mul_of_nonneg_right (hgap x hx) hσ.le))
      h2 hs0 hs1 hσ (by rw [ht.1]; exact hCs)
  · obtain ⟨-, -, -, h4⟩ := hWb t x G U hx ht hcold
    exact interpolatedFrame_local (h4 G' U' Y Y' r ht' hcold' hag) hs0 hs1 hσ hCT
end YangMills.Construction.Interpolation
end
