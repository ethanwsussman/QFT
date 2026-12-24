import YangMills.Expansion.Bounds.ObservablesInTheLawsBetweenProof
import YangMills.Expansion.Coupling.CoefficientOfALocalDensityProof
import YangMills.Expansion.Bounds.ExpansionsOfAFamilyAboveTheStar
import YangMills.Expansion.Bounds.TheBirthsBetweenProof
namespace YangMills.Construction
open ColdStepAtMirrorFrames MeasureTheory Topology
open BlockAverages hiding bondSpread
namespace BlockMeans
variable {F : BlockFrame} {star : Bool}
namespace SegmentMean
theorem stepExponent_add_smul (a ρA x : ℝ) (m : ℕ) (φ h : LocalFamily) (θ : ℝ) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) : stepExponent star a ρA x m (φ + θ • h) 1 V η = stepExponent star a ρA x m
    (fun _ _ _ => 0) 0 V η - ∑ y ∈ sitesOfCells (finiteCells F) F.depth, centredExpansion star a ρA m φ y η V -
    θ * ∑ y ∈ sitesOfCells (finiteCells F) F.depth, centredExpansion star a ρA m h y η V := by
  have hrow (y : F.Site F.depth) : centredExpansion star a ρA m (φ + θ • h) y η V =
      centredExpansion star a ρA m φ y η V + θ * centredExpansion star a ρA m h y η V := by
    simp only [centredExpansion, ColdStepAtMirrorFrames.subtractTrivial, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [stepExponent, hrow, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
theorem mem_Icc_of_mem_uIcc_zero_one {θ : ℝ} (h : θ ∈ Set.uIcc (0 : ℝ) 1) :
    θ ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at h
theorem segmentMeanBoundsAt_of {T : StepParameters} (hT : T.IsOrdered) (h2 : 2 ≤ T.n₀)
    (hMean : ConditionalMeanBoundsAt T.a T.chainParams.ρA T.κ T.decayRate T.η₃ T.σ T.E T.CE T.coupling T.L T.n₀ T.p)
    (hfl : SummableBounds.MeanHessianAtUniform T)
    (hXb : CellExponentsBoundedAt T) {C : ℝ} {Ck : ℕ → ℝ} (hRows : Interpolation.TransportBoundsAt T C Ck)
    (hRim : CutoffMeanIsGibbsMean)
    (hSeg : GibbsInterpolation.InterpolatedGibbsMeanSmooth) : SegmentMeanBoundsAt T := fun t x φ h ε hx hε hfam hh => by
  let star := false
  have hσ := hT.σ_pos; have hη₃ := hT.η₃_pos
  have hE0 : 0 < T.E := lt_of_lt_of_le one_pos hT.one_le_E
  have hρ := StepParameters.ballRadius_pos_of hσ
  have hφ0 : FamilyNorms.IsNormBoundedLocalFamily T.L t T.n₀ T.σ T.decayRate T.E (T.E / T.η₃) φ := by
    have h₀ := hfam 0 le_rfl zero_le_one; simp only [zero_smul, add_zero] at h₀
    exact FamilyNorms.IsNormBoundedLocalFamily.of_regular h₀
  have hh0 := FamilyNorms.IsNormBoundedLocalFamily.of_regular hh
  set G : TopLevelFamily :=
    segmentAveragedMean star T.a T.chainParams.ρA T.ballRadius x (frameRadius x) T.p φ h with hG
  set M : ℝ → TopLevelFamily := fun θ =>
    Estimates.conditionalExpansionMean star T.a T.chainParams.ρA T.ballRadius x (frameRadius x) T.p
      (φ + θ • h) h with hM
  have hMθ : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ConditionalMeanBounds star T.a T.chainParams.ρA T.σ x T.κ T.decayRate ε (ε /
    T.η₃) T.CE T.L t T.n₀ (frameRadius x) T.p (φ + θ • h) h := fun θ hθ => hMean t x _ h ε hx hε (hfam θ hθ.1 hθ.2) hh
  have key (F : BlockFrame) (hF : IsCubicTopTorus T.L t T.n₀ F) (Y : F.Cell) (V : F.GaugeField F.top)
    (hV : IsSmallCurvature (5 / 4 * T.σ) V) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) : ContDiffAt ℝ 3 (fun τ => G F Y (leftTranslate (bondSpread c X τ) V)) 0 ∧
    (k ≤ 3 → ContinuousOn (fun θ => bondDeriv (M θ F Y) V c X) (Set.Icc (0 : ℝ) 1) ∧
    bondDeriv (G F Y) V c X = ∫ θ in (0 : ℝ)..1, bondDeriv (M θ F Y) V c X) := by
    classical
    have hfin := hF.finite_cells (show 1 ≤ T.n₀ by omega)
    obtain ⟨hfinμ, hμ0, hμb, hμm⟩ := hRim F T.ballRadius T.p hρ hT.cutoff; have := hfinμ
    set μ := cutoffLaw F T.ballRadius T.p with hμ
    have hμc : ∀ᵐ η ∂μ, ∀ b, ‖η b‖ ≤ T.ballRadius := by
      filter_upwards [hμb] with η hη b using (hη b).le
    set Vt : (Fin k → ℝ) → F.GaugeField F.top := fun τ => leftTranslate (bondSpread c X τ) V with hVt
    set A : (Fin k → ℝ) × StepVariable (finiteCells F) → ℝ := fun z =>
      (∑ Y' ∈ finiteCells F, cellExponent star T.a T.chainParams.ρA x (frameRadius x) Y' (Vt z.1) z.2) -
        ∑ y ∈ sitesOfCells (finiteCells F) F.depth, centredExpansion star T.a T.chainParams.ρA (frameRadius x) φ y z.2 (Vt z.1) with hA
    set R : (Fin k → ℝ) × StepVariable (finiteCells F) → ℝ := fun z =>
      ∑ y ∈ sitesOfCells (finiteCells F) F.depth, centredExpansion star T.a T.chainParams.ρA (frameRadius x) h y z.2 (Vt z.1) with hR
    set H : (Fin k → ℝ) × StepVariable (finiteCells F) → ℝ := fun z =>
      cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) h Y z.2 (Vt z.1) with hH
    have hE := fun W hW => (hXb t x F W star hx hF hW).1; have hEV := hE V hV
    have hφ := CentredExpansionContDiff.contDiffAt_centredExpansion (star := false)
      hRows hx hE0.le (div_nonneg hE0.le hη₃.le) (SharedProofs.hasBoundedDerivatives_of hφ0) hF hV c X
    have h₁ := CentredExpansionContDiff.contDiffAt_centredExpansion (star := false)
      hRows hx hε.le (div_nonneg hε.le hη₃.le) (SharedProofs.hasBoundedDerivatives_of hh0) hF hV c X
    have hsm : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ ≤ T.ballRadius) →
        ContDiffAt ℝ 3 A (0, η) ∧ ContDiffAt ℝ 3 R (0, η) ∧ ContDiffAt ℝ 3 H (0, η) := fun η hη => by
      refine ⟨ContDiffAt.sub (ContDiffAt.sum fun Y' _ => hEV.smooth Y' η k c X hη)
        (ContDiffAt.sum fun y _ => hφ y η hη), ContDiffAt.sum fun y _ => h₁ y η hη, ?_⟩
      simp only [hH, cellCentredExpansion]; exact ContDiffAt.sum fun y _ => h₁ y η hη
    obtain ⟨hs₂, hs₃⟩ := hSeg _ k T.ballRadius μ A R H hμ0 hμc hsm
    have heq : ∀ᶠ τ : Fin k → ℝ in 𝓝 0, ∀ θ : ℝ,
        M θ F Y (Vt τ) = GibbsInterpolation.interpolatedGibbsMean μ A R H θ τ := by
      filter_upwards [eventually_isSmallCurvature_of_bondSpread hV c X] with τ hτ θ
      unfold M Estimates.conditionalExpansionMean GibbsInterpolation.interpolatedGibbsMean
      rw [hμm]; refine InterpolatedBirths.gibbsMean_congr_ae ?_ Filter.EventuallyEq.rfl
      · filter_upwards [hμb] with η hη
        rw [stepExponent_add_smul, (hE (Vt τ) hτ).sum_eq η hη]
    have hev (θ : ℝ) : (fun τ => M θ F Y (Vt τ)) =ᶠ[𝓝 0] GibbsInterpolation.interpolatedGibbsMean μ A R H θ :=
      heq.mono fun _ hτ => hτ θ
    have hint : (fun τ : Fin k → ℝ => G F Y (Vt τ)) =ᶠ[𝓝 0]
        fun τ => ∫ θ in (0 : ℝ)..1, GibbsInterpolation.interpolatedGibbsMean μ A R H θ τ := by
      filter_upwards [heq] with τ hτ
      change (∫ θ in (0 : ℝ)..1, M θ F Y (Vt τ)) = _; simp only [hτ]
    refine ⟨hs₂.congr_of_eventuallyEq hint, fun hk => ?_⟩
    let w : Fin k → Fin k → ℝ := fun l => Pi.single l 1
    have hd (θ : ℝ) := congrArg (fun e => e w) (Filter.EventuallyEq.iteratedFDeriv ℝ (hev θ) k).eq_of_nhds
    obtain ⟨hc, hi⟩ := hs₃ k hk w
    have h1 := congrArg (fun e => e w) (Filter.EventuallyEq.iteratedFDeriv ℝ hint k).eq_of_nhds
    exact ⟨hc.congr fun θ _ => hd θ, h1.trans (hi.trans (intervalIntegral.integral_congr fun θ _ => (hd θ).symm))⟩
  have hcent (F : BlockFrame) (hF : IsCubicTopTorus T.L t T.n₀ F) (Y : F.Cell) (V : F.GaugeField F.top)
      (hV : IsSmallCurvature (5 / 4 * T.σ) V) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4)
      (X : Fin k → imaginaryQuaternions) (hk : k ≤ 3) : bondDeriv (centredFamily G F Y) V c X =
          (∫ θ in (0 : ℝ)..1, bondDeriv (centredFamily (M θ) F Y) V c X) ∧
        ContinuousOn (fun θ => bondDeriv (centredFamily (M θ) F Y) V c X) (Set.Icc (0 : ℝ) 1) := by
    obtain ⟨ha, he⟩ := (key F hF Y V hV k c X).2 hk
    by_cases hk0 : k = 0
    · subst k
      have hflat : IsSmallCurvature (5 / 4 * T.σ) (ColdStepAtMirrorFrames.uniformField F F.top) :=
        ColdStepAtMirrorFrames.uniformField_small (by positivity)
      have hb := ((key F hF Y _ hflat 0 c X).2 (by decide)).1
      simp only [centredFamily, StepDensities.bondDeriv_of_order_zero] at ha hb ⊢
      exact ⟨(intervalIntegral.integral_sub (ha.intervalIntegrable_of_Icc zero_le_one)
        (hb.intervalIntegrable_of_Icc zero_le_one)).symm, ha.sub hb⟩
    · have center (N : TopLevelFamily) : bondDeriv (centredFamily N F Y) V c X = bondDeriv (N F Y) V c X :=
        bondDeriv_sub_const_of_ne_zero hk0 _ _ _ _ _
      simp only [center]; exact ⟨he, ha⟩
  have hcold : ∀ {F : BlockFrame} {V : F.GaugeField F.top}, IsSmallCurvature (9 / 8 * T.σ) V →
      IsSmallCurvature (5 / 4 * T.σ) V := fun hV p hp => (hV p hp).trans_le (by linarith)
  refine hfl t x h ε G hx hε hh ?_ ⟨fun F hF Y V hV k c X => (key F hF Y V hV k c X).1, ?_, ?_⟩ ?_ ?_
  · intro n hn b b' X _ u C bound; let F := cubicTorusFrame T.L t n
    have hF : IsCubicTopTorus T.L t T.n₀ F := ⟨rfl, rfl, n, fun _ => rfl, hn⟩
    have hflat : IsSmallCurvature (5 / 4 * T.σ) (ColdStepAtMirrorFrames.uniformField F F.top) :=
      ColdStepAtMirrorFrames.uniformField_small (by positivity)
    obtain ⟨hc, hi⟩ := (key F hF 0 _ hflat 2 (bondsAt 0 ![b, b']) ![X, X]).2 (by decide)
    change secondDerivAtUniform G T.L t n b b' X X =
      ∫ θ in (0 : ℝ)..1, secondDerivAtUniform (M θ) T.L t n b b' X X at hi
    change ContinuousOn (fun θ => secondDerivAtUniform (M θ) T.L t n b b' X X) (Set.Icc (0 : ℝ) 1) at hc; rw [hi]
    simpa using abs_intervalIntegral_sub_le (fun θ => secondDerivAtUniform (M θ) T.L t n b b' X X) (fun _ => u) C
      (hc.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const (fun θ h₁ h₂ => bound _ (hfam θ h₁ h₂))
  · exact @fun F hF Y V γ hV => intervalIntegral.integral_congr fun θ hθ =>
      (hMθ θ (mem_Icc_of_mem_uIcc_zero_one hθ)).density.gauge_invariant F hF Y V γ hV
  · exact @fun F hF Y g V hV => intervalIntegral.integral_congr fun θ hθ =>
      (hMθ θ (mem_Icc_of_mem_uIcc_zero_one hθ)).density.translation_invariant F hF Y g V hV
  · intro F hF Y V k c X hV h1 h3 hX
    show |bondDeriv (G F Y) V c X| ≤ _; rw [((key F hF Y V hV k c X).2 h3).2]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun θ => bondDeriv (M θ F Y) V c X) (fun θ hθ =>
        (hMθ θ (IteratedDerivative.ParametricIntegral.mem_Icc_of_mem_uIoc hθ)).decay F hF Y V k c X hV h1 h3 hX)
    simpa using this
  · intro F F' hF hF' Y Y' V V' r k hb X hV hV' hag hk hbox hX
    obtain ⟨e1, c1⟩ := hcent F hF Y V (hcold hV) k (bondsAt Y hb) X (by omega)
    obtain ⟨e2, c2⟩ := hcent F' hF' Y' V' (hcold hV') k (bondsAt Y' hb) X (by omega); rw [e1, e2]
    exact abs_intervalIntegral_sub_le _ _ _ (c1.intervalIntegrable_of_Icc zero_le_one)
      (c2.intervalIntegrable_of_Icc zero_le_one) fun θ h₁ h₂ =>
        (hMθ θ ⟨h₁, h₂⟩).locality F F' hF hF' Y Y' V V' r k hb X hV hV' hag hk hbox hX
end SegmentMean
open SegmentMean in
theorem segmentMeanStatement_proof (hM : conditionalMeanStatement) (hfl : SummableBounds.meanHessianAtUniformStatement)
    (hX : CellExponentsBounded) (hTr : Interpolation.transportBoundsStatement) (hRim : CutoffMeanIsGibbsMean)
    (hSeg : GibbsInterpolation.InterpolatedGibbsMeanSmooth) : segmentMeanStatement := by
  obtain ⟨_, _, _, _, hRows⟩ := hTr
  refine EventuallyInParameters.mono_ordered (((EventuallyInParameters.and (.size_floor 2) hM).and hfl).and
    (EventuallyInParameters.and hX hRows)) ?_
  rintro T hT ⟨⟨⟨hn₂, hM⟩, hfl⟩, hX, hRows⟩; exact segmentMeanBoundsAt_of hT hn₂ hM hfl hX hRows hRim hSeg
end BlockMeans
end YangMills.Construction
