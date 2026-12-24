import YangMills.Response.Frames.ChartVariationOnABond
import YangMills.Foundations.LinearAlgebra.ExponentialDecayOfInverseBySchurTest
import YangMills.Polymers.Frames.DerivativeAlongChosenBondsProof
import YangMills.Polymers.Frames.CompatibleLocalFamiliesGlue
import YangMills.Polymers.Frames.ThroughTheMovedChart
section
open scoped Classical
namespace YangMills.Construction.ColdStepAtMirrorFrames.SeriesExpansionTerms
open YangMills.Construction.BlockAverages
variable {F : BlockFrame}
theorem exp_le_torusDecayFactor {L : ℕ} {δ x : ℝ} : Real.exp (δ * x) ≤ torusDecayFactor L δ x := by
  unfold torusDecayFactor
  nlinarith [(le_max_left _ _ : (1 : ℝ) ≤ max 1 ((x / (L : ℝ) ^ (1 / 640 : ℝ)) ^ 16000)), Real.exp_pos (δ * x)]
theorem div_torusDecayFactor_le {L : ℕ} {δ x E : ℝ} (hE : 0 ≤ E) :
    E / torusDecayFactor L δ x ≤ E * Real.exp (-(δ * x)) := by
  rw [Real.exp_neg, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) exp_le_torusDecayFactor) hE
theorem siteChartBounds (hC : ChartSecondDerivBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L t n₀ : ℕ} {σ δ E E₃ : ℝ} {f : LocalFamily} (ρ : ℝ),
      0 ≤ ρ → ρ ≤ δ → 0 ≤ E → HasDecayingDerivs L t n₀ σ δ E E₃ f →
      ∀ (F : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
        (V : F.GaugeField F.top) (y : F.Site F.depth), IsCubicTorusAbove L t n₀ F →
        IsSmallCurvature σ (chartedField w V) → (∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2‖ ≤ 1) →
        ContDiffAt ℝ 3 (readInChart (subtractTrivial f F y) w V) 0 ∧ ∀ (b b' : FrameChordBond F) (e e' : BondVector),
          |fderiv ℝ (readInChart (subtractTrivial f F y) w V) 0 (bondVariation b e)| ≤
            C * E * Real.exp (-(ρ * (siteSupDist y b.1.1 : ℝ))) * ‖e‖ ∧
          |secondDerivAlong (readInChart (subtractTrivial f F y) w V) 0 (bondVariation b e) (bondVariation b' e')| ≤
            C * E * Real.exp (-(ρ / 3 * ((siteSupDist y b.1.1 : ℝ) + siteSupDist y b'.1.1 +
              siteSupDist b.1.1 b'.1.1))) * ‖e‖ * ‖e'‖ := by
  obtain ⟨C, _, hCpos, hC⟩ := hC; refine ⟨C ^ 2 + C, by positivity, ?_⟩
  intro L t n₀ σ δ E E₃ f ρ hρ hδ hE hrow F w V y hF hcold hw; set W := chartedField w V
  have hsm : ContDiffThreeAlongBonds (subtractTrivial f F y) W :=
    fun k c X => (hrow.smooth F hF y W hcold k c X).sub contDiffAt_const
  obtain ⟨hs, -, hb⟩ := hC F V w ℝ (subtractTrivial f F y) hw hsm
  have decay {k : ℕ} (c : Fin k → F.Site F.depth × Fin 4) (X : Fin k → imaginaryQuaternions)
      (hk : 1 ≤ k) (hk' : k ≤ 2) (hX : AreUnitVectors X) {d : ℝ} (hd : d ≤ bondSpan y c) :
      ‖bondDeriv (subtractTrivial f F y) W c X‖ ≤ E * Real.exp (-(ρ * d)) := by
    rw [bondDeriv_subtractTrivial_pos (by omega : k ≠ 0), Real.norm_eq_abs]
    have h := hrow.decay F hF y W k c X hcold hk (by omega) hX; rw [if_neg (by omega : k ≠ 3)] at h
    refine h.trans ((div_torusDecayFactor_le hE).trans (mul_le_mul_of_nonneg_left ?_ hE))
    exact Real.exp_le_exp.mpr (neg_le_neg ((mul_le_mul_of_nonneg_left hd hρ).trans
      (mul_le_mul_of_nonneg_right hδ (by positivity))))
  let r (b : FrameChordBond F) : ℝ := siteSupDist y b.1.1
  let d (b b' : FrameChordBond F) := (r b + r b' + siteSupDist b.1.1 b'.1.1) / 3
  have hbd := hb (fun b => E * Real.exp (-(ρ * r b))) (fun b' b => E * Real.exp (-(ρ * d b b')))
    (fun b X hX => decay ![b.1] ![X] le_rfl (by decide) (Fin.forall_fin_one.2 hX)
      (Nat.cast_le.mpr (bondSpan_ge_siteSupDist y ![b.1] 0)))
    (fun b b' X X' hX hX' => decay ![b'.1, b.1] ![X', X] (by decide) le_rfl
      (Fin.forall_fin_two.2 ⟨hX', hX⟩) (by
        have h1 : r b ≤ bondSpan y ![b'.1, b.1] := Nat.cast_le.mpr (bondSpan_ge_siteSupDist y ![b'.1, b.1] 1)
        have h2 : r b' ≤ bondSpan y ![b'.1, b.1] := Nat.cast_le.mpr (bondSpan_ge_siteSupDist y ![b'.1, b.1] 0)
        have h3 : (siteSupDist b.1.1 b'.1.1 : ℝ) ≤ bondSpan y ![b'.1, b.1] :=
          Nat.cast_le.mpr (bondSpan_ge_pairwise_siteSupDist y ![b'.1, b.1] 1 0)
        unfold d
        linarith))
  refine ⟨hs, fun b b' e e' => ?_⟩
  obtain ⟨h1, h2⟩ := hbd b b' e e'; rw [Real.norm_eq_abs] at h1 h2
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · rw [← mul_assoc]; unfold r
    have : C ≤ C ^ 2 + C := le_add_of_nonneg_left (sq_nonneg _); gcongr
  · have hdiag : (if b = b' then C * (E * Real.exp (-(ρ * r b))) else 0) ≤ C * (E * Real.exp (-(ρ * d b b'))) := by
      split
      · subst b'
        have hr : d b b ≤ r b := by
          have : siteSupDist b.1.1 b.1.1 = 0 := by simp [siteSupDist]
          unfold d; rw [this, Nat.cast_zero]; linarith [show 0 ≤ r b from Nat.cast_nonneg _]
        gcongr
      · positivity
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hdiag) (norm_nonneg e)) (norm_nonneg e')).trans_eq ?_
    unfold d r
    rw [show ρ * (((siteSupDist y b.1.1 : ℝ) + siteSupDist y b'.1.1 + siteSupDist b.1.1 b'.1.1) / 3) =
      ρ / 3 * ((siteSupDist y b.1.1 : ℝ) + siteSupDist y b'.1.1 + siteSupDist b.1.1 b'.1.1) by ring]
    ring

theorem expansionTermsChartBounds_holds (hC : ChartSecondDerivBound) :
  ∃ C : ℝ, 0 < C ∧ ∀ (L t n₀ : ℕ) (σ δ E E₃ : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions), 0 ≤ δ → 0 ≤ E → HasDecayingDerivs L t n₀ σ δ E E₃ f →
    IsCubicTorusAbove L t n₀ F →
    (∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2‖ ≤ 1) → IsSmallCurvature σ (chartedField w V) →
    ContDiffAt ℝ 3 (readInChart (centredExpansionSum f) w V) 0 ∧ ∀ (b b' : FrameChordBond F) (e e' : BondVector),
      |fderiv ℝ (readInChart (centredExpansionSum f) w V) 0 (bondVariation b e)| ≤
        C * E * (∑ y ∈ sitesOfCells (finiteCells F) F.depth, Real.exp (-(δ * (siteSupDist y b.1.1 : ℝ)))) * ‖e‖ ∧
      |fderiv ℝ (fun ζ => fderiv ℝ (readInChart (centredExpansionSum f) w V) ζ (bondVariation b e)) 0
          (bondVariation b' e')| ≤
        C * E * expansionDecayKernel F δ b b' * ‖e‖ * ‖e'‖ := by
  obtain ⟨C, hCpos, h⟩ := siteChartBounds hC
  refine ⟨C, hCpos, fun L t n₀ σ δ E E₃ f F V w hδ hE hrow hF hw hcold => ?_⟩
  let S := sitesOfCells (finiteCells F) F.depth
  have hsite (y) := h δ hδ le_rfl hE hrow F w V y hF hcold hw
  have hsum := Calculus.fderivFinsetSum (StepVariable (finiteCells F)) (F.Site F.depth) S
    (fun y => readInChart (subtractTrivial f F y) w V) 0 (fun y _ => (hsite y).1)
  refine ⟨hsum.1, fun b b' e e' => ?_⟩
  have hread : readInChart (centredExpansionSum f) w V =
      fun ζ => ∑ y ∈ S, readInChart (subtractTrivial f F y) w V ζ := rfl
  obtain ⟨hf1, hf2⟩ := hsum.2 (bondVariation b e) (bondVariation b' e'); rw [hread, hf1, hf2]
  constructor
  · rw [Finset.mul_sum, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ((hsite y).2 b b' e e').1)
  · unfold expansionDecayKernel; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ((hsite y).2 b b' e e').2)
end YangMills.Construction.ColdStepAtMirrorFrames.SeriesExpansionTerms

noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames.HaarExcessSum
open YangMills.Construction.BlockAverages
open HessianConvexity (ChordBond toImaginaryCLM norm_toImaginaryCLM stepCoordinates_chordBond)
variable {F : BlockFrame}
abbrev bondHaarTerm (v : imaginaryQuaternions) (b : ChordBond F) (η : StepVariable (finiteCells F)) : ℝ :=
  haarLogRatio (v + toImaginaryCLM (η b))
abbrev bondProjection (b : ChordBond F) : StepVariable (finiteCells F) →L[ℝ] imaginaryQuaternions :=
  toImaginaryCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ChordBond F => BondVector) b)
theorem haarExcessSumDiagonalBounds (hH : HaarLogRatioNearZero) :
  ∃ C : ℝ, 0 < C ∧ ∀ (F : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions),
    (∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2‖ ≤ 1) → ContDiffAt ℝ 3 (haarExcessSum w) 0 ∧
    ∀ (b b' : FrameChordBond F) (e e' : BondVector),
      |fderiv ℝ (haarExcessSum w) 0 (bondVariation b e)| ≤ C * ‖e‖ ∧
      |fderiv ℝ (fun ζ => fderiv ℝ (haarExcessSum w) ζ (bondVariation b e)) 0 (bondVariation b' e')| ≤
        (if b = b' then C else 0) * ‖e‖ * ‖e'‖ := by
  obtain ⟨C, hC, hH⟩ := hH; refine ⟨C, hC, fun F w hw => ?_⟩
  have hwb (b : ChordBond F) : ‖w b.1.1 b.1.2‖ ≤ 1 := hw b.1 b.2
  have hread : haarExcessSum w = fun ζ => ∑ b : ChordBond F, bondHaarTerm (w b.1.1 b.1.2) b ζ := funext fun ζ => by
    exact Finset.sum_congr rfl fun b _ => by rw [stepCoordinates_chordBond]
  have hs (d : ChordBond F) : ContDiffAt ℝ 3 haarLogRatio (w d.1.1 d.1.2 + bondProjection d 0) := by
    simpa using (hH _ (hwb d)).1
  have hterm (d : ChordBond F) : ContDiffAt ℝ 3 (bondHaarTerm (w d.1.1 d.1.2) d) 0 :=
    ContDiffAt.comp (f := fun η => w d.1.1 d.1.2 + bondProjection d η) (g := haarLogRatio) 0
      (hs d) (contDiffAt_const.add (bondProjection d).contDiff.contDiffAt)
  have hsum := Calculus.fderivFinsetSum (StepVariable (finiteCells F)) (ChordBond F) Finset.univ
    (fun d => bondHaarTerm (w d.1.1 d.1.2) d) 0 (fun d _ => hterm d)
  refine hread.symm ▸ ⟨hsum.1, fun b b' e e' => ?_⟩
  obtain ⟨hf1, hf2⟩ := hsum.2 (bondVariation b e) (bondVariation b' e')
  -- The affine bond projection leaves exactly one term in the first
  -- derivative and only a diagonal term in the Hessian.
  have hfirst (d : ChordBond F) : fderiv ℝ (bondHaarTerm (w d.1.1 d.1.2) d) 0 =
      (fderiv ℝ haarLogRatio (w d.1.1 d.1.2)).comp (bondProjection d) := by
    have h := HasFDerivAt.comp (g := haarLogRatio) (f := fun η => w d.1.1 d.1.2 + bondProjection d η) 0
      ((hs d).differentiableAt (by norm_num)).hasFDerivAt
      ((bondProjection d).hasFDerivAt.const_add (w d.1.1 d.1.2))
    simp only [map_zero, add_zero] at h; exact h.fderiv
  have hsecond (d : ChordBond F) : fderiv ℝ (fun ζ => fderiv ℝ (bondHaarTerm (w d.1.1 d.1.2) d) ζ (bondVariation b e)) 0
        (bondVariation b' e') = fderiv ℝ (fderiv ℝ haarLogRatio) (w d.1.1 d.1.2)
          (toImaginaryCLM (bondVariation b' e' d)) (toImaginaryCLM (bondVariation b e d)) := by
    rw [LineCalculus.second_fderiv_apply_const ((hterm d).of_le (by norm_num))]
    simpa only [map_zero, add_zero, bondProjection, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using
      LineCalculus.second_fderiv_comp_affine (w d.1.1 d.1.2)
        (bondProjection d) ((hs d).of_le (by norm_num)) (bondVariation b' e') (bondVariation b e)
  constructor
  · rw [hf1, Fintype.sum_eq_single b]
    · have h := (hH _ (hwb b)).2.1 (toImaginaryCLM e); rw [norm_toImaginaryCLM] at h
      simpa [hfirst, bondProjection, bondVariation] using h
    · intro d hd; simp [hfirst, bondProjection, bondVariation, Pi.single_eq_of_ne hd]
  · rw [hf2, Fintype.sum_eq_single b]
    · rw [hsecond]; by_cases h : b = b'
      · subst b'; have hb := (hH _ (hwb b)).2.2 (toImaginaryCLM e) (toImaginaryCLM e')
        rw [LineCalculus.second_fderiv_apply_const ((hH _ (hwb b)).1.of_le (by norm_num))] at hb
        rw [norm_toImaginaryCLM, norm_toImaginaryCLM] at hb; simpa [bondVariation] using hb
      · simp [h, bondVariation, Pi.single_eq_of_ne h]
    · intro d hd; rw [hsecond]; simp [bondVariation, Pi.single_eq_of_ne hd]
end YangMills.Construction.ColdStepAtMirrorFrames.HaarExcessSum

open scoped Topology
open YangMills.Construction.BlockAverages
namespace YangMills.Construction.ColdStepAtMirrorFrames.RemainderExponent
variable {F : BlockFrame}
open HessianConvexity (ChordBond)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem affineCombination_three_derivs {g₁ g₂ g₃ : P → ℝ} (c₀ c₁ c₂ c₃ : ℝ) (h₁ : ContDiffAt ℝ 3 g₁ 0)
    (h₂ : ContDiffAt ℝ 3 g₂ 0) (h₃ : ContDiffAt ℝ 3 g₃ 0) (u v : P) :
    ContDiffAt ℝ 3 (fun ζ => c₀ + c₁ * g₁ ζ + c₂ * g₂ ζ + c₃ * g₃ ζ) 0 ∧
    fderiv ℝ (fun ζ => c₀ + c₁ * g₁ ζ + c₂ * g₂ ζ + c₃ * g₃ ζ) 0 u =
      c₁ * fderiv ℝ g₁ 0 u + c₂ * fderiv ℝ g₂ 0 u + c₃ * fderiv ℝ g₃ 0 u ∧
    fderiv ℝ (fun ζ => fderiv ℝ (fun ξ => c₀ + c₁ * g₁ ξ + c₂ * g₂ ξ + c₃ * g₃ ξ) ζ u) 0 v =
      c₁ * fderiv ℝ (fun ζ => fderiv ℝ g₁ ζ u) 0 v + c₂ * fderiv ℝ (fun ζ => fderiv ℝ g₂ ζ u) 0 v +
        c₃ * fderiv ℝ (fun ζ => fderiv ℝ g₃ ζ u) 0 v := by
  have hd {g : P → ℝ} (hg : ContDiffAt ℝ 3 g 0) := LineCalculus.eventually_differentiable (hg.of_le (by norm_num))
  have hfs (ζ) (d₁ : DifferentiableAt ℝ g₁ ζ) (d₂ : DifferentiableAt ℝ g₂ ζ) (d₃ : DifferentiableAt ℝ g₃ ζ) :=
    ((((d₁.hasFDerivAt.const_mul c₁).const_add c₀).add (d₂.hasFDerivAt.const_mul c₂)).add
      (d₃.hasFDerivAt.const_mul c₃)).fderiv
  have hgd {g : P → ℝ} (hg : ContDiffAt ℝ 3 g 0) : DifferentiableAt ℝ (fun ζ => fderiv ℝ g ζ u) 0 :=
    (LineCalculus.hasFDerivAt_fderiv_of_contDiffAt_two (hg.of_le (by norm_num))).differentiableAt.clm_apply
      (differentiableAt_const u)
  refine ⟨((contDiffAt_const.add (contDiffAt_const.mul h₁)).add (contDiffAt_const.mul h₂)).add
      (contDiffAt_const.mul h₃), congrArg (fun L : P →L[ℝ] ℝ => L u)
        (hfs 0 (hd h₁).self_of_nhds (hd h₂).self_of_nhds (hd h₃).self_of_nhds), ?_⟩
  have he : (fun ζ => fderiv ℝ (fun ξ => c₀ + c₁ * g₁ ξ + c₂ * g₂ ξ + c₃ * g₃ ξ) ζ u) =ᶠ[𝓝 (0 : P)]
      fun ζ => c₁ * fderiv ℝ g₁ ζ u + c₂ * fderiv ℝ g₂ ζ u + c₃ * fderiv ℝ g₃ ζ u := by
    filter_upwards [hd h₁, hd h₂, hd h₃] with ζ d₁ d₂ d₃ using
      congrArg (fun L : P →L[ℝ] ℝ => L u) (hfs ζ d₁ d₂ d₃)
  rw [he.fderiv_eq]
  exact congrArg (fun L : P →L[ℝ] ℝ => L v)
    ((((hgd h₁).hasFDerivAt.const_mul c₁).add ((hgd h₂).hasFDerivAt.const_mul c₂)).add
      ((hgd h₃).hasFDerivAt.const_mul c₃)).fderiv
theorem readInChart_add {E : Type} (G : F.GaugeField F.depth → E)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) (η ζ : StepVariable (finiteCells F)) :
    readInChart G w V (η + ζ) = readInChart G (HessianConvexity.shiftedCoords w η) V ζ := by
  unfold readInChart; congr 2; funext x i
  simp only [HessianConvexity.shiftedCoords, HessianConvexity.stepCoordinates_add, add_assoc]
theorem haarExcessSum_add (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (η ζ : StepVariable (finiteCells F)) :
    haarExcessSum w (η + ζ) = haarExcessSum (HessianConvexity.shiftedCoords w η) ζ := by
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [HessianConvexity.shiftedCoords, HessianConvexity.stepCoordinates_add, add_assoc]
theorem sum_chordBonds_exp_le {γ S : ℝ} (z : F.Site F.depth) (hS : ∀ A : Finset (F.Site F.depth), ∑ u ∈ A,
    Real.exp (-(γ * siteSupDist z u)) ≤ S) : ∑ b : ChordBond F, Real.exp (-(γ * siteSupDist z b.1.1)) ≤ 4 * S := by
  set φ : F.Site F.depth × Fin 4 → ℝ := fun b => Real.exp (-(γ * siteSupDist z b.1)) with hφ
  refine (Finset.sum_coe_sort (chordBonds (finiteCells F)) φ).trans_le ?_
  set A : Finset (F.Site F.depth) := (chordBonds (finiteCells F)).image Prod.fst with hA
  have hsub : chordBonds (finiteCells F) ⊆ A ×ˢ (Finset.univ : Finset (Fin 4)) := fun b hb =>
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hb, Finset.mem_univ _⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (f := φ) (fun _ _ _ => (Real.exp_pos _).le)).trans ?_
  simpa [Finset.sum_product, hφ, ← Finset.mul_sum] using mul_le_mul_of_nonneg_left (hS A) (by norm_num : (0 : ℝ) ≤ 4)
theorem kernel_row_sum_le {L : ℕ} {κ δ Cg CH Cr E S6 S3 : ℝ}
    (hL : Odd F.blockSide) (hFL : F.blockSide = L) (hLb : 2 ^ 40 ≤ L)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hδ : δ = κ / 2 ^ 10) (hCg : 0 ≤ Cg) (hCH : 0 ≤ CH) (hCr : 0 ≤ Cr) (hE : 0 ≤ E)
    (hS6 : ∀ (z : F.Site F.depth) (A : Finset (F.Site F.depth)), ∑ u ∈ A, Real.exp (-(δ / 6 * siteSupDist z u)) ≤ S6)
    (hS3 : ∀ (z : F.Site F.depth) (A : Finset (F.Site F.depth)),
      ∑ u ∈ A, Real.exp (-(δ / 3 * siteSupDist z u)) ≤ S3) (hS3n : 0 ≤ S3) (b : ChordBond F) :
    ∑ b' : ChordBond F, ((if siteSupDist b.1.1 b'.1.1 ≤ 10 * L then Cg else 0) +
        (if b = b' then CH else 0) + Cr * E * expansionDecayKernel F δ b b') *
        Real.exp (2 * κ * chordBondDist F b b') ≤
      ((Cg + CH) * Real.exp (δ / 3 * (10 * L)) + Cr * E * S3) * Real.exp 2 * (4 * S6) := by
  have hLr : (2 : ℝ) ^ 40 ≤ L := by exact_mod_cast hLb
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hLr
  have hdist (b' : ChordBond F) : chordBondDist F b b' ≤ (siteSupDist b.1.1 b'.1.1 : ℝ) / L + 1 := by
    have h1 : (F.blockSide : ℝ) * chordBondDist F b b' ≤ siteSupDist b.1.1 b'.1.1 + (F.blockSide : ℝ) := by
      unfold chordBondDist; exact_mod_cast blockSide_mul_cellSupDist_enclosingCell_le hL b.1.1 b'.1.1
    rw [hFL] at h1; rwa [div_add_one hLpos.ne', le_div_iff₀ hLpos, mul_comm]
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hrate : 2 * κ / L ≤ δ / 6 := by
    rw [hδ, div_le_iff₀ hLpos]; linarith only [hκ0, mul_le_mul_of_nonneg_left hLr hκ0.le]
  -- A common exponential envelope handles the finite-range, diagonal and expansion terms.
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_chordBonds_exp_le (F := F) b.1.1 (hS6 b.1.1)) (by positivity))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b' _ => ?_
  let d := (siteSupDist b.1.1 b'.1.1 : ℝ); have hd : 0 ≤ d := Nat.cast_nonneg _
  have hlocal : (if siteSupDist b.1.1 b'.1.1 ≤ 10 * L then Cg else 0) + (if b = b' then CH else 0) ≤
      (Cg + CH) * Real.exp (δ / 3 * (10 * L)) * Real.exp (-(δ / 3 * d)) := by
    by_cases hc : siteSupDist b.1.1 b'.1.1 ≤ 10 * L
    · rw [if_pos hc, mul_assoc, ← Real.exp_add]
      have hclose : d ≤ 10 * (L : ℝ) := by unfold d; exact_mod_cast hc
      refine (add_le_add le_rfl (show (if b = b' then CH else 0) ≤ CH by split_ifs <;> first | exact le_rfl | exact hCH)).trans ?_
      exact le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left hclose hδ0.le]))
    · have hne : b ≠ b' := by
        rintro rfl; exact hc (by simp [siteSupDist])
      rw [if_neg hc, if_neg hne, add_zero]; positivity
  have hexp : expansionDecayKernel F δ b b' ≤ S3 * Real.exp (-(δ / 3 * d)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (hS3 b.1.1 (sitesOfCells (finiteCells F) F.depth)) (Real.exp_pos _).le)
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun y _ => ?_
    rw [← Real.exp_add, Real.exp_le_exp, FlatResponseSums.siteSupDist_comm b.1.1 y]
    unfold d; linarith only [mul_nonneg hδ0.le (Nat.cast_nonneg (siteSupDist y b'.1.1) : (0 : ℝ) ≤ _)]
  have hweight : Real.exp (-(δ / 3 * d)) * Real.exp (2 * κ * chordBondDist F b b') ≤
      Real.exp 2 * Real.exp (-(δ / 6 * d)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h1 : 2 * κ * chordBondDist F b b' ≤ 2 * κ * (d / L + 1) := mul_le_mul_of_nonneg_left (hdist b') (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hrate hd
    rw [div_mul_eq_mul_div, mul_div_assoc] at h2; linarith only [h1, h2, hκ1]
  refine le_trans (mul_le_mul_of_nonneg_right (add_le_add hlocal
    (mul_le_mul_of_nonneg_left hexp (show 0 ≤ Cr * E by positivity))) (Real.exp_pos _).le) ?_
  rw [← mul_assoc (Cr * E), ← add_mul, mul_assoc, mul_assoc _ (Real.exp 2)]
  exact mul_le_mul_of_nonneg_left hweight (by positivity)
/-- The same Hessian kernel and first-derivative bound work for every coupling above the threshold. -/
theorem uniformRemainderExponentBounds (hFr : FrameBoundsEventually)
    (hG : GapTermsChartBounds) (hH : HaarLogRatioNearZero) (hR : ChartSecondDerivBound) (hM : ChartShiftLipschitz)
    (hS : ExpDecaySumBounded) : UniformRemainderExponentBounds := by
  choose! Cgf hCgf using hG
  choose! Sf hSf using hS
  obtain ⟨CH, hCH, hH⟩ := HaarExcessSum.haarExcessSumDiagonalBounds hH
  obtain ⟨Cr, hCr, hR⟩ := SeriesExpansionTerms.expansionTermsChartBounds_holds hR
  let Mrow : StepParameters → ℝ := fun T =>
    ((Cgf T.L + CH) * Real.exp (T.decayRate / 3 * (10 * T.L)) + Cr * T.E * Sf (T.decayRate / 3)) *
      Real.exp 2 * (4 * Sf (T.decayRate / 6))
  let Msl : StepParameters → ℝ := fun T => Cgf T.L + CH + Cr * T.E * Sf T.decayRate
  let Y : StepParameters → ℝ := fun T => max (16 * Mrow T / T.chainParams.lam) (4 * (Msl T + 1) ^ 2 / T.chainParams.lam)
  have hfloor : EventuallyInParameters fun T => Y T ≤ T.coupling := fun a _ =>
    ⟨0, fun L _ _ c _ => ⟨0, fun Ct _ => ⟨1, one_pos, fun κ _ _ => ⟨1, one_pos, fun η₃ _ _ _ =>
      ⟨0, fun nss _ => ⟨1, one_pos, fun σ _ _ p _ => ⟨0, fun Cs _ E _ => ⟨0, fun n₀ _ =>
        ⟨0, fun CE _ => ⟨Y ⟨a, L, c, Ct, κ, η₃, nss, σ, p, Cs, E, n₀, CE, 0⟩,
          fun y₁ hy => hy⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  apply EventuallyInParameters.mono_ordered (EventuallyInParameters.and hFr hfloor)
  rintro T hT ⟨hfr, hY⟩; obtain ⟨Cf, C, _, _, _, _, hL40, hn64, hκ1, hσ1, _, _, _, hy1, hay, _⟩ := hfr
  have hOdd : Odd T.L := hT.odd_L; have hκ0 : 0 < T.κ := hT.κ_pos
  have hρ0 : 0 < T.ballRadius := div_pos (hT.σ_pos : 0 < T.σ) (by norm_num)
  have hδ0 : 0 < T.decayRate := div_pos hκ0 (by norm_num)
  have hE0 : 0 ≤ T.E := by linarith [hT.one_le_E]
  have hlam : 0 < T.chainParams.lam := hT.chain_admissible.positivity.2.2.1
  have ha0 : 0 < T.a := by linarith [hT.one_le_a]
  obtain ⟨hCg0, hGt⟩ := hCgf T.L hOdd; refine ⟨Msl T, Mrow T, ?_, ?_, ?_⟩
  · have hSδ := (hSf T.decayRate hδ0).1
    dsimp only [Msl]; positivity
  · have hS6 := (hSf (T.decayRate / 6) (by positivity)).1
    have hS3 := (hSf (T.decayRate / 3) (by positivity)).1
    dsimp only [Mrow]; positivity
  intro t x f F V w ν hx hrow hF hp hν0 hν1
  have hA : 2 ≤ T.a * x := hay.trans (mul_le_mul_of_nonneg_left hx ha0.le); have hFL := hF.1
  have hside : ∀ i, 2 ≤ F.extent i := IsCubicTopTorus.extent_ge hF (by omega)
  have hLpos : 0 < T.L := hOdd.pos; have hLr : (0 : ℝ) < T.L := by exact_mod_cast hLpos
  have hlow := CentredExpansionNearUniformTopProof.isCubicTorusAbove_of_isCubicTopTorus hLpos hF
  have hOddF : Odd F.blockSide := hFL ▸ hOdd
  have hshifted := HessianConvexity.shiftedCoords_bounds hT hM hOddF hp
  have hsz (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) (b)
      (hb : b ∈ chordBonds (finiteCells F)) : ‖HessianConvexity.shiftedCoords w η b.1 b.2‖ ≤ 1 := by
    refine ((hshifted η hη).1 b.1 b.2).trans ((hp.small b hb).trans ?_)
    rw [div_le_one (by positivity)]; linarith [(show (1 : ℝ) ≤ T.L by exact_mod_cast hLpos)]
  have hcon (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) (c : F.Site F.top × Fin 4)
      (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) (hh : h ∈ centredCube T.L) :
        ‖contourHolonomyDefect (chartedField (HessianConvexity.shiftedCoords w η) V) V c h π - 1‖ ≤ 1 / 2 := by
    have h1 := (hM F V w η T.ballRadius hOddF hη hρ0.le).2.2 c h π (hFL ▸ hh)
    rw [hFL] at h1; exact h1.trans (hp.contour_near_one c h π hh)
  set A : ℝ := T.a * x with hAd
  have Gt := fun η hη => hGt F V (HessianConvexity.shiftedCoords w η) A hFL hside hA (hsz η hη) (hcon η hη)
  have Ht := fun η hη => hH F (HessianConvexity.shiftedCoords w η) (hsz η hη)
  have Rt := fun η hη => hR T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f F V (HessianConvexity.shiftedCoords w η)
    hδ0.le hE0 hrow hlow (hsz η hη) (hshifted η hη).2
  set c₀ : ℝ := -(x * chartedEnergyAt T.a w V 0) with hc₀
  have hform (η) : exponentMinusEnergy T.a x w f ν V η = c₀ + (-1) * readInChart (gapExcessSum A) w V η +
      (-1) * haarExcessSum w η + (-ν) * readInChart (centredExpansionSum f) w V η := by
    unfold exponentMinusEnergy exponentInChart; exact hc₀.symm ▸ (by ring)
  have hshift (η : StepVariable (finiteCells F)) : (fun ζ => exponentMinusEnergy T.a x w f ν V (η + ζ)) =
      fun ζ => c₀ + (-1) * readInChart (gapExcessSum A) (HessianConvexity.shiftedCoords w η) V ζ +
        (-1) * haarExcessSum (HessianConvexity.shiftedCoords w η) ζ +
        (-ν) * readInChart (centredExpansionSum f) (HessianConvexity.shiftedCoords w η) V ζ := funext fun ζ => by
    rw [hform, readInChart_add, readInChart_add, haarExcessSum_add]
  have hlin := fun (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) (u v : StepVariable
    (finiteCells F)) => affineCombination_three_derivs c₀ (-1) (-1) (-ν) (Gt η hη).1 (Ht η hη).1 (Rt η hη).1 u v
  have combine {u v w U V W : ℝ} (hu : |u| ≤ U) (hv : |v| ≤ V) (hw : |w| ≤ W) :
      |(-1) * u + (-1) * v + (-ν) * w| ≤ U + V + W := by
    refine (abs_add_three _ _ _).trans ?_
    rw [neg_one_mul, neg_one_mul, abs_neg, abs_neg, abs_mul, abs_neg, abs_of_nonneg hν0]
    exact add_le_add (add_le_add hu hv) ((mul_le_of_le_one_left (abs_nonneg w) hν1).trans hw)
  refine ⟨fun b b' => (if siteSupDist b.1.1 b'.1.1 ≤ 10 * T.L then Cgf T.L else 0) +
    (if b = b' then CH else 0) + Cr * T.E * expansionDecayKernel F T.decayRate b b', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b b'
    have h1 : 0 ≤ expansionDecayKernel F T.decayRate b b' := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    have h2 : 0 ≤ if siteSupDist b.1.1 b'.1.1 ≤ 10 * T.L then Cgf T.L else 0 := by
      split_ifs <;> linarith
    suffices h3 : 0 ≤ if b = b' then CH else 0 by positivity
    · split_ifs <;> linarith
  · intro b b'
    have h1 : expansionDecayKernel F T.decayRate b b' = expansionDecayKernel F T.decayRate b' b := by
      unfold expansionDecayKernel; refine Finset.sum_congr rfl fun y _ => ?_
      rw [FlatResponseSums.siteSupDist_comm b.1.1 b'.1.1]; congr 3; ring
    simp only [h1, FlatResponseSums.siteSupDist_comm b.1.1 b'.1.1, eq_comm]
  · intro η hη; apply Calculus.contDiffAt_of_comp_add_left
    rw [hshift]; exact (hlin η hη 0 0).1
  · intro η hη b b' e e'; have hη' (b) : ‖η b‖ ≤ T.ballRadius := (hη b).le
    obtain ⟨_, _, hsec⟩ := hlin η hη' (bondVariation b e) (bondVariation b' e')
    have e1 : secondDerivAlong (exponentMinusEnergy T.a x w f ν V) η (bondVariation b e)
        (bondVariation b' e') = fderiv ℝ (fun ζ => fderiv ℝ (fun ξ => exponentMinusEnergy T.a x w f ν V (η + ξ)) ζ
          (bondVariation b e)) 0 (bondVariation b' e') := (HessianConvexity.fderiv_fderiv_comp_add_left_zero _ η _ _).symm
    rw [e1, hshift, hsec]; have g1 := ((Gt η hη').2 b b' e e').2
    simpa only [add_mul] using combine g1 (((Ht η hη').2 b b' e e').2) (((Rt η hη').2 b b' e e').2)
  · intro b; have hS6 := (hSf (T.decayRate / 6) (by positivity)).2
    have hS3 := (hSf (T.decayRate / 3) (by positivity))
    have h1 := kernel_row_sum_le (L := T.L) (κ := T.κ) (δ := T.decayRate) (Cg := Cgf T.L) (CH := CH)
      (Cr := Cr) (E := T.E) (S6 := Sf (T.decayRate / 6)) (S3 := Sf (T.decayRate / 3)) hOddF hFL hL40 hκ0 hκ1
      rfl hCg0.le hCH.le hCr.le hE0
      (fun z A' => hS6 F F.depth z A') (fun z A' => hS3.2 F F.depth z A') hS3.1.le b
    refine h1.trans (le_min le_rfl ?_)
    have h2 : 16 * Mrow T / T.chainParams.lam ≤ x := ((le_max_left _ _).trans hY).trans hx
    rw [div_le_iff₀ hlam] at h2; change Mrow T ≤ _; linarith
  · intro η h0 b e; obtain ⟨_, hfst, _⟩ := hlin η h0 (bondVariation b e) (bondVariation b e)
    have e1 : bondPartialDeriv (exponentMinusEnergy T.a x w f ν V) b η e =
        fderiv ℝ (fun ζ => exponentMinusEnergy T.a x w f ν V (η + ζ)) 0 (bondVariation b e) := by
      rw [HessianConvexity.fderiv_comp_add_left_zero_apply]; rfl
    rw [e1, hshift, hfst]
    have g1 := ((Gt η h0).2 b b e e).1; have h1 := ((Ht η h0).2 b b e e).1
    have r1 := ((Rt η h0).2 b b e e).1
    have hsum : ∑ y ∈ sitesOfCells (finiteCells F) F.depth,
        Real.exp (-(T.decayRate * (siteSupDist y b.1.1 : ℝ))) ≤ Sf T.decayRate := by
      have := (hSf T.decayRate hδ0).2 F F.depth b.1.1 (sitesOfCells (finiteCells F) F.depth)
      simpa only [FlatResponseSums.siteSupDist_comm b.1.1] using this
    have hr1 : |fderiv ℝ (readInChart (centredExpansionSum f) (HessianConvexity.shiftedCoords w η) V) 0 (bondVariation b e)| ≤
        Cr * T.E * Sf T.decayRate * ‖e‖ := r1.trans (by
      have : 0 ≤ Cr * T.E := by positivity
      gcongr)
    have hsl : Msl T + 1 ≤ Real.sqrt (x * T.chainParams.lam / 4) := by
      have h2 : 4 * (Msl T + 1) ^ 2 / T.chainParams.lam ≤ x := ((le_max_right _ _).trans hY).trans hx
      rw [div_le_iff₀ hlam] at h2; exact Real.le_sqrt_of_sq_le (by linarith)
    refine le_trans (b := Msl T * ‖e‖) ?_ (mul_le_mul_of_nonneg_right
      (le_min le_rfl (by linarith only [hsl])) (norm_nonneg _))
    simpa only [Msl, add_mul] using combine g1 h1 hr1

theorem remainderExponentBounds (hU : UniformRemainderExponentBounds) : RemainderExponentBounds := by
  apply EventuallyInParameters.mono hU; rintro T ⟨M, N, _, _, h⟩ t x f F V w ν hx hrow hF hp hν0 hν1
  obtain ⟨K, hK, hsymm, hreg, hHess, hsum, hslope⟩ := h t x f F V w ν hx hrow hF hp hν0 hν1
  exact ⟨K, hK, hsymm, hreg, hHess, fun b => (hsum b).trans (min_le_right N _), fun η hη b e =>
    (hslope η hη b e).trans (mul_le_mul_of_nonneg_right (min_le_right M _) (norm_nonneg e))⟩
end YangMills.Construction.ColdStepAtMirrorFrames.RemainderExponent
end
end
namespace YangMills.Construction.ColdStepAtMirrorFrames.ChartEnergyRows
open YangMills.Construction.BlockAverages
variable {F : BlockFrame}
theorem decay_mul_exp_sub_one_le {δ₁ κ d s γ L : ℝ} (hδ : 0 < δ₁) (hκ : 0 < κ) (hκ₀ : κ ≤ δ₁ / 4)
    (hd : 0 ≤ d) (hL : 0 < L) (hγ : γ = δ₁ / (4 * L)) (hs : s ≤ L * (d + 1)) :
    Real.exp (-(δ₁ * d)) * (Real.exp (2 * κ * d) - 1) ≤ κ * (8 / δ₁ * Real.exp (δ₁ / 4)) * Real.exp (-(γ * s)) := by
  have hscale : γ * s ≤ δ₁ / 4 * (d + 1) := by
    rw [hγ]
    calc δ₁ / (4 * L) * s ≤ δ₁ / (4 * L) * (L * (d + 1)) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by field_simp
  have h := LinearAlgebra.DecayingInverse.exp_increment (a := 2 * κ) (b := δ₁ / 4)
    (x := d) (w := -(δ₁ * d)) (z := δ₁ / 4 + -(γ * s)) (by positivity) (by positivity) hd
    (by nlinarith [mul_le_mul_of_nonneg_right hκ₀ hd])
  rw [Real.exp_add, show 2 * κ / (δ₁ / 4) = κ * (8 / δ₁) by field_simp <;> ring] at h
  convert h using 1 <;> ring
theorem chartEnergyHessianRowsEventually_of (hK : ChartEnergyDerivBounds) (hS : ExpDecaySumBounded) :
    ChartEnergyHessianRowsEventually := fun a ha => by
  refine ⟨2 ^ 40, fun L hL hL0 c hc => ?_⟩
  obtain ⟨C, hC, hder⟩ := hK a L c ha hL hL0 hc
  have hδ₁ : 0 < c.δ₁ := hc.positivity.1; have hlam : 0 < c.lam := hc.positivity.2.2.1
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL.pos
  set γ : ℝ := c.δ₁ / (4 * L) with hγ; obtain ⟨S, hSpos, hSb⟩ := hS γ (by positivity)
  set Q : ℝ := C * (8 / c.δ₁ * Real.exp (c.δ₁ / 4)) * (4 * S) with hQ
  set γ₂ : ℝ := c.δ₁ / L with hγ₂; obtain ⟨S₂, hS₂pos, hS₂b⟩ := hS γ₂ (by positivity)
  refine ⟨C * Real.exp c.δ₁ * (4 * S₂), fun Ct hCt => ?_⟩
  refine ⟨min (c.δ₁ / 4) (c.lam / (16 * Q)), lt_min (by positivity) (by positivity), fun κ hκ hκ₀ => ?_⟩
  refine ⟨1, one_pos, fun η₃ _ _ _ => ⟨0, fun nss _ => ⟨1, one_pos, fun σ _ _ p _ =>
    ⟨0, fun Cs _ E _ => ⟨0, fun n₀ _ => ⟨0, fun CE _ => ⟨0, fun y₁ _ => ?_⟩⟩⟩⟩⟩⟩⟩
  intro F V hF; have hFL : F.blockSide = L := hF.1; have hOddF : Odd F.blockSide := hFL ▸ hL
  refine ⟨fun b b' => C * Real.exp (-(c.δ₁ * chordBondDist F b b')), @fun b b' => ?_, ?_, ?_, ?_⟩
  · change C * Real.exp (-(c.δ₁ * chordBondDist F b b')) = C * Real.exp (-(c.δ₁ * chordBondDist F b' b))
    rw [(frameChord_pseudoMetric (F := F)).symm b b']
  · intro w hw
    have hzero : shiftCoordinates w (0 : StepVariable (finiteCells F)) = w := by
      funext x i
      have hz : stepCoordinates (0 : StepVariable (finiteCells F)) x i = 0 := (stepCoordinateMap _ x i).map_zero
      simp [shiftCoordinates, hz]
    have h := hder F w 0 V hF (hzero.symm ▸ hw); exact ⟨h.1, h.2.2.1⟩
  · intro b
    have hterm (b' : FrameChordBond F) : C * Real.exp (-(c.δ₁ * chordBondDist F b b')) *
        (Real.exp (2 * κ * chordBondDist F b b') - 1) ≤ C * (κ * (8 / c.δ₁ * Real.exp (c.δ₁ / 4))) *
          Real.exp (-(γ * siteSupDist b.1.1 b'.1.1)) := by
      have hup := hFL ▸ SiteCellDistance.siteSupDist_le_blockSide hOddF b.1.1 b'.1.1
      have h1 := decay_mul_exp_sub_one_le (s := siteSupDist b.1.1 b'.1.1) hδ₁ hκ (hκ₀.trans (min_le_left _ _))
        (Nat.cast_nonneg _ : (0 : ℝ) ≤ chordBondDist F b b') hLr hγ hup
      rw [mul_assoc]
      calc _ ≤ C * (κ * (8 / c.δ₁ * Real.exp (c.δ₁ / 4)) * Real.exp (-(γ * siteSupDist b.1.1 b'.1.1))) :=
            mul_le_mul_of_nonneg_left h1 hC.le
        _ = _ := by ring
    have hsum := RemainderExponent.sum_chordBonds_exp_le (F := F) b.1.1 fun A => hSb F F.depth b.1.1 A
    have hκq : κ * Q ≤ c.lam / 16 := by
      have h1 : κ ≤ c.lam / (16 * Q) := hκ₀.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    calc _ ≤ ∑ b' : FrameChordBond F, C * (κ * (8 / c.δ₁ * Real.exp (c.δ₁ / 4))) *
          Real.exp (-(γ * siteSupDist b.1.1 b'.1.1)) := Finset.sum_le_sum fun b' _ => hterm b'
      _ = C * (κ * (8 / c.δ₁ * Real.exp (c.δ₁ / 4))) *
          ∑ b' : FrameChordBond F, Real.exp (-(γ * siteSupDist b.1.1 b'.1.1)) := by rw [Finset.mul_sum]
      _ ≤ C * (κ * (8 / c.δ₁ * Real.exp (c.δ₁ / 4))) * (4 * S) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = κ * Q := by rw [hQ]; ring
      _ ≤ _ := hκq
  · intro b
    have hterm (b' : FrameChordBond F) : C * Real.exp (-(c.δ₁ * chordBondDist F b b')) ≤
        C * Real.exp c.δ₁ * Real.exp (-(γ₂ * siteSupDist b.1.1 b'.1.1)) := by
      have hup := hFL ▸ SiteCellDistance.siteSupDist_le_blockSide hOddF b.1.1 b'.1.1
      have hup' : (siteSupDist b.1.1 b'.1.1 : ℝ) ≤ L * (chordBondDist F b b' + 1) := hup
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hC.le
      rw [← Real.exp_add, Real.exp_le_exp, hγ₂]
      have h1 : c.δ₁ / L * siteSupDist b.1.1 b'.1.1 ≤ c.δ₁ / L * (L * (chordBondDist F b b' + 1)) :=
        mul_le_mul_of_nonneg_left hup' (by positivity)
      suffices h2 : c.δ₁ / L * (L * (chordBondDist F b b' + 1)) = c.δ₁ * (chordBondDist F b b' + 1) by nlinarith
      · field_simp
    have hsum := RemainderExponent.sum_chordBonds_exp_le (F := F) b.1.1 fun A => hS₂b F F.depth b.1.1 A
    calc _ ≤ ∑ b' : FrameChordBond F, C * Real.exp c.δ₁ * Real.exp (-(γ₂ * siteSupDist b.1.1 b'.1.1)) :=
          Finset.sum_le_sum fun b' _ => hterm b'
      _ = C * Real.exp c.δ₁ * ∑ b' : FrameChordBond F, Real.exp (-(γ₂ * siteSupDist b.1.1 b'.1.1)) := by
          rw [Finset.mul_sum]
      _ ≤ C * Real.exp c.δ₁ * (4 * S₂) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ _ := hCt
end YangMills.Construction.ColdStepAtMirrorFrames.ChartEnergyRows

noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames.ChartSecondDeriv
open scoped Quaternion Topology
open BlockAverages
open ExponentConvexity (imaginaryCLM imaginaryCLM_apply norm_imaginaryCLM)
variable {F : BlockFrame}
def rotateGaugeBy (W : F.GaugeField F.depth) (p : FrameChordBond F → imaginaryQuaternions) :
    F.GaugeField F.depth := leftTranslate (extendByZero p) W
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem bondDeriv_single_eq {G : F.GaugeField F.depth → E} {W : F.GaugeField F.depth}
    (hG : ContDiffThreeAlongBonds G W) (b : FrameChordBond F) (X : imaginaryQuaternions) : bondDeriv G W ![b.1] ![X] =
    fderiv ℝ (fun p : FrameChordBond F → imaginaryQuaternions => G (rotateGaugeBy W p)) 0 (Pi.single b X) := by
  have h := (formCompositionJet_holds E F F.depth (chordBonds (finiteCells F)) G W hG).2.1 1 ![b] ![X] (by decide)
  have he : (fun l => (![b] l).1) = ![b.1] := by funext l; fin_cases l; rfl
  rw [iteratedFDeriv_one_apply, he] at h; exact h.symm
theorem bondDeriv_pair_eq {G : F.GaugeField F.depth → E} {W : F.GaugeField F.depth}
    (hG : ContDiffThreeAlongBonds G W) (b b' : FrameChordBond F) (X X' : imaginaryQuaternions) :
    bondDeriv G W ![b.1, b'.1] ![X, X'] = fderiv ℝ (fderiv ℝ fun p : FrameChordBond F →
    imaginaryQuaternions => G (rotateGaugeBy W p)) 0 (Pi.single b X) (Pi.single b' X') := by
  have h := (formCompositionJet_holds E F F.depth (chordBonds (finiteCells F)) G W hG).2.1
    2 ![b, b'] ![X, X'] (by decide)
  have he : (fun l => (![b, b'] l).1) = ![b.1, b'.1] := by funext l; fin_cases l <;> rfl
  rw [iteratedFDeriv_two_apply, he] at h; exact h.symm
theorem exists_norm_eq_one : ∃ Z : imaginaryQuaternions, ‖Z‖ = 1 := ⟨imaginaryCLM (EuclideanSpace.single 0 1), by
  rw [norm_imaginaryCLM]
  simp⟩
theorem norm_bondDeriv_pair_le {G : F.GaugeField F.depth → E} {W : F.GaugeField F.depth}
    (hG : ContDiffThreeAlongBonds G W) {b b' : FrameChordBond F} {B : ℝ}
    (h : ∀ Z Z' : imaginaryQuaternions, ‖Z‖ = 1 → ‖Z'‖ = 1 → ‖bondDeriv G W ![b.1, b'.1] ![Z, Z']‖ ≤ B)
    (Y Y' : imaginaryQuaternions) : ‖bondDeriv G W ![b.1, b'.1] ![Y, Y']‖ ≤ B * ‖Y‖ * ‖Y'‖ := by
  refine UnitSphereBounds.norm_le_two_of_smul (g := fun X X' => bondDeriv G W ![b.1, b'.1] ![X, X']) ?_ h Y Y'
  intro r r' X X'
  rw [bondDeriv_pair_eq hG, bondDeriv_pair_eq hG, Pi.single_smul, Pi.single_smul, map_smul,
    map_smul, smul_apply, smul_smul, mul_comm]
section Derivatives
variable {τ : FrameChordBond F → imaginaryQuaternions → imaginaryQuaternions}
private def slot (b : FrameChordBond F) : StepVariable (finiteCells F) →L[ℝ] imaginaryQuaternions :=
  imaginaryCLM.comp (ContinuousLinearMap.proj (φ := fun _ : FrameChordBond F => BondVector) b)
private abbrev bondwiseFamily (τ : FrameChordBond F → imaginaryQuaternions → imaginaryQuaternions) :=
  FlowDerivative.bondMotion τ slot
-- Near zero, the logarithmic shift and the field rotation agree simultaneously
-- on every chord. Both constructions leave the other bonds fixed.
private theorem chartedField_add_eq_rotateBy (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) (hev : ∀ b : FrameChordBond F, ∀ᶠ z in 𝓝 (0 : imaginaryQuaternions),
      expUnit (w b.1.1 b.1.2 + z) = expUnit (τ b z) * expUnit (w b.1.1 b.1.2)) :
    ∀ᶠ ζ in 𝓝 (0 : StepVariable (finiteCells F)), chartedField (fun x i => w x i + stepCoordinates ζ x i) V =
      rotateGaugeBy (chartedField w V) (bondwiseFamily τ ζ) := by
  classical
  have ht (b : FrameChordBond F) : Filter.Tendsto (slot b) (𝓝 0) (𝓝 0) := by
    simpa using ((slot b).continuous.continuousAt (x := 0)).tendsto
  filter_upwards [Filter.eventually_all.mpr fun b => (ht b).eventually (hev b)] with ζ hζ
  funext x i; by_cases h : (x, i) ∈ chordBonds (finiteCells F)
  · have hnt : ¬ IsAxialTreeBond (x, i) := (Finset.mem_filter.1 h).2; have hb := hζ ⟨(x, i), h⟩
    simp only [slot, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, imaginaryCLM_apply] at hb
    simp [rotateGaugeBy, leftTranslate, extendByZero, stepCoordinates, h, chartedField, hnt,
      bondwiseFamily, FlowDerivative.bondMotion, slot, imaginaryCLM_apply, hb, mul_assoc, mul_ite]
  · simp [rotateGaugeBy, leftTranslate, extendByZero, stepCoordinates, h, chartedField, TorusFields.expUnit_zero]

private theorem fderiv_bondwiseFamily_bondVariation
    (h : ∀ b : FrameChordBond F, ContDiffAt ℝ 3 (τ b) 0) (b : FrameChordBond F) (e : BondVector) :
    fderiv ℝ (bondwiseFamily τ) (0 : StepVariable (finiteCells F)) (bondVariation b e) =
      Pi.single b (fderiv ℝ (τ b) 0 (imaginaryCLM e)) := funext fun d => by
  have hd := FlowDerivative.iteratedFDeriv_bondMotion_apply τ slot h 1 (by decide) ![bondVariation b e] d
  by_cases hdb : d = b <;>
    simpa [iteratedFDeriv_one_apply, slot, bondVariation, Pi.single_apply, bondwiseFamily, hdb] using hd
private theorem fderiv_fderiv_bondwiseFamily_bondVariation
    (h : ∀ b : FrameChordBond F, ContDiffAt ℝ 3 (τ b) 0) (b b' : FrameChordBond F) (e e' : BondVector) :
    fderiv ℝ (fun ζ => fderiv ℝ (bondwiseFamily τ) ζ (bondVariation b e))
        (0 : StepVariable (finiteCells F)) (bondVariation b' e') =
      if b = b' then
        Pi.single b (fderiv ℝ (fun z => fderiv ℝ (τ b) z (imaginaryCLM e)) 0
          (imaginaryCLM e'))
      else 0 := by
  rw [LineCalculus.second_fderiv_apply_const ((FlowDerivative.contDiffAt_bondMotion τ slot h).of_le (by norm_num)),
    LineCalculus.second_fderiv_apply_const ((h b).of_le (by norm_num))]
  funext d
  have hd := FlowDerivative.iteratedFDeriv_bondMotion_apply τ slot h 2 (by decide)
    ![bondVariation b' e', bondVariation b e] d
  by_cases hdb : d = b
  · subst d
    by_cases hbb : b = b' <;> simpa [iteratedFDeriv_two_apply, slot, bondVariation, Pi.single_apply, bondwiseFamily, hbb] using hd
  · split <;> simpa [iteratedFDeriv_two_apply, slot, bondVariation, Pi.single_apply, bondwiseFamily, hdb] using hd
end Derivatives
theorem chartSecondDerivBound_holds : ChartSecondDerivBound := by
  obtain ⟨Ψ, U, M, hopen, hM, hd, hsm, hexp, hzero, hbd, _⟩ := conjugatedExpLogSmooth_holds
  -- The left logarithm is the affine slice (v + z, 0, v) of the same conjugated log.
  let A (v : imaginaryQuaternions) :=
    (ContinuousAffineMap.const ℝ imaginaryQuaternions v + ContinuousAffineMap.id ℝ imaginaryQuaternions).prod
      (ContinuousAffineMap.const ℝ imaginaryQuaternions ((0 : imaginaryQuaternions), v))
  let Θ (p : imaginaryQuaternions × imaginaryQuaternions) := Ψ (A p.1 p.2)
  have hA (v) : A v 0 = diagonalTriple v := by
    change (v + 0, (0 : imaginaryQuaternions), v) = diagonalTriple v; simp [diagonalTriple]
  have hz (v) : Θ (v, 0) = 0 := (congrArg Ψ (hA v)).trans (hzero v)
  have hmem (v) : A v 0 ∈ U := (hA v).symm ▸ hd v; have hs (v) := hsm.contDiffAt (hopen.mem_nhds (hmem v))
  have hev (v) : ∀ᶠ z in 𝓝 (0 : imaginaryQuaternions), expUnit (v + z) = expUnit (Θ (v, z)) * expUnit v := by
    filter_upwards [(A v).continuous.continuousAt.eventually (hopen.mem_nhds (hmem v))] with z hz'
    have h : expUnit (Θ (v, z)) = expUnit (v + z) * expUnit 0 * (expUnit v)⁻¹ := hexp _ hz'
    simp [h, TorusFields.expUnit_zero]
  let C := M + 1
  have hC : 0 < C := by unfold C; positivity
  -- This change of direction depends on the coordinate alone, uniformly across frames.
  let T (v : imaginaryQuaternions) (e : BondVector) := fderiv ℝ (fun z => Θ (v, z)) 0 (imaginaryCLM e)
  refine ⟨C, T, hC, ?_⟩; intro F V w E _ _ G hw hG
  set W : F.GaugeField F.depth := chartedField w V with hW
  set τ : FrameChordBond F → imaginaryQuaternions → imaginaryQuaternions := fun b z => Θ (w b.1.1 b.1.2, z) with hτ
  have hτc (b : FrameChordBond F) : ContDiffAt ℝ 3 (τ b) 0 :=
    (hs (w b.1.1 b.1.2)).comp 0 (A (w b.1.1 b.1.2)).contDiff.contDiffAt
  have hτb (b : FrameChordBond F) (i : ℕ) (hi : i ≤ 2) : ‖iteratedFDeriv ℝ i (τ b) 0‖ ≤ C := by
    let v := w b.1.1 b.1.2
    have hnorm : ‖(A v).contLinear‖ ≤ 1 := by
      simp only [A, ContinuousAffineMap.prod_contLinear, ContinuousAffineMap.add_contLinear,
        ContinuousAffineMap.const_contLinear, zero_add]
      exact ContinuousLinearMap.norm_inl_le_one ℝ _ _
    refine (ScaleDerivatives.norm_iteratedFDeriv_affine_le (n := 3) (f := Ψ) (x := 0) (A v)
      hnorm (hs v) (by omega : i ≤ 3)).trans ?_
    rw [hA]; exact (hbd v i (hw _ b.2) (by omega)).trans (le_add_of_nonneg_right zero_le_one)
  set Φ : (FrameChordBond F → imaginaryQuaternions) → E := fun p => G (rotateGaugeBy W p) with hΦd
  have hΦ : ContDiffAt ℝ 3 Φ 0 := (formCompositionJet_holds E F F.depth (chordBonds (finiteCells F)) G W hG).1
  have hT0 : bondwiseFamily τ (0 : StepVariable (finiteCells F)) = 0 := funext fun b => by
    simp [bondwiseFamily, FlowDerivative.bondMotion, hτ, hz]
  have hΦ' : ContDiffAt ℝ 3 Φ (bondwiseFamily τ (0 : StepVariable (finiteCells F))) := by rwa [hT0]
  have hT := FlowDerivative.contDiffAt_bondMotion τ slot hτc
  have hH : readInChart G w V =ᶠ[𝓝 (0 : StepVariable (finiteCells F))] Φ ∘ bondwiseFamily τ := by
    filter_upwards [chartedField_add_eq_rotateBy (τ := τ) w V (fun b => hev _)] with ζ hζ
    exact congrArg G hζ
  have hcomp := ContDiffAt.comp (0 : StepVariable (finiteCells F)) hΦ' hT
  have hform (b b' : FrameChordBond F) (e e' : BondVector) : ∃ X X' Q : imaginaryQuaternions, X = T (w b.1.1 b.1.2) e ∧
        ‖X‖ ≤ C * ‖e‖ ∧ ‖X'‖ ≤ C * ‖e'‖ ∧ ‖Q‖ ≤ C * ‖e‖ * ‖e'‖ ∧
        fderiv ℝ (readInChart G w V) 0 (bondVariation b e) = bondDeriv G (chartedField w V) ![b.1] ![X] ∧
        fderiv ℝ (fun ζ => fderiv ℝ (readInChart G w V) ζ (bondVariation b e)) 0 (bondVariation b' e') =
          bondDeriv G (chartedField w V) ![b'.1, b.1] ![X', X] +
            if b = b' then bondDeriv G (chartedField w V) ![b.1] ![Q] else 0 := by
   refine ⟨fderiv ℝ (τ b) 0 (imaginaryCLM e), fderiv ℝ (τ b') 0 (imaginaryCLM e'),
     fderiv ℝ (fun z => fderiv ℝ (τ b) z (imaginaryCLM e)) 0 (imaginaryCLM e'), rfl, ?_, ?_, ?_, ?_, ?_⟩
   · simpa only [norm_imaginaryCLM] using (LineCalculus.directions_of_iteratedFDeriv_bound (hτb b)).1 (imaginaryCLM e)
   · simpa only [norm_imaginaryCLM] using (LineCalculus.directions_of_iteratedFDeriv_bound (hτb b')).1 (imaginaryCLM e')
   · rw [LineCalculus.second_fderiv_apply_const ((hτc b).of_le (by norm_num))]
     simpa only [norm_imaginaryCLM, mul_assoc, mul_comm, mul_left_comm] using
       (LineCalculus.directions_of_iteratedFDeriv_bound (hτb b)).2 (imaginaryCLM e') (imaginaryCLM e)
   · have hd1 := hΦ'.differentiableAt (by norm_num)
     rw [hH.fderiv_eq, fderiv_comp _ hd1 (hT.differentiableAt (by norm_num)), bondDeriv_single_eq hG b]
     simp only [ContinuousLinearMap.comp_apply, fderiv_bondwiseFamily_bondVariation hτc, hT0]; rfl
   · have he : (fun ζ => fderiv ℝ (readInChart G w V) ζ (bondVariation b e)) =ᶠ[𝓝 (0 : StepVariable (finiteCells F))]
         fun ζ => fderiv ℝ (Φ ∘ bondwiseFamily τ) ζ (bondVariation b e) := by
       filter_upwards [Filter.EventuallyEq.fderiv (𝕜 := ℝ) hH] with ζ hζ
       rw [hζ]
     rw [he.fderiv_eq, NormNearOne.fderiv_fderiv_comp_apply hΦ' hT, fderiv_bondwiseFamily_bondVariation hτc,
       fderiv_bondwiseFamily_bondVariation hτc, fderiv_fderiv_bondwiseFamily_bondVariation hτc, hT0]
     rw [bondDeriv_pair_eq hG b' b]; congr 1
     if hbb : b = b' then ?pos else simp [hbb]
     · simp only [hbb, if_true]; rw [bondDeriv_single_eq hG b']
  refine ⟨hcomp.congr_of_eventuallyEq hH, ?_, fun B₁ B₂ h1 h2 b b' e e' => ?_⟩
  · intro b e; obtain ⟨X, _, _, hX, hx, _, _, h1, _⟩ := hform b b e e
    rw [← hX]; exact ⟨hx, h1⟩
  obtain ⟨X, X', Q, -, hX, hX', hQ, he1, he2⟩ := hform b b' e e'
  have hs1 (d : FrameChordBond F) (Y : imaginaryQuaternions) :
      ‖bondDeriv G (chartedField w V) ![d.1] ![Y]‖ ≤ B₁ d * ‖Y‖ := by
    refine UnitSphereBounds.norm_le (g := fun Z => bondDeriv G (chartedField w V) ![d.1] ![Z]) (fun r Z => ?_) (h1 d) Y
    rw [bondDeriv_single_eq hG, bondDeriv_single_eq hG, Pi.single_smul, map_smul]
  have hs2 : ‖bondDeriv G (chartedField w V) ![b'.1, b.1] ![X', X]‖ ≤ B₂ b' b * ‖X'‖ * ‖X‖ :=
    norm_bondDeriv_pair_le hG (fun Z Z' hZ hZ' => by simpa using h2 b b' Z' Z hZ' hZ) X' X
  obtain ⟨Z, hZ⟩ := exists_norm_eq_one
  have hB1 (d : FrameChordBond F) : 0 ≤ B₁ d := (norm_nonneg _).trans (h1 d Z hZ)
  have hB2 : 0 ≤ B₂ b' b := (norm_nonneg _).trans (h2 b b' Z Z hZ hZ)
  have ne := norm_nonneg e; have ne' := norm_nonneg e'
  refine ⟨?_, ?_⟩
  · rw [he1]
    calc _ ≤ B₁ b * ‖X‖ := hs1 b X
      _ ≤ B₁ b * (C * ‖e‖) := mul_le_mul_of_nonneg_left hX (hB1 b)
      _ = _ := by ring
  · rw [he2]
    have hA : ‖bondDeriv G (chartedField w V) ![b'.1, b.1] ![X', X]‖ ≤ C ^ 2 * B₂ b' b * ‖e‖ * ‖e'‖ := by
      calc _ ≤ B₂ b' b * ‖X'‖ * ‖X‖ := hs2
        _ ≤ B₂ b' b * (C * ‖e'‖) * (C * ‖e‖) := by gcongr
        _ = _ := by ring
    by_cases hbb : b = b'
    · simp only [hbb, if_true] at *
      have hQ2 : ‖bondDeriv G (chartedField w V) ![b'.1] ![Q]‖ ≤ C * B₁ b' * ‖e‖ * ‖e'‖ := by
        calc _ ≤ B₁ b' * ‖Q‖ := hs1 b' Q
          _ ≤ B₁ b' * (C * ‖e‖ * ‖e'‖) := mul_le_mul_of_nonneg_left hQ (hB1 b')
          _ = _ := by ring
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ C ^ 2 * B₂ b' b' * ‖e‖ * ‖e'‖ + C * B₁ b' * ‖e‖ * ‖e'‖ := add_le_add hA hQ2
        _ = _ := by ring
    · simpa only [hbb, if_false, add_zero] using! hA
end YangMills.Construction.ColdStepAtMirrorFrames.ChartSecondDeriv
end
