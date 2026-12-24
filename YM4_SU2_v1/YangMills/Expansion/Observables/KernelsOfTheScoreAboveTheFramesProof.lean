import YangMills.Expansion.Bounds.KernelsOfTheGapAboveTheFramesProof
namespace YangMills.Construction.WeightedResponses
open BlockAverages ColdStepAtMirrorFrames
variable {F : BlockFrame}
noncomputable def siteShareAlong (a : ℝ) (y : F.Site F.depth) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) {k : ℕ} (q : Fin k → ChartDirection F) (s : Fin k → ℝ) : ℝ :=
  minimalSiteShare a y (chartedField (fun x i => w x i + ∑ l, s l • directionCoordinate (q l) x i)
    (leftTranslate (fun z i => ∑ l, s l • directionMove (q l) z i) V))
noncomputable def siteShareMixedDeriv (a : ℝ) (y : F.Site F.depth) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) {k : ℕ} (q : Fin k → ChartDirection F) : ℝ :=
  iteratedFDeriv ℝ k (siteShareAlong a y w V q) 0 fun l => Pi.single l 1
def SiteShareKernelBoundAt (rate : ℝ → ℝ) : Prop :=
  ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a → Odd L → 2 ^ 40 ≤ L → c.Admissible a L →
    ∃ Ck : ℕ → ℝ, (∀ k, 0 < Ck k) ∧
      ∀ (F : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top),
        IsBlockTorus L F →
        IsAdmissibleChartPoint L c.σA w V → ∀ (y : F.Site F.depth) (k : ℕ) (q : Fin k → ChartDirection F),
          AnalyticAt ℝ (siteShareAlong a y w V q) 0 ∧ (1 ≤ k → (∀ l, ‖directionVector (q l)‖ = 1) →
            |siteShareMixedDeriv a y w V q| ≤ Ck k * Real.exp (-(rate c.δ₁ * directionReach (enclosingCell y) q)))
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages ColdStepAtMirrorFrames Interpolation
def blockKernelBoundsStatement : Prop := ∃ D : StepParameters → ℕ → ℕ → ℝ, (∀ T l j, 0 < D T l j) ∧
    EventuallyInParameters fun T => ∀ (x : ℝ) (t : ℕ) (F : BlockFrame) (V : F.GaugeField F.top) (s : ℝ)
      (η : StepVariable (finiteCells F)), T.coupling ≤ x → IsCubicTopTorus T.L t T.n₀ F →
      IsSmallCurvature (5 / 4 * T.σ) V → 0 ≤ s → s ≤ 1 → (∀ b, ‖η b‖ ≤ T.ballRadius) →
      ∀ (l j : ℕ) (b : Fin l → (FrameChordBond F))
        (u : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions),
        1 ≤ l + j → (∀ i, ‖u i‖ = 1) → AreUnitVectors X →
        (2 ≤ l → ContDiffAt ℝ (l + j : ℕ) (jointDisplacement (fun ζ V' =>
          chartedEnergy T.a (interpolatedCoords s T.a T.chainParams.ρA (frameRadius x) V' ζ) V') η V b u c X) 0 ∧
        |jointMixedDeriv (fun ζ V' =>
          chartedEnergy T.a (interpolatedCoords s T.a T.chainParams.ρA (frameRadius x) V' ζ) V') η V b u c X| ≤
          D (rateParameters T) l j *
            Real.exp (-(T.chainParams.δ₂ * cellSetDiameter (chordBondCells b ∪ topBondCells c)))) ∧
        (∀ Y : F.Cell, HasDecayingKernelAt
          (fun ζ V' => cellEnergyShare T.a Y (interpolatedCoords s T.a T.chainParams.ρA (frameRadius x) V' ζ) V')
          (D (rateParameters T) l j) (2 ^ 7 * T.κ) {Y} η V b u c X) ∧
        ∀ b₀ : FrameChordBond F, HasDecayingKernelAt
          (fun ζ W => haarLogRatio (interpolatedCoords s T.a T.chainParams.ρA (frameRadius x) W ζ b₀.1.1 b₀.1.2))
          (D (rateParameters T) l j) (2 ^ 8 * T.κ) {enclosingCell b₀.1.1} η V b u c X
end YangMills.Construction.ResponseInTheExpansion
namespace YangMills.Construction.ResponseInTheExpansion
abbrev ScoreRemainderKernelsAt (T : ColdStepAtMirrorFrames.StepParameters) (D : ℕ → ℕ → ℝ) : Prop :=
  ∀ (x : ℝ) (t : ℕ) (f : ColdStepAtMirrorFrames.LocalFamily) (F : BlockAverages.BlockFrame)
    (V : F.GaugeField F.top) (η : ColdStepAtMirrorFrames.StepVariable (ColdStepAtMirrorFrames.finiteCells F)),
    T.coupling ≤ x → ColdStepAtMirrorFrames.IsCubicTopTorus T.L t T.n₀ F →
    ColdStepAtMirrorFrames.IsSmallCurvature (5 / 4 * T.σ) V → (∀ b, ‖η b‖ ≤ T.ballRadius) →
    ∀ (c₀ : F.Site F.top × Fin 4) (l j : ℕ)
      (b : Fin l → ↥(BlockAverages.chordBonds (ColdStepAtMirrorFrames.finiteCells F)))
      (u : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin j → F.Site F.top × Fin 4)
      (X : Fin j → BlockAverages.imaginaryQuaternions),
      1 ≤ l + j → (∀ i, ‖u i‖ = 1) → BlockAverages.AreUnitVectors X →
      Interpolation.HasDecayingKernelAt ((WeightedResponses.coldHalfLawAt T x f).scoreRemainderAt c₀)
        (D l j) (2 ^ 8 * T.κ) {c₀.1} η V b u c X
def scoreRemainderKernelBoundsStatement : Prop :=
  ∃ D : ColdStepAtMirrorFrames.StepParameters → ℕ → ℕ → ℝ, (∀ T l j, 0 < D T l j) ∧
    ColdStepAtMirrorFrames.EventuallyInParameters fun T => ScoreRemainderKernelsAt T (D (Interpolation.rateParameters T))
end YangMills.Construction.ResponseInTheExpansion
namespace YangMills.Construction.WeightedResponses
open Set Filter Topology
open scoped ContDiff
/-- The same compact family gives all score estimates in both radius and log-radius
coordinates. The parameter 1/(a x) is allowed to approach zero in the smooth model. -/
theorem scoreTailBounds (hS : ScaledVariables.HaarGapTailSmooth) :
    (∀ u : ℝ, 0 < u → DifferentiableAt ℝ ScaledVariables.haarGapTail u) ∧
    ∀ (ρ : ℝ → ℝ) (I : Set ℝ), IsCompact I → ContDiff ℝ ∞ ρ → (∀ u ∈ I, 0 < ρ u) →
      ∀ (a : ℝ) (k : ℕ), ∃ C : ℝ, ∀ x : ℝ, 2 ≤ a * x → ∀ r ∈ I,
        let f := fun u => -deriv ScaledVariables.haarGapTail (1 / (a * x * ρ u)) / (a ^ 2 * ρ u)
        ContDiffAt ℝ k f r ∧ |iteratedDeriv k f r| ≤ C := by
  obtain ⟨h, hsm, hpos, hlog⟩ := hS
  have hUo : IsOpen {u : ℝ | h u ≠ 0} := isOpen_ne_fun hsm.continuous continuous_const
  have hGs : ContDiffOn ℝ ∞ (fun u => -Real.log (h u)) {u : ℝ | h u ≠ 0} :=
    (hsm.contDiffOn.log (fun u hu => hu)).neg
  have hev : ∀ u : ℝ, 0 < u → ScaledVariables.haarGapTail =ᶠ[𝓝 u] fun u => -Real.log (h u) := fun u hu => by
    filter_upwards [lt_mem_nhds hu] with y hy using hlog y hy.le
  have hderiv (u : ℝ) (hu : 0 < u) :
      deriv ScaledVariables.haarGapTail u = deriv (fun u => -Real.log (h u)) u := (hev u hu).deriv_eq
  have hdiff : ∀ u : ℝ, 0 < u → DifferentiableAt ℝ ScaledVariables.haarGapTail u := fun u hu => by
    have hin : u ∈ {u : ℝ | h u ≠ 0} := (hpos u hu.le).ne'
    exact ((hGs.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hin)).congr_of_eventuallyEq (hev u hu)
  refine ⟨hdiff, fun ρ I hI hρ hp a k => ?_⟩
  let D := deriv (fun u => -Real.log (h u)); let F := fun z : ℝ × ℝ => -D (z.1 / ρ z.2) / (a ^ 2 * ρ z.2)
  have smooth (z) (hz : z ∈ Icc (0 : ℝ) (1 / 2) ×ˢ I) : ContDiffAt ℝ k F z := by
    have hr := hp z.2 hz.2
    have hρ' : ContDiffAt ℝ k (fun p : ℝ × ℝ => ρ p.2) z :=
      ((hρ.of_le (by exact_mod_cast le_top)).comp contDiff_snd).contDiffAt
    have hin : z.1 / ρ z.2 ∈ {u : ℝ | h u ≠ 0} := (hpos _ (div_nonneg hz.1.1 hr.le)).ne'
    have hd : ContDiffAt ℝ k D (z.1 / ρ z.2) :=
      (hGs.deriv_of_isOpen (m := k) hUo (by exact_mod_cast (le_top : ((k + 1 : ℕ) : ℕ∞) ≤ ⊤))).contDiffAt
        (hUo.mem_nhds hin)
    simp only [F, div_mul_eq_div_div_swap]
    exact (((hd.comp z (contDiffAt_fst.div hρ' hr.ne')).neg.div hρ' hr.ne').div_const _)
  obtain ⟨C, hC⟩ := ScaleDerivatives.exists_bound_scalarSlice (isCompact_Icc.prod hI) F k smooth
  refine ⟨C, fun x hax r hr => ?_⟩; have hax0 : 0 < a * x := by linarith
  set t := 1 / (a * x)
  have hz : (t, r) ∈ Icc (0 : ℝ) (1 / 2) ×ˢ I :=
    ⟨⟨(one_div_pos.mpr hax0).le, one_div_le_one_div_of_le (by norm_num) hax⟩, hr⟩
  have heq : (fun u => -deriv ScaledVariables.haarGapTail (1 / (a * x * ρ u)) / (a ^ 2 * ρ u))
      =ᶠ[𝓝 r] fun u => F (t, u) := by
    filter_upwards [(hρ.continuous.continuousAt (x := r)).eventually (lt_mem_nhds (hp r hr))] with u hu
    simp only [F, t, D, div_div, hderiv _ (one_div_pos.mpr (mul_pos hax0 hu))]
  have hc : ContDiffAt ℝ k (fun u => F (t, u)) r := (smooth _ hz).comp r (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨hc.congr_of_eventuallyEq heq, by rw [heq.iteratedDeriv_eq k]; exact hC (t, r) hz⟩

theorem scoreRemainderExpansion_of_haarGap (hG : ScaledVariables.HaarGapLogTail)
    (hS : ScaledVariables.HaarGapTailSmooth) : ScoreRemainderExpansion := by
  obtain ⟨hdiff, hbounds⟩ := scoreTailBounds hS
  refine ⟨fun Q r h1 hr => ?_, fun a ha k => ?_⟩
  · have hax : 0 < Q.a * Q.coupling := by
      by_contra hn; linarith [(mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hr.le : Q.a * Q.coupling * r ≤ 0)]
    have hs : 0 < Q.a * Q.coupling * r := mul_pos hax hr
    set s := Q.a * Q.coupling * r with hs_def
    have hinv : HasDerivAt (fun y : ℝ => 1 / y) (-(s ^ 2)⁻¹) s := by
      simpa only [one_div] using hasDerivAt_inv hs.ne'
    have hT : HasDerivAt (fun y : ℝ => ScaledVariables.haarGapTail (1 / y))
        (deriv ScaledVariables.haarGapTail (1 / s) * -(s ^ 2)⁻¹) s :=
      (hdiff (1 / s) (by positivity)).hasDerivAt.comp s hinv
    have hL : HasDerivAt (fun y : ℝ => 3 / 2 * Real.log y) (3 / 2 * s⁻¹) s := (Real.hasDerivAt_log hs.ne').const_mul _
    have hA : HasDerivAt (fun y : ℝ => 3 / 2 * Real.log y + ScaledVariables.haarGapTail (1 / y))
        (3 / 2 * s⁻¹ + deriv ScaledVariables.haarGapTail (1 / s) * -(s ^ 2)⁻¹) s := hL.add hT
    have hE : ColdStepAtMirrorFrames.haarGap =ᶠ[𝓝 s]
        fun y : ℝ => 3 / 2 * Real.log y + ScaledVariables.haarGapTail (1 / y) := by
      filter_upwards [lt_mem_nhds hs] with y hy using hG y hy
    rw [(hA.congr_of_eventuallyEq hE).deriv]
    have ha0 : Q.a ≠ 0 := left_ne_zero_of_mul hax.ne'
    have hx0 : Q.coupling ≠ 0 := right_ne_zero_of_mul hax.ne'; have hr0 := hr.ne'
    simp only [ColdHalfLaw.scoreRemainder]; rw [hs_def]; field_simp
  · obtain ⟨C, hC⟩ := hbounds id (Icc (1 / 2) 1) isCompact_Icc contDiff_id
      (fun _ hr => lt_of_lt_of_le (by norm_num) hr.1) a k
    refine ⟨C, fun Q hQ hx => ?_⟩; have ha0 : 0 < a := by linarith
    have hax : 2 ≤ a * Q.coupling := (div_le_iff₀' ha0).mp hx
    unfold ColdHalfLaw.scoreRemainder; rw [hQ]
    refine ⟨fun r hr => (hC _ hax r hr).1.contDiffWithinAt, fun r hr => ?_⟩
    have hb := hC _ hax r hr; dsimp only [id_eq] at hb
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) hb.1 hr]; exact hb.2
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction
open BlockAverages hiding bondSpread
open ColdStepAtMirrorFrames Interpolation
namespace ResponseInTheExpansion
theorem scoreRemainderKernelBounds_holds (hC : contourKernelDerivBound)
    (hT : ScaledVariables.HaarGapTailSmooth) (hF : Calculus.FaaDiBrunoAt) : scoreRemainderKernelBoundsStatement := by
  have bounds := (WeightedResponses.scoreTailBounds hT).2 Real.exp (Set.Icc (Real.log (1 / 2)) 0)
    isCompact_Icc Real.contDiff_exp (fun u _ => Real.exp_pos u)
  choose Mk hMk using bounds
  obtain ⟨D, hDpos, hDk⟩ := GapKernelProof.contourScalarKernelBounds_of_log hC hF
    (fun a x r => -deriv ScaledVariables.haarGapTail (1 / (a * x * r)) / (a ^ 2 * r))
    (fun a x u => -deriv ScaledVariables.haarGapTail (1 / (a * x * Real.exp u)) / (a ^ 2 * Real.exp u))
    Mk (by
      intro a x _ _ hax r hr hr'; have hr0 : 0 < r := by linarith
      have hu : Real.log r ∈ Set.Icc (Real.log (1 / 2)) 0 :=
        ⟨Real.log_le_log (by norm_num) hr, Real.log_nonpos hr0.le hr'⟩
      refine ⟨by rw [Real.exp_log hr0], fun k => (hMk a k x hax _ hu).1, fun k _ => ?_⟩
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using (hMk a k x hax _ hu).2)
  refine ⟨D, hDpos, EventuallyInParameters.mono hDk ?_⟩
  intro T h x t f F V η hx hTop hV hη; exact h x t F V 1 η hx hTop hV zero_le_one le_rfl hη
end ResponseInTheExpansion
end YangMills.Construction
