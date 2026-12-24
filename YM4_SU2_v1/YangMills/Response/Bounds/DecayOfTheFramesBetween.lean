import YangMills.Response.Observables.ParametersMatchAboveALowerBound
import YangMills.Polymers.Frames.CompatibleLocalFamiliesGlue
namespace YangMills.Construction.SummableBounds
open BlockAverages ColdStepAtMirrorFrames
def InterpolatedFrameDecay (T : StepParameters) (Cz : ℝ) : Prop :=
  ∀ (x : ℝ) (t : ℕ) (F : BlockFrame) (V : F.GaugeField F.top) (s : ℝ), T.coupling ≤ x →
    IsCubicTopTorus T.L t T.n₀ F → IsSmallCurvature (5 / 4 * T.σ) V → 0 ≤ s → s ≤ 1 → ∀ d ∈ chordBonds (finiteCells F),
      ‖Interpolation.interpolatedFrame s T.a T.chainParams.ρA (frameRadius x) d V‖ ≤ Cz * T.σ ∧
      IsBondAnalyticAt (Interpolation.interpolatedFrame s T.a T.chainParams.ρA (frameRadius x) d) V ∧
      ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k → AreUnitVectors X →
        ‖bondDeriv (Interpolation.interpolatedFrame s T.a T.chainParams.ρA (frameRadius x) d) V c X‖ ≤
          16 ^ k * T.chainParams.Kk k * Real.exp (-(T.chainParams.κ₂ * bondListDistance (enclosingCell d.1) c))
def interpolatedFrameDecayStatement : Prop := ∃ Cz : ℝ → ℕ → ColdChainParameters → ℝ, (∀ a L c, 0 < Cz a L c) ∧
    EventuallyInParameters fun T => InterpolatedFrameDecay T (Cz T.a T.L T.chainParams)

open YangMills.Construction.Interpolation
variable {F : BlockFrame}
theorem norm_convex_comb_le {u v : imaginaryQuaternions} {s B : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) : ‖(1 - s) • u + s • v‖ ≤ B := by
  simpa [Metric.mem_closedBall] using convex_closedBall (0 : imaginaryQuaternions) B
    (show u ∈ Metric.closedBall 0 B by simpa [Metric.mem_closedBall] using hu)
    (show v ∈ Metric.closedBall 0 B by simpa [Metric.mem_closedBall] using hv)
    (sub_nonneg.mpr h1) h0 (sub_add_cancel _ _)
theorem norm_bondDeriv_interpolatedFrame_le {s a ρA B : ℝ} {m k : ℕ} {d : F.Site F.depth × Fin 4}
    {V : F.GaugeField F.top} {e : Fin k → F.Site F.top × Fin 4} {X : Fin k → imaginaryQuaternions}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h₁ : IsBondAnalyticAt (stepFrame true a ρA m d) V) (h₂ : IsBondAnalyticAt
    (stepFrame false a ρA m d) V) (b₁ : ‖bondDeriv (stepFrame true a ρA m d) V e X‖ ≤ B) (b₂ : ‖bondDeriv
    (stepFrame false a ρA m d) V e X‖ ≤ B) : ‖bondDeriv (interpolatedFrame s a ρA m d) V e X‖ ≤ B := by
  let g (star : Bool) (τ : Fin k → ℝ) :=
    stepFrame star a ρA m d (leftTranslate (ColdStepAtMirrorFrames.bondSpread e X τ) V)
  have hG : ContDiffAt ℝ k (g true) 0 := (h₁ k e X).contDiffAt
  have hH : ContDiffAt ℝ k (g false) 0 := (h₂ k e X).contDiffAt
  have hg : ContDiffAt ℝ k ((1 - s) • g true) 0 := hG.const_smul (1 - s)
  have hh : ContDiffAt ℝ k (s • g false) 0 := hH.const_smul s
  change ‖iteratedFDeriv ℝ k ((1 - s) • g true + s • g false) 0 (fun i => Pi.single i 1)‖ ≤ B
  rw [iteratedFDeriv_add_apply hg hh, iteratedFDeriv_const_smul_apply hG, iteratedFDeriv_const_smul_apply hH]
  exact norm_convex_comb_le hs0 hs1 b₁ b₂
theorem interpolatedFrameDecay (hW : frameBoundsStatement)
    (hfl : Estimates.frameRadiusGrowthStatement) : interpolatedFrameDecayStatement := by
  choose! Cf₀ C₀ σ₀₀ hW' using hW
  refine ⟨fun a L c => |C₀ a L c| + 1, fun a L c => by positivity, fun a ha => ⟨2 ^ 40, fun L hodd hL c hc => ?_⟩⟩
  obtain ⟨hCf, hC, hσ₀, hold⟩ := hW' a L c ha hodd hL hc
  set Cf := Cf₀ a L c with hCfd; set C := C₀ a L c with hCd
  set σ₀ := σ₀₀ a L c with hσ₀d
  refine ⟨0, fun Ct _ => ⟨1, one_pos, fun κ _ _ => ⟨1, one_pos, fun η₃ _ _ _ =>
    ⟨0, fun nss _ => ⟨σ₀, hσ₀, fun σ hσ hσ₀' p _ => ⟨0, fun Cs _ E _ => ⟨64, fun n₀ hn₀ =>
    ⟨0, fun CE _ => ?_⟩⟩⟩⟩⟩⟩⟩⟩
  obtain ⟨y₀, hy₀, h⟩ := frameRadius_bounds hfl Cf C hσ hc.classical.1.2.2.2.1
  refine ⟨y₀, fun y hy x t F V s hxy htor hcold hs0 hs1 d hd => ?_⟩
  obtain ⟨hm, hgap, -, hfx, -⟩ := h x (hy.trans hxy)
  obtain ⟨-, hsmall, -⟩ := hold σ x (frameRadius x) t n₀ hσ hσ₀' hm (by omega) hgap hfx F V htor hcold
  have h₁' := hsmall true; have h₂' := hsmall false
  refine ⟨?_, fun k e X => ?_, fun k e X hk hX => ?_⟩
  · refine (norm_convex_comb_le hs0 hs1 (h₁'.norm_le d hd) (h₂'.norm_le d hd)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hσ.le
  · exact ((h₁'.analytic d hd k e X).const_smul (c := 1 - s)).add ((h₂'.analytic d hd k e X).const_smul (c := s))
  exact norm_bondDeriv_interpolatedFrame_le hs0 hs1 (h₁'.analytic d hd) (h₂'.analytic d hd)
    (h₁'.deriv_bound d hd k e X hk hX) (h₂'.deriv_bound d hd k e X hk hX)

def couplingAtLeastOneStatement : Prop := ∀ R : StepParameters → Prop, EventuallyInParameters R →
    EventuallyInParameters fun T => R T ∧ 1 ≤ T.coupling

theorem couplingAtLeastOne : SummableBounds.couplingAtLeastOneStatement := fun _ hP =>
  EventuallyInParameters.and hP (.coupling_floor 1)

theorem joinAtLoweredConstants : ∀ (P R Q : StepParameters → Prop) (G : ℝ → ℝ) (K : StepParameters → ℝ),
    EventuallyInParameters P → EventuallyInParameters R →
    (∀ (T : StepParameters) (c c' : ℝ), 1 ≤ c → 1 ≤ c' → Odd T.L → 1 ≤ T.n₀ → 1 ≤ T.E → 0 < T.η₃ →
      T.η₃ ≤ 1 → G c ≤ T.Cs → K { T with Cs := c, n₀ := 0, CE := 0, coupling := 0 } ≤ T.CE →
      P { T with Cs := c, CE := c' } → R { T with Cs := c, CE := c' } → Q T) →
    EventuallyInParameters Q := fun P R Q G K hP hR h =>
  ParameterAssignments.eventuallyOfJoinWithCouplingFloor_holds P R Q G K (fun _ => 0) hP hR
    (fun T c c' hc hc' ho hn hE hη hη' hG hK _ hp hr => h T c c' hc hc' ho hn hE hη hη' hG hK hp hr)

theorem joinAtLoweredSmallnessConstant : ∀ (P R Q : StepParameters → Prop) (G : StepParameters → ℝ → ℝ),
    EventuallyInParameters P → EventuallyInParameters R →
    (∀ (T : StepParameters) (c : ℝ), 1 ≤ c → Odd T.L → 1 ≤ T.n₀ → 1 ≤ T.coupling → 1 ≤ T.E → 0 < T.η₃ →
      T.η₃ ≤ 1 → 0 < T.κ → 0 < T.σ → T.chainParams.Admissible T.a T.L → IsCutoff (T.σ / 64) T.p →
      G { T with Cs := 0, E := 0, n₀ := 0, CE := 0, coupling := 0 } c ≤ T.Cs →
      P { T with Cs := c } → R { T with Cs := c } → Q T) →
    EventuallyInParameters Q := by
  refine @fun P R Q G hP hR h => EventuallyInParameters.map_after_cutoff (EventuallyInParameters.and hP hR) ?_
  rintro T hT ⟨C, hp⟩; let u := max 1 C; have hu1 : 1 ≤ u := le_max_left _ _
  refine ⟨G { T with Cs := 0, E := 0, n₀ := 0, CE := 0, coupling := 0 } u, fun Cs hCs E hE => ?_⟩
  obtain ⟨n, hp⟩ := hp u (le_max_right _ _) E hE; refine ⟨max 1 n, fun n₀ hn₀ => ?_⟩
  obtain ⟨hn1, hn⟩ := max_le_iff.mp hn₀; obtain ⟨D, hp⟩ := hp n₀ hn
  refine ⟨D, fun CE hCE => ?_⟩
  obtain ⟨g, hp⟩ := hp CE hCE; refine ⟨max 1 g, fun y hy => ?_⟩
  obtain ⟨hy1, hg⟩ := max_le_iff.mp hy; obtain ⟨hp, hr⟩ := hp y hg
  exact h _ u hu1 hT.odd_L hn1 hy1 hE hT.η₃_pos hT.η₃_le_one hT.κ_pos hT.σ_pos hT.chain_admissible hT.cutoff hCs hp hr
end YangMills.Construction.SummableBounds
