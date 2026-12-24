import YangMills.Polymers.Frames.ParametersOfTheColdStep
namespace YangMills.Construction.ParameterAssignments
open ColdStepAtMirrorFrames
def EventuallyOfJoinWithCouplingFloor : Prop :=
  ∀ (P R Q : StepParameters → Prop) (G : ℝ → ℝ) (K Yf : StepParameters → ℝ),
    EventuallyInParameters P → EventuallyInParameters R →
    (∀ (T : StepParameters) (c c' : ℝ), 1 ≤ c → 1 ≤ c' → Odd T.L → 1 ≤ T.n₀ → 1 ≤ T.E → 0 < T.η₃ →
      T.η₃ ≤ 1 → G c ≤ T.Cs → K { T with Cs := c, n₀ := 0, CE := 0, coupling := 0 } ≤ T.CE →
      Yf { T with Cs := c, coupling := 0 } ≤ T.coupling → P { T with Cs := c, CE := c' } →
      R { T with Cs := c, CE := c' } → Q T) →
    EventuallyInParameters Q

theorem eventuallyOfJoinWithCouplingFloor_holds : EventuallyOfJoinWithCouplingFloor := by
  intro P R Q G K Yf hP hR h
  have hPR : ColdStepAtMirrorFrames.EventuallyInParameters (fun T => P T ∧ R T) :=
    ColdStepAtMirrorFrames.eventuallyInParameters_iff.mpr
      ((ColdStepAtMirrorFrames.eventuallyInParameters_iff.mp hP).and (ColdStepAtMirrorFrames.eventuallyInParameters_iff.mp hR))
  refine ColdStepAtMirrorFrames.EventuallyInParameters.map_after_cutoff hPR ?_; rintro T hT ⟨C, hp⟩
  let u := max 1 C; have hu1 : 1 ≤ u := le_max_left _ _
  refine ⟨G u, fun Cs hCs E hE => ?_⟩
  obtain ⟨n, hp⟩ := hp u (le_max_right _ _) E hE; refine ⟨max 1 n, fun n₀ hn₀ => ?_⟩
  obtain ⟨hn1, hn⟩ := max_le_iff.mp hn₀
  obtain ⟨D, hp⟩ := hp n₀ hn; let v := max 1 D
  refine ⟨K { T with Cs := u, E := E, n₀ := 0, CE := 0, coupling := 0 }, fun CE hCE => ?_⟩
  obtain ⟨g, hp⟩ := hp v (le_max_right _ _)
  refine ⟨max (Yf { T with Cs := u, E := E, n₀ := n₀, CE := CE, coupling := 0 }) g, fun y hy => ?_⟩
  obtain ⟨hyf, hg⟩ := max_le_iff.mp hy; obtain ⟨hp, hr⟩ := hp y hg
  exact h _ u v hu1 (le_max_left _ _) hT.odd_L hn1 hE hT.η₃_pos hT.η₃_le_one hCs hCE hyf hp hr
end YangMills.Construction.ParameterAssignments
