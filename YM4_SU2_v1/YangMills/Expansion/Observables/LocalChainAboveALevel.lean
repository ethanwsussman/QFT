import YangMills.Expansion.Correlations.FormIsCarriedProof
noncomputable section
namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages LumpContours ColdStepAtMirrorFrames
open TorusLumps TorusFields RenormalizationStepParameters StepSettings WeightedResponses
open Classical MeasureTheory
def blocksNearFreeCores (L r : ℕ) [NeZero L] {n : ℕ} [NeZero n] (Z : Finset (TorusSite n)) : Finset (TorusSite n) :=
  (thickening (4 * r) (sitesInBlocks L Z)).image (parentBlock L)

def latticeGradient {m : ℕ} (φ : TorusSite m → ℝ) : TorusBond m → ℝ :=
  fun b => φ (b.1 + TorusFields.unitStep m b.2) - φ b.1
theorem curl_latticeGradient {m : ℕ} (φ : TorusSite m → ℝ) (p : TorusPlaquette m) : curl (latticeGradient φ) p = 0 := by
  unfold curl latticeGradient
  have : p.1 + TorusFields.unitStep m p.2.2 + TorusFields.unitStep m p.2.1 =
      p.1 + TorusFields.unitStep m p.2.1 + TorusFields.unitStep m p.2.2 := add_right_comm _ _ _
  simp only [this]; ring

open StepCosts
namespace MaxwellStepProof
def frameBond (L u : ℕ) {n : ℕ} (b : TorusBond (n * L)) : (torusFrame L u n).Site (torusFrame L u n).depth × Fin 4 :=
  (torusSiteInFrame (torusFrame L u n) (torusFrame L u n).depth b.1, b.2)
def torusBond (L u n : ℕ) [NeZero L] [NeZero n] (b : ↥(chordBonds (finiteCells (torusFrame L u n)))) :
    TorusBond (n * L) := (toTorusSite (n * L) b.1.1, b.1.2)
private theorem depthPeriod (L u n : ℕ) (i : Fin 4) : (torusFrame L u n).period (torusFrame L u n).depth i = n * L := by
  simp [BlockFrame.period, BlockFrame.top, torusFrame]
theorem frameBond_toTorus (L u n : ℕ) (b : (torusFrame L u n).Site (torusFrame L u n).depth × Fin 4) :
    frameBond L u (n := n) (toTorusSite (n * L) b.1, b.2) = b :=
  Prod.ext (FrameTorusAction.siteOfTorusSite_toTorusSite (depthPeriod L u n) b.1) rfl
theorem toTorus_frameBond (L u n : ℕ) (b : TorusBond (n * L)) :
    (toTorusSite (n * L) (frameBond L u (n := n) b).1, (frameBond L u (n := n) b).2) = b :=
  Prod.ext (FrameTorusAction.toTorusSite_siteOfTorusSite (depthPeriod L u n) b.1) rfl
variable {L u n : ℕ} [NeZero L] [NeZero n]
theorem frameBond_torusBond (b : ↥(chordBonds (finiteCells (torusFrame L u n)))) :
    frameBond L u (torusBond L u n b) = b.1 := frameBond_toTorus L u n b.1
end MaxwellStepProof

def levelSharesUniformStatement : Prop :=
  HoldsOnParameterFamilies fun Tb y =>
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, TorusLumps.IsCurvatureFamily (Tb.stepParameters y) C
        (ShareFamilies.levelShareFamily (Tb.stepParameters y).coupling (Tb.stepParameters y).side t) ∧
      ∀ (n : ℕ) [NeZero n], (Tb.stepParameters y).n₀ ≤ n → ∀ z : TorusFields.TorusSite n,
        StepCosts.levelShare (Tb.stepParameters y).coupling (Tb.stepParameters y).side t Finset.univ z
          (TorusFields.trivialField n) = 0

def stepHessianPosDefStatement : Prop := HoldsOnParameterFamilies fun Tb y => ∀ (u n : ℕ) [NeZero n], Tb.n₀ ≤ n →
    (trivialHessian Tb.coupling (Tb.stepParameters y).side u n).PosDef

theorem stepHessian_posDef (hK : ChartEnergyKernelBound) : stepHessianPosDefStatement := by
  intro a ha
  refine ⟨0, fun _ => 1, 0, fun _ => one_pos, fun L hodd _ T hTa hTL hD hCS _ _ _ => ⟨0, fun y _ _ _ => ?_⟩⟩
  obtain ⟨c, _, hT, _⟩ := hCS; have hc : c.Admissible T.coupling T.side := hT.2.2.2.2.2.2.2
  have hρ : 0 < c.ρA := by simpa only [hT.2.2.1] using hD.chain.2.2.2.1
  intro u n _ hn; have h64 : 64 ≤ n := (by decide : 64 ≤ 4096).trans (hD.n₀_ge.trans hn)
  exact (MomentLaw.trivialHessianPosDef hK T.coupling T.side c hD.a_ge hD.L_odd hD.L_ge hc hρ u n h64).1
end YangMills.Construction.ResponseInTheExpansion
end
