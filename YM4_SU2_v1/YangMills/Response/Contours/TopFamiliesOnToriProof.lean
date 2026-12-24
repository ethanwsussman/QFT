import YangMills.Response.Frames.LowerFamiliesRestrictToToriProofForm
import YangMills.Response.Coupling.HessianOfAStepIsPositiveProof
namespace YangMills.Construction.TopFamilyEvaluations
open BlockAverages hiding bondSpread IsCold
open ColdStepAtMirrorFrames hiding TopFamilyOnTori
open TopLevelSites TorusFields TorusLumps StepCosts
variable {L t n : ℕ}
theorem period_torusFrame_top (i : Fin 4) : (torusFrame L t n).period (torusFrame L t n).top i = n := period_top i
noncomputable def frameBonds {k : ℕ} (L t : ℕ) (c : Fin k → TorusBond n) :
    Fin k → (torusFrame L t n).Site (torusFrame L t n).top × Fin 4 :=
  fun l => (torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top (c l).1, (c l).2)
theorem readAtLevel_perturb [NeZero n] {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions)
    (σ : Fin k → ℝ) (V : TorusField n) : readAtLevel (torusFrame L t n) (torusFrame L t n).top (perturb c X σ V) =
      leftTranslate (bondSpread (frameBonds L t c) X σ) (readAtLevel (torusFrame L t n) (torusFrame L t n).top V) := by
  exact RunningCouplingSlope.TorusComparison.readAtLevel_perturb period_torusFrame_top c X σ V
theorem densityOfTopFamily_eq (g : TopLevelFamily) (y : TorusSite n) : densityOfTopFamily L t g n y = fun V =>
    g (torusFrame L t n) (torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top y)
    (readAtLevel (torusFrame L t n) (torusFrame L t n).top V) := rfl
theorem mixedDeriv_readAtLevel [NeZero n] (G : (torusFrame L t n).GaugeField (torusFrame L t n).top → ℝ) {k : ℕ}
    (V : TorusField n) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) :
    mixedDeriv (fun W => G (readAtLevel (torusFrame L t n) (torusFrame L t n).top W)) V c X =
      bondDeriv G (readAtLevel (torusFrame L t n) (torusFrame L t n).top V) (frameBonds L t c) X :=
  RunningCouplingSlope.TorusComparison.mixedDeriv_eq_bondDeriv period_torusFrame_top (fun _ => rfl) V c X
theorem siteSupDist_torusSiteInFrame [NeZero n] (y z : TorusSite n) : siteSupDist (F := torusFrame L t n)
    (j := (torusFrame L t n).top) (torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top y)
    (torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top z) = supDist y z := by
  rw [RunningCouplingSlope.TorusComparison.siteSupDist_eq_supDist period_torusFrame_top,
    toTorusSite_torusSiteInFrame period_torusFrame_top, toTorusSite_torusSiteInFrame period_torusFrame_top]
theorem bondSpan_frameBonds [NeZero n] {k : ℕ} (y : TorusSite n) (c : Fin k → TorusBond n) :
    bondSpan (torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top y) (frameBonds L t c) =
      supportDiam y c := by simp only [bondSpan, supportDiam, frameBonds, siteSupDist_torusSiteInFrame]
theorem isCold_mono {s s' : ℝ} {V : TorusField n} (hs : s ≤ s') (hV : IsCold s V) : IsCold s' V :=
  fun x μ ν h => lt_of_lt_of_le (hV x μ ν h) hs
theorem isCold_translate [NeZero n] {s : ℝ} {W : TorusField n} (hW : IsCold s W) (u : TorusSite n) :
    IsCold s (TorusFields.translate u W) := fun x μ ν h => by
  have e : curvature (TorusFields.translate u W) x μ ν = curvature W (x + u) μ ν := by
    simp only [curvature, holonomy, TorusFields.translate, add_right_comm]
  exact e.symm ▸ hW _ μ ν h
theorem frameBonds_bondFrom [NeZero n] {k : ℕ} (v : TorusSite n) (b : Fin k → (Fin 4 → ℤ) × Fin 4) :
    (frameBonds L t fun l => bondFrom v (b l)) =
      bondsAt (torusSiteInFrame (torusFrame L t n) (torusFrame L t n).top v) b :=
  RunningCouplingSlope.TorusComparison.bondOfTorusBond_bondFrom period_torusFrame_top v b
theorem topFamilyOnTori_holds : TopFamilyOnTori := fun ℓ hF t s g hs => by
  have hn₀ : 0 < ℓ.n₀ := by have := hF.n₀_ge; omega
  have transfer (G : TopLevelFamily) := ColdStepAtMirrorFrames.topFamilyOnTori_holds ℓ.side t ℓ.n₀ s G hn₀
  obtain ⟨hadm, hdecay, _, hessian⟩ := transfer g
  have compare (G : TopLevelFamily) (e : ℕ → ℝ) (hc : IsLocalOnTori ℓ.side t ℓ.n₀ s G e) :
      LocalComparison ℓ (densityOfTopFamily ℓ.side t G) e := by
    intro n n' _ _ hn hn' y y' W W' m h₁ h₂ hW hW'
    exact (transfer G).2.2.1 e hc n n' hn hn' y y' W W' m h₁ h₂ (isCold_mono hs hW) (isCold_mono hs hW')
  refine ⟨fun hd => ?_, fun e hd n _ hn y W hW => hdecay e hd n hn y W (isCold_mono hs hW),
    compare g, fun e hc => ?_, fun b b' X X' n hn => ?_⟩
  · obtain ⟨smooth, gauge, shift⟩ := hadm hd
    exact ⟨fun n _ hn y W hW => smooth n hn y W (isCold_mono hs hW), fun n _ hn y γ W hW =>
      gauge n hn y γ W (isCold_mono hs hW), fun n _ hn y u W hW => shift n hn y u W (isCold_mono hs hW)⟩
  · exact compare (centredFamily g) e hc
  · letI : NeZero n := ⟨by omega⟩
    exact (hessian n b b' X X').symm
end YangMills.Construction.TopFamilyEvaluations
