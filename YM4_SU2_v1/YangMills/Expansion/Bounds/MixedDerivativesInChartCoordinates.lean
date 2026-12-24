import YangMills.Polymers.Frames.DerivativeAlongChosenBondsProof
import YangMills.Response.Bounds.AGapAmongFinitelyManyPointsProof
import YangMills.Response.Bounds.GroupGapHasItsTail
namespace YangMills.Construction.ParameterListDerivatives
open IteratedDerivative
open Set Filter Topology MeasureTheory YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.ScaleDerivatives YangMills.Construction.ScaledVariables
variable {E₁ E₂ H : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup H] [NormedSpace ℝ H]
noncomputable def sndJet (f : E₁ × E₂ → H) (y : E₂) {k : ℕ} (w : Fin k → E₂) (x : E₁) : H :=
  iteratedFDeriv ℝ k (fun y' => f (x, y')) y w
theorem contDiffAt_sndJet {n m k : ℕ} {f : E₁ × E₂ → H} {x : E₁} {y : E₂}
    (hf : ContDiffAt ℝ n f (x, y)) (hmn : m + k ≤ n) (w : Fin k → E₂) : ContDiffAt ℝ m (sndJet f y w) x :=
  contDiffAt_iteratedFDeriv_snd_slice derivAlongRulesHold_proof f x y w (hf.of_le (by exact_mod_cast hmn))
end YangMills.Construction.ParameterListDerivatives

namespace YangMills.Construction.ChartDisplacement
open BlockAverages ColdStepAtMirrorFrames Interpolation IteratedDerivative
variable {F : BlockFrame}
theorem jointMixedDeriv_eq_sndJet {l k : ℕ} (G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ)
    (η : StepVariable (finiteCells F)) (V : F.GaugeField F.top) (b : Fin l → (FrameChordBond F))
    (e : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (hf : ContDiffAt ℝ (l + k : ℕ) (rotatedEval G V c X) (η, 0)) : jointMixedDeriv G η V b e c X =
      iteratedFDeriv ℝ l (ParameterListDerivatives.sndJet (rotatedEval G V c X) 0 (fun j : Fin k => Pi.single j 1)) η
        fun i => bondVariation (b i) (e i) := by
  have h := derivAlongRulesHold_proof
  let w : Fin k → Fin k → ℝ := fun j => Pi.single j 1
  let v := fun i => bondVariation (b i) (e i)
  rw [MixedDerivAlong.jointMixedDeriv_eq_derivAlong h V G η k c X l b e hf,
    (h.1 _ ℝ).iteratedFDeriv_eq _ _ _ v (ParameterListDerivatives.contDiffAt_sndJet hf le_rfl w)]
  symm
  simpa only [List.map_ofFn, Function.comp_def, pointDirections, variableDirection, bondVariation, v,
    parameterDirections, parameterBasis, w, ParameterListDerivatives.sndJet]
    using! derivAlong_iteratedFDeriv_snd_slice h (rotatedEval G V c X) η 0 (List.ofFn v) w
      (by simpa only [List.length_ofFn] using hf)

theorem jointDisplacement_contDiffAt {l k : ℕ} {n : WithTop ℕ∞} {G : StepVariable (finiteCells F) →
    F.GaugeField F.top → ℝ} {V : F.GaugeField F.top} {η : StepVariable (finiteCells F)} (b : Fin l → FrameChordBond F)
    (u : Fin l → BondVector) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (h : ContDiffAt ℝ n (rotatedEval G V c X) (η, 0)) : ContDiffAt ℝ n (jointDisplacement G η V b u c X) 0 := by
  rw [MixedDerivAlong.jointDisplacement_eq_comp]
  exact ContDiffAt.comp (g := rotatedEval G V c X) (f := fun t => (η, 0) + MixedDerivAlong.paramEmbed b u t)
    0 (by simpa using h) (contDiff_const.add (MixedDerivAlong.paramEmbed b u).contDiff).contDiffAt

theorem rotatedEval_contDiffAt {k : ℕ} {n : WithTop ℕ∞}
    {G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ} {V : F.GaugeField F.top}
    {c : Fin k → F.Site F.top × Fin 4} {X : Fin k → imaginaryQuaternions} {η : StepVariable (finiteCells F)}
    (h : ContDiffAt ℝ n (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
      G q.2 (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X q.1) V)) (0, η)) :
    ContDiffAt ℝ n (rotatedEval G V c X) (η, 0) := h.comp (η, 0) (contDiffAt_snd.prodMk contDiffAt_fst)

theorem fderiv_joint_single {V : F.GaugeField F.top} {G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ} {k : ℕ}
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) {ζ : StepVariable (finiteCells F)}
    (hJ : ContDiffAt ℝ (1 + k : ℕ) (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
      G q.2 (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X q.1) V)) (0, ζ))
    (b : FrameChordBond F) (u : BondVector) :
    fderiv ℝ (fun η => bondDeriv (G η) V c X) ζ (Pi.single b u) = jointMixedDeriv G ζ V ![b] ![u] c X := by
  rw [jointMixedDeriv_eq_sndJet G ζ V _ _ c X (rotatedEval_contDiffAt hJ), iteratedFDeriv_one_apply]; rfl

theorem jointMixedDeriv_sum {J : Type} {l k : ℕ} {V : F.GaugeField F.top}
    (S : Finset J) (G : J → StepVariable (finiteCells F) → F.GaugeField F.top → ℝ)
    {η : StepVariable (finiteCells F)} (b : Fin l → FrameChordBond F) (u : Fin l → BondVector)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (h : ∀ j ∈ S, ContDiffAt ℝ (l + k : ℕ) (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
      G j q.2 (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X q.1) V)) (0, η)) :
    jointMixedDeriv (fun ζ W => ∑ j ∈ S, G j ζ W) η V b u c X = ∑ j ∈ S, jointMixedDeriv (G j) η V b u c X := by
  unfold jointMixedDeriv
  have e : jointDisplacement (fun ζ W => ∑ j ∈ S, G j ζ W) η V b u c X =
      fun τ => ∑ j ∈ S, jointDisplacement (G j) η V b u c X τ := rfl
  rw [e, iteratedFDeriv_fun_sum_apply (fun j hj =>
    jointDisplacement_contDiffAt b u c X (rotatedEval_contDiffAt (h j hj))), _root_.sum_apply]
end YangMills.Construction.ChartDisplacement
