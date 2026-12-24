import YangMills.Polymers.Contours.LumpsOnATorus
import YangMills.Foundations.Analysis.MeasurableFibres
noncomputable section
namespace YangMills.Construction.TorusLumps
def LogPartitionGapLogGrowth : Prop := ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s → logPartitionGap s ≤ C * Real.log (2 + s)

open BlockAverages LumpContours
open TorusFields hiding unitStep
def ContourMeanReadsTwoBlocks : Prop := ∀ (L n d : ℕ) [NeZero L] [NeZero n], Odd L → 2 ≤ n →
    ∀ (h h' : Finset (Finset ((stepBlockFrame L n).Site 0)))
      (b b' : (stepBlockFrame L n).Cell → (stepBlockFrame L n).Site 0) (W W' : (stepBlockFrame L n).GaugeField 0)
      (y : (stepBlockFrame L n).Cell) (i : Fin 4),
      nearbyLumps h y = nearbyLumps h' y → nearbyLumps h (y + unitStep 1 i) = nearbyLumps h' (y + unitStep 1 i) →
      b y = b' y → b y ∈ sitesBelow 0 y →
      b (y + unitStep 1 i) = b' (y + unitStep 1 i) → b (y + unitStep 1 i) ∈ sitesBelow 0 (y + unitStep 1 i) →
      (∀ (x : (stepBlockFrame L n).Site 0) (k : Fin 4), (x ∈ sitesBelow 0 y ∨ x ∈ sitesBelow 0 (y + unitStep 1 i)) →
        (x + unitStep 0 k ∈ sitesBelow 0 y ∨ x + unitStep 0 k ∈ sitesBelow 0 (y + unitStep 1 i)) → W x k = W' x k) →
      contourMean d h b W (y, i) = contourMean d h' b' W' (y, i)

open MeasureTheory
open scoped Quaternion
section
local instance quaternionBorel : MeasurableSpace ℍ[ℝ] := borel _
local instance quaternionBorelSpace : BorelSpace ℍ[ℝ] := ⟨rfl⟩
abbrev MeasurableQuaternion {Ξ : Type} [MeasurableSpace Ξ] (f : Ξ → ℍ[ℝ]) : Prop := Measurable f

def MeasurableContourMeanStatement : Prop := ∀ (ℓ : StepParameters) (n : ℕ) [NeZero n]
    (b : (stepBlockFrame ℓ.side n).Cell → (stepBlockFrame ℓ.side n).Site 0)
    (c : (stepBlockFrame ℓ.side n).Cell × Fin 4), MeasurableQuaternion fun W : TorusField (n * ℓ.side) =>
    contourMean ℓ.baseDepth (fineHotLumps ℓ (fineLevelField ℓ n W)) b (fineLevelField ℓ n W) c
structure BondKernelBorel : Prop where
  lumps : ∀ (ℓ : StepParameters) (n : ℕ) [NeZero n] H,
    MeasurableSet {W : TorusField (n * ℓ.side) | fineHotLumps ℓ (fineLevelField ℓ n W) = H}
  bases : ∀ (ℓ : StepParameters) (n : ℕ) [NeZero n] A,
    MeasurableSet {W : TorusField (n * ℓ.side) | baseChoices ℓ (fineLevelField ℓ n W) = A}
  mean : MeasurableContourMeanStatement
  bond : ∀ (ℓ : StepParameters) (x : ℝ) (n : ℕ) [NeZero n]
      (b : (stepBlockFrame ℓ.side n).Cell → (stepBlockFrame ℓ.side n).Site 0)
      (c : (stepBlockFrame ℓ.side n).Cell × Fin 4),
    Measurable fun p : TorusField (n * ℓ.side) × TorusField n =>
      bondKernel ℓ x (fineLevelField ℓ n p.1) (coarseLevelField ℓ n p.2) b c
  average : ∀ (ℓ : StepParameters) (x : ℝ) (n : ℕ) [NeZero n],
    Measurable fun p : TorusField (n * ℓ.side) × TorusField n =>
      averagedKernel ℓ x (fineLevelField ℓ n p.1) (coarseLevelField ℓ n p.2)
end
open scoped Classical
theorem measurableSet_lumpPredicate {F : BlockFrame} {j L : ℕ} (g : LumpGrid L) (s : ℝ) (X : Finset (F.Site j))
    (P : Finset (Finset (F.Site j)) → Prop) : MeasurableSet {W : F.GaugeField j | P (hotLumps g s X W)} := by
  have : ∀ i, Countable (ZMod (F.period j i)) := fun _ => ZMod.intCast_surjective.countable
  refine MeasurableFibres.measurableSet_predicate (fun W : F.GaugeField j => (cutPlaquettes X).filter fun p =>
    s ≤ plaquetteDefect W p) (fun A => ?_) (fun A => P (A.biUnion fun p => (plaquetteCorners p).image (lumpOf g)))
  refine MeasurableFibres.measurableSet_filter_eq _ (fun p (W : F.GaugeField j) => s ≤ plaquetteDefect W p)
    (fun p => ?_) (fun _ => inferInstance) A
  have hp : Continuous fun W : F.GaugeField j => plaquetteDefect W p :=
    ((continuous_subtype_val.comp (pathHolonomy_continuous_of_links
      (id : F.GaugeField j → F.GaugeField j) (fun _ _ => continuous_apply_apply _ _) _ _)).sub continuous_const).norm
  exact (isClosed_le continuous_const hp).measurableSet
theorem measurableSet_hotLumpPredicate (ℓ : StepParameters) (n : ℕ) [NeZero n]
    (P : Finset (Finset (TorusSite n)) → Prop) : MeasurableSet {V : TorusField n | P (torusHotLumps ℓ V)} := by
  let F := stepBlockFrame ℓ.side (n / ℓ.side)
  have hread : Measurable (readAtLevel (n := n) F 0) :=
    Measurable.of_eval fun x => Measurable.of_eval fun i => (measurable_pi_apply i).comp (measurable_pi_apply _)
  have he := hread (measurableSet_lumpPredicate ℓ.grid ℓ.threshold (levelSites F 0)
    (fun H => P (H.image fun l => l.image (toTorusSite n))))
  simpa only [Set.preimage_ofPred_eq, torusHotLumps, F] using he

noncomputable def kernelMass (p : StepParameters) (x : ℝ) {n : ℕ} [NeZero n] {Ξ : Type} [MeasurableSpace Ξ]
    (μ : Measure Ξ) (ρ : Ξ → ENNReal) (W : Ξ → (stepBlockFrame p.side n).GaugeField 0)
    (b : Ξ → (stepBlockFrame p.side n).Cell → (stepBlockFrame p.side n).Site 0) (V : TorusField n) : ℝ :=
  (∫⁻ ξ, ρ ξ * ENNReal.ofReal (∏ c : (stepBlockFrame p.side n).Cell × Fin 4,
    bondKernel p x (W ξ) (readAtLevel (stepBlockFrame p.side n) 1 V) (b ξ) c) ∂μ).toReal
def KernelMassCumulantBound : Prop :=
  ∀ (p : StepParameters) (x : ℝ) (n : ℕ) [NeZero n] (Ξ : Type) [MeasurableSpace Ξ] (μ : Measure Ξ)
    (ρ : Ξ → ENNReal) (W : Ξ → (stepBlockFrame p.side n).GaugeField 0)
    (b : Ξ → (stepBlockFrame p.side n).Cell → (stepBlockFrame p.side n).Site 0) (V : TorusField n),
    1 ≤ p.coupling * x → Measurable ρ →
    (∀ (V' : TorusField n) (c : (stepBlockFrame p.side n).Cell × Fin 4), Measurable fun ξ =>
      bondKernel p x (W ξ) (readAtLevel (stepBlockFrame p.side n) 1 V') (b ξ) c) →
    0 < kernelMass p x μ ρ W b V → ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions),
      ContDiffAt ℝ 3 (fun t : Fin k → ℝ => kernelMass p x μ ρ W b (perturb c X t V)) 0 ∧
      (1 ≤ k → k ≤ 3 → AreUnitVectors X →
        |mixedDeriv (fun V' => Real.log (kernelMass p x μ ρ W b V')) V c X| ≤ (60 * (p.coupling * x)) ^ k)

namespace KernelMass
theorem continuous_re_coe_unitQuaternion : Continuous fun g : UnitQuaternion => ((g : UnitQuaternion) : ℍ[ℝ]).re :=
  Quaternion.continuous_re.comp continuous_subtype_val
theorem zero_lt_partitionFn (s : ℝ) : 0 < partitionFn s := by
  refine integral_exp_pos ?_
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_re_coe_unitQuaternion) |>.comp
    continuous_id).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) |>.congr
      (Filter.Eventually.of_forall fun _ => rfl)
end KernelMass

theorem bondKernel_pos_log (ℓ : StepParameters) (x : ℝ) (n : ℕ) (W : (stepBlockFrame ℓ.side n).GaugeField 0)
    (V : (stepBlockFrame ℓ.side n).GaugeField 1) (b : (stepBlockFrame ℓ.side n).Cell → (stepBlockFrame ℓ.side n).Site 0)
    (c : (stepBlockFrame ℓ.side n).Cell × Fin 4) : 0 < bondKernel ℓ x W V b c ∧ Real.log (bondKernel ℓ x W V b c) =
      -(ℓ.coupling * x) * contourFit ℓ.baseDepth
          (hotLumps ℓ.grid ℓ.threshold (levelSites (stepBlockFrame ℓ.side n) 0) W) b W V c +
        logPartitionGap (ℓ.coupling * x * ‖contourMean ℓ.baseDepth
          (hotLumps ℓ.grid ℓ.threshold (levelSites (stepBlockFrame ℓ.side n) 0) W) b W c‖) := by
  refine ⟨div_pos (Real.exp_pos _) (KernelMass.zero_lt_partitionFn _), ?_⟩
  unfold bondKernel contourFit logPartitionGap
  simp only
  rw [Real.log_div (Real.exp_pos _).ne' (KernelMass.zero_lt_partitionFn _).ne', Real.log_exp]; ring
end YangMills.Construction.TorusLumps

namespace YangMills.Construction.KernelVariation
open scoped Quaternion
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours
open YangMills.Construction.TorusFields YangMills.Construction.TorusLumps
noncomputable def kernelAlongPerturbation (ℓ : StepParameters) (x : ℝ) {n : ℕ} [NeZero n]
    (W : (stepBlockFrame ℓ.side n).GaugeField 0) (V : TorusField n) {k : ℕ}
    (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ) : ℝ :=
  averagedKernel ℓ x W (readAtLevel (stepBlockFrame ℓ.side n) 1 (perturb c X τ V))
def KernelAlongPerturbationBounds : Prop :=
  ∃ Cp : ℝ, 1 ≤ Cp ∧ ∀ (ℓ : StepParameters) (x : ℝ), 1 ≤ ℓ.coupling → 1 ≤ x → ∀ (n : ℕ) [NeZero n]
    (W : (stepBlockFrame ℓ.side n).GaugeField 0) (V : TorusField n) (k : ℕ) (c : Fin k → TorusBond n)
    (X : Fin k → imaginaryQuaternions), AreUnitVectors X →
    ContDiff ℝ 40 (kernelAlongPerturbation ℓ x W V c X) ∧ (∀ τ, 0 ≤ kernelAlongPerturbation ℓ x W V c X τ) ∧
    (∀ τ, ∀ i ≤ 40, ‖iteratedFDeriv ℝ i (kernelAlongPerturbation ℓ x W V c X) τ‖ ≤
      (Cp * (ℓ.coupling * x) * ((k : ℝ) + 1) ^ 2) ^ i * kernelAlongPerturbation ℓ x W V c X τ) ∧
    ∀ τ, kernelAlongPerturbation ℓ x W V c X τ ≤
      Real.exp (2 * (ℓ.coupling * x) * k) * kernelAlongPerturbation ℓ x W V c X 0
end YangMills.Construction.KernelVariation
end
