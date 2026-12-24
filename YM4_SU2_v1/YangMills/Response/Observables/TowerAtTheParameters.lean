import YangMills.Polymers.Contours.ColdRenormalizationStep
import YangMills.Response.Observables.ColdConditionsOfAResponse
import YangMills.Response.Observables.ColdRegimeBounds
import YangMills.Polymers.Observables.WilsonResponses
import YangMills.Polymers.Observables.ChainStatesAndDensities
noncomputable section
namespace YangMills.Construction.WeightedResponses
open TorusLumps
variable {ℓ : StepParameters}
theorem StageTower.stage_functional_eq (T : StageTower ℓ) {β : ℝ} (hW : T.base.functional = wilsonWeight β) :
    ∀ u, (∀ i < u, (T.stage i).coupling = (couplingFlow ℓ β i).1) → (T.stage u).functional = (couplingFlow ℓ β u).2
  | 0, _ => hW
  | u + 1, hc => by
    show kernelImage ℓ (T.stage u).coupling (T.stage u).functional =
      kernelImage ℓ (couplingFlow ℓ β u).1 (couplingFlow ℓ β u).2
    rw [T.stage_functional_eq hW u (fun i hi => hc i (by omega)), hc u (by omega)]
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction.ResponseInTheExpansion
variable {ℓ : TorusLumps.StepParameters}
def HoldsOnParameterFamiliesWith (Q : ColdStepAtMirrorFrames.StepParameters → Prop)
    (P : RenormalizationStepParameters.ParameterAssignment → ℝ → Prop) : Prop :=
  ∀ a : ℝ, 1 ≤ a → ∃ (L₀ : ℕ) (rt₀ : RenormalizationStepParameters.ChainParameters → ℝ) (C₀ : ℝ), (∀ c, 0 < rt₀ c) ∧ ∀ L : ℕ, Odd L → L₀ ≤ L →
    ∀ T : RenormalizationStepParameters.ParameterAssignment, T.coupling = a → T.side = L → T.Admissible → T.ColdStepHolds →
      T.HoldsFrom Q → T.rt ≤ rt₀ T.toChainParameters → C₀ ≤ T.derivBound →
      ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → StepReturn.ExpansionReturnsAt (T.stepParameters y) →
        (∀ β : ℝ, y ≤ β → TorusLumps.HasExpansion (T.stepParameters y) 0 β (TorusLumps.wilsonWeight β)) → P T y
theorem HoldsOnParameterFamiliesWith.mono {Q : ColdStepAtMirrorFrames.StepParameters → Prop}
    {P P' : RenormalizationStepParameters.ParameterAssignment → ℝ → Prop}
    (h : HoldsOnParameterFamiliesWith Q P) (hm : ∀ T y, P T y → P' T y) : HoldsOnParameterFamiliesWith Q P' := by
  intro a ha; obtain ⟨L₀, r, C, hr, hL⟩ := h a ha
  refine ⟨L₀, r, C, hr, fun L ho h₀ T hTa hTL hT hCold hQ ht hC => ?_⟩
  obtain ⟨y₀, hy⟩ := hL L ho h₀ T hTa hTL hT hCold hQ ht hC
  exact ⟨y₀, fun y hmin hret hW => hm T y (hy y hmin hret hW)⟩

abbrev HoldsOnParameterFamilies := HoldsOnParameterFamiliesWith WeightedResponses.SelectedColdRegimeAt

def flowCouplings (ℓ : TorusLumps.StepParameters) (β : ℝ) : ℕ → ℝ := fun j => (TorusLumps.couplingFlow ℓ β j).1
theorem abs_sub_le_mul_nat_sub_of_succ_le {f : ℕ → ℝ} (B : ℝ) {u v : ℕ} (huv : u ≤ v)
    (h : ∀ i, u ≤ i → i < v → |f (i + 1) - f i| ≤ B) : |f v - f u| ≤ B * ((v - u : ℕ) : ℝ) := by
  have hd := dist_le_Ico_sum_of_dist_le (f := f) (d := fun _ => B) huv
    (fun {i} hui hiv => by rw [Real.dist_eq, abs_sub_comm]; exact h i hui hiv)
  rw [abs_sub_comm]; simpa only [Real.dist_eq, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm] using hd
theorem flowCouplings_abs_sub_le (ℓ : TorusLumps.StepParameters) (β : ℝ) {u v : ℕ} (huv : u ≤ v)
    (h : ∀ i, u ≤ i → i < v → |flowCouplings ℓ β (i + 1) - flowCouplings ℓ β i| ≤ 2 * ℓ.B) :
    |flowCouplings ℓ β v - flowCouplings ℓ β u| ≤ 2 * ℓ.B * ((v - u : ℕ) : ℝ) :=
  abs_sub_le_mul_nat_sub_of_succ_le (2 * ℓ.B) huv h
structure StageTower.StartsAtWilson (T : WeightedResponses.StageTower ℓ) (β : ℝ) : Prop where
  depth_eq : T.base.depth = 0
  functional_eq : T.base.functional = TorusLumps.wilsonWeight β
  eq_basePoint : ∀ ω : T.base.labels.Ω, ω = T.basePoint
  measure_basePoint : T.base.labels.μ {T.basePoint} = 1
  labelWeight_eq : ∀ (n : ℕ) [NeZero n] (W : TorusFields.TorusField n) (Y : Finset (TorusFields.TorusSite n))
    (ω : Y → T.base.labels.Ω),
    T.base.labelWeight n W Y ω =
      open Classical in
      if Y = TorusLumps.thickening (2 * TorusLumps.clusterRange T.base.coupling) (TorusLumps.torusHotSites ℓ W) then
        TorusLumps.wilsonWeight β n W else 0
structure IsTowerAtParameters (Tb : RenormalizationStepParameters.ParameterAssignment) (y : ℝ) (T : WeightedResponses.StageTower (Tb.stepParameters y))
    (β : ℝ) (k : ℕ) : Prop where
  startsAtWilson : StageTower.StartsAtWilson T β
  coupling_eq : ∀ j ≤ k + 1, (T.stage j).coupling = (TorusLumps.couplingFlow (Tb.stepParameters y) β j).1
  onFamily : ∀ j ≤ k, (T.stage j).toStepSetup.OnParameters Tb y
variable {Tb : RenormalizationStepParameters.ParameterAssignment} {y β : ℝ}
theorem IsTowerAtParameters.mono {T : WeightedResponses.StageTower (Tb.stepParameters y)} {k k' : ℕ}
    (hT : IsTowerAtParameters Tb y T β k) (hk : k' ≤ k) : IsTowerAtParameters Tb y T β k' := ⟨hT.startsAtWilson,
    fun i hi => hT.coupling_eq i (hi.trans (Nat.succ_le_succ hk)), fun i hi => hT.onFamily i (hi.trans hk)⟩
theorem IsTowerAtParameters.le_flowCouplings {T : WeightedResponses.StageTower (Tb.stepParameters y)} {k i : ℕ}
    (hT : IsTowerAtParameters Tb y T β k) (hi : i ≤ k) : y ≤ flowCouplings (Tb.stepParameters y) β i := by
  change y ≤ (TorusLumps.couplingFlow (Tb.stepParameters y) β i).1
  rw [← hT.coupling_eq i (Nat.le_succ_of_le hi)]; exact (hT.onFamily i hi).le_coupling
theorem IsTowerAtParameters.stage_functional_eq {T : WeightedResponses.StageTower (Tb.stepParameters y)} {k : ℕ}
    (hT : IsTowerAtParameters Tb y T β k) (u : ℕ) (hu : u ≤ k + 1) :
    (T.stage u).functional = (TorusLumps.couplingFlow (Tb.stepParameters y) β u).2 :=
  T.stage_functional_eq hT.startsAtWilson.functional_eq u (fun i hi => hT.coupling_eq i (hi.le.trans hu))
end YangMills.Construction.ResponseInTheExpansion
end
