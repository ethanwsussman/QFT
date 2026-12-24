import YangMills.Response.Contours.ColdExpansionOfFourDensitiesProofForm
import YangMills.Polymers.Contours.FloorsOfTheParameters
namespace YangMills.Construction.WeightedResponses
structure LevelShareBounds (ℓ : TorusLumps.StepParameters) (t : ℕ) (Ca : ℝ) : Prop where
  isCurvatureFamily : TorusLumps.IsCurvatureFamily ℓ Ca (ShareFamilies.levelShareFamily ℓ.coupling ℓ.side (t + 1))
  hasForm : TorusLumps.HasCurvatureForm (ShareFamilies.levelShareFamily ℓ.coupling ℓ.side (t + 1)) 1
  sum_centered_eq : ∀ (n : ℕ) [NeZero n], ℓ.n₀ ≤ n → ∀ V : TorusFields.TorusField n, TorusFields.IsCold ℓ.threshold V →
    ∑ z, TorusLumps.centered (ShareFamilies.levelShareFamily ℓ.coupling ℓ.side (t + 1)) n z V =
      TorusFields.actionAtLevel ℓ.coupling ℓ.side (t + 1) Finset.univ V
  share_trivial : ∀ (n : ℕ) [NeZero n], ℓ.n₀ ≤ n → ∀ y : TorusFields.TorusSite n,
    StepCosts.levelShare ℓ.coupling ℓ.side (t + 1) Finset.univ y (TorusFields.trivialField n) = 0
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction.ResponseInTheExpansion
open YangMills.Construction.WeightedResponses YangMills.Construction.TorusLumps YangMills.Construction.RenormalizationStepParameters YangMills.Construction.TorusFields YangMills.Construction.ShareFamilies YangMills.Construction.BlockAverages
def UnitResponseInvariant (ℓ : StepParameters) {t : ℕ} (P : ColdResponse ℓ.side t) : Prop :=
  ∀ (n : ℕ) [NeZero n], ℓ.n₀ ≤ n → ∀ (g : TorusIsometry) (y : TorusSite n) (W W' : TorusField n), IsCold ℓ.threshold W →
    g.Transports W W' → P n (g.mapSite y) W' (constOneWeight _) = P n y W (constOneWeight _)
end YangMills.Construction.ResponseInTheExpansion
namespace YangMills.Construction.ResponseInTheExpansion.CoeffUniqueness
open BlockAverages TorusFields TorusLumps ShareFamilies CouplingUniqueness RenormalizationStepParameters WeightedResponses
variable {ℓ : StepParameters}
theorem sum_centeredResponse_invariant {t : ℕ} {P : ColdResponse ℓ.side t} (hσ : 0 < ℓ.threshold)
    (hP : UnitResponseInvariant ℓ P) {n : ℕ} [NeZero n] (hn : ℓ.n₀ ≤ n) (g : TorusIsometry)
    (W W' : TorusField n) (hW : IsCold ℓ.threshold W) (hc : g.Transports W W') :
    ∑ y, centeredResponse P n y W' (constOneWeight _) = ∑ y, centeredResponse P n y W (constOneWeight _) := by
  have hb : Function.Bijective (g.mapSite (n := n)) :=
    (Finite.injective_iff_bijective).mp (mapSite_injective (g := g))
  rw [← hb.sum_comp fun y => centeredResponse P n y W' (constOneWeight _)]
  refine Finset.sum_congr rfl fun y _ => ?_; simp only [centeredResponse]
  rw [hP n hn g y W W' hW hc, hP n hn g y (trivialField n) (trivialField n) (DensityExpansion.trivialField_isCold hσ n)
    (fun x k => by split_ifs <;> simp [trivialField])]
end YangMills.Construction.ResponseInTheExpansion.CoeffUniqueness
