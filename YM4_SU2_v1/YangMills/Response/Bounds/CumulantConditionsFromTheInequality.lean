import YangMills.Response.Bounds.ConditionsFromTheInequality
import YangMills.Response.Bounds.ConditionsOnTheAdmissibleConstants
namespace YangMills.Construction.AdmissibleConstants
def CumulantConditionsOfInequality : Prop := ∀ (L : ℕ) (IsAdmissible : ℕ+ → ℝ → Prop) (A v M : ℝ),
    Conventions.IsAdmissibleBlockingFactor L → (∀ K β, IsAdmissible K β → 0 < β) → 1 ≤ A → 1 ≤ v → 1 ≤ M →
    SeparatedMoments.CopyInequalityOnRelation L IsAdmissible A v → ClusterConditions L M IsAdmissible A v
end YangMills.Construction.AdmissibleConstants
