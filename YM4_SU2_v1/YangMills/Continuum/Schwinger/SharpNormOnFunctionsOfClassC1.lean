import YangMills.Foundations.Analysis.EuclideanNormsConesAndSummableFamilies
import YangMills.Continuum.Schwinger.CentredFunctionalOnComplexTuples
namespace YangMills.Construction.EuclideanFunctionals
open Filter Topology
namespace SharpNormC1
def ReImParts (c : SharpScale) : Prop := ∀ f ∈ C1c ℂ, (fun x => (f x).re) ∈ C1c ℝ ∧ (fun x => (f x).im) ∈ C1c ℝ ∧
    supp (fun x => (f x).re) ∪ supp (fun x => (f x).im) ⊆ supp f ∧
    c.sharpNorm (fun x => (f x).re) ≤ c.sharpNorm f ∧ c.sharpNorm (fun x => (f x).im) ≤ c.sharpNorm f
def SharpTendstoOfC1 (c : SharpScale) : Prop := ∀ (fs : ℕ → R4 → ℂ) (f : R4 → ℂ), (∀ j, 1 ≤ j → fs j ∈ C1c ℂ) →
    f ∈ C1c ℂ → TendstoC1 fs f → Tendsto (fun j => c.sharpNorm (fs j - f)) atTop (𝓝 0)
def Main : Prop := ∀ c : SharpScale, ReImParts c ∧ SharpTendstoOfC1 c
end SharpNormC1
end YangMills.Construction.EuclideanFunctionals
