import YangMills.Polymers.Contours.EffectiveDensityOfAStep
noncomputable section

namespace YangMills.Construction.TorusLumps
open YangMills.Construction.TorusFields
def wilsonWeight (β : ℝ) : TorusFunctional := fun n W =>
  if h : n = 0 then 0 else
    haveI : NeZero n := ⟨h⟩
    Real.exp (-β * wilsonAction Finset.univ W)
def WilsonWeightHasExpansion : Prop := ∃ C₀ : ℝ, ∀ ℓ : StepParameters, ℓ.Admissible →
    C₀ ≤ ℓ.derivBound → ∀ β : ℝ, ℓ.y₁ ≤ β → HasExpansion ℓ 0 β (wilsonWeight β)

open Classical in
def expansionCoupling (p : StepParameters) (t : ℕ) (x : ℝ) (D : TorusFunctional) : ℝ :=
  if h : ∃ x' : ℝ, HasExpansion p (t + 1) x' (kernelImage p x D) then h.choose else x
def couplingFlow (p : StepParameters) (β : ℝ) : ℕ → ℝ × TorusFunctional
  | 0 => (β, wilsonWeight β)
  | t + 1 => (expansionCoupling p t (couplingFlow p β t).1 (couplingFlow p β t).2,
      kernelImage p (couplingFlow p β t).1 (couplingFlow p β t).2)
end YangMills.Construction.TorusLumps
