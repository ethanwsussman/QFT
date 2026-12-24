import YangMills.Continuum.Symmetry.RadialMollifiers
noncomputable section
namespace YangMills.Construction.ForwardTube
def forwardTubePow (q : ℕ) : Set (Fin q → ℂ × ℂ) := Set.univ.pi fun _ => forwardTube
def conjTuple {p : ℕ} (z : Fin p → ℂ × ℂ) : Fin p → ℂ × ℂ := fun i => conjPair (z i)
def orderedTimeTuples (p : ℕ) (η : ℝ) : Set (Fin p → RealPlane) :=
  {w | (∀ hp : 0 < p, w ⟨0, hp⟩ 0 > η / 4) ∧
    ∀ (k : ℕ) (hk : k + 1 < p), w ⟨k + 1, hk⟩ 0 - w ⟨k, by omega⟩ 0 > η / 2}
end YangMills.Construction.ForwardTube
end
