import YangMills.Gibbs.DerivativesAlongAListProof
namespace YangMills.Construction.SmoothSlices
open IteratedDerivative
variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
theorem contDiffAt_iteratedFDeriv_slice (G : P × Q → ℝ) (j m : ℕ) (w : Fin j → P) (η₀ : Q) (hG : ContDiffAt ℝ
    (m + j : ℕ) G (0, η₀)) : ContDiffAt ℝ m (fun η => iteratedFDeriv ℝ j (fun τ => G (τ, η)) 0 w) η₀ := by
  let f : Q × P → ℝ := fun z => G (z.2, z.1)
  have hf : ContDiffAt ℝ (m + j : ℕ) f (η₀, 0) := hG.comp (η₀, 0) (contDiffAt_snd.prodMk contDiffAt_fst)
  exact contDiffAt_iteratedFDeriv_snd_slice derivAlongRulesHold_proof f η₀ 0 w hf
end YangMills.Construction.SmoothSlices
