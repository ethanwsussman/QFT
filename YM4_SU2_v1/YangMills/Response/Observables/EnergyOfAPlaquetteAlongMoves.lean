import YangMills.Polymers.Contours.MovesOfFreeBondsForm
open scoped Quaternion
namespace YangMills.Construction.WeightedResponses
open TorusFields BlockAverages
noncomputable def plaquetteEdges {n : ℕ} (x : TorusSite n) (μ ν : Fin 4) : Fin 4 → TorusBond n :=
  ![(x, μ), (x + TorusFields.unitStep n μ, ν), (x + TorusFields.unitStep n ν, μ), (x, ν)]
def PlaquetteEnergyBound (M : ℝ) : Prop :=
  ∀ (n k : ℕ) (U : TorusField n) (x : TorusSite n) (μ ν : Fin 4) (b : Fin k → TorusBond n)
    (X : Fin k → imaginaryQuaternions),
    ContDiff ℝ ⊤ (fun s : Fin k → ℝ => plaquetteEnergy (perturb b X s U) x μ ν) ∧
    (k ≤ 3 → AreUnitVectors X → |mixedDeriv (fun V : TorusField n => plaquetteEnergy V x μ ν) U b X| ≤ M) ∧
    ∀ l, (∀ i, plaquetteEdges x μ ν i ≠ b l) → mixedDeriv (fun V : TorusField n => plaquetteEnergy V x μ ν) U b X = 0
def PlaquetteEnergySmoothBound : Prop := ∃ M : ℝ, 0 ≤ M ∧ PlaquetteEnergyBound M
open LevelAction TorusPaths
theorem plaquetteEnergySmoothBound_holds : PlaquetteEnergySmoothBound := by
  refine ⟨2 + (8 * letterDerivBound) ^ 4, by positivity, fun n k W x μ ν c X =>
    ⟨contDiff_perturbedPlaquetteEnergy c X W (x, μ, ν), fun hk hX => ?_, fun l hl => ?_⟩⟩
  · by_cases h : 1 ≤ k
    · exact (abs_plaquetteEnergyMixedDeriv_le h hk c X hX W (x, μ, ν)).trans (le_add_of_nonneg_left (by norm_num))
    · obtain rfl : k = 0 := by omega
      unfold mixedDeriv; rw [iteratedFDeriv_zero_apply, perturb_zero]
      let q : ℍ[ℝ] := holonomy W x μ ν; have hn : ‖q‖ = 1 := TorusFields.norm_unitQuaternion _
      have hr : |q.re| ≤ 1 := (realPartCLM.le_opNorm q).trans (by rw [hn, mul_one]; exact norm_realPartCLM_le)
      exact (abs_sub _ _).trans ((add_le_add (by norm_num : |(1 : ℝ)| ≤ 1) hr).trans
        (by linarith [show 0 ≤ (8 * letterDerivBound) ^ 4 by positivity]))
  · refine plaquetteEnergyMixedDeriv_eq_zero c X W (x, μ, ν) l fun e he => ?_
    simp only [plaquetteWord, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact (hl 0).symm
    · exact (hl 1).symm
    · exact (hl 2).symm
    · exact (hl 3).symm
end YangMills.Construction.WeightedResponses
