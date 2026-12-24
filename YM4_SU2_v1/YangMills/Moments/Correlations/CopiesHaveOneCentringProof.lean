import YangMills.Response.Observables.ColdConditionsHaveOneConstantProof
import YangMills.Response.Correlations.ResponsesAreCarriedByAnIsometry
import YangMills.Moments.Correlations.CopiesAboutASiteProof
open MeasureTheory
namespace YangMills.Construction.SmallTorusCopies
open TorusFields TorusLumps RenormalizationStepParameters WeightedResponses ResponseInTheExpansion TestFunctions
private noncomputable def cellReflection (c : ℕ) (k : Fin 4 → ℕ) (hk : ∀ i, k i = 0 ∨ k i = 1) : TorusIsometry where
  axisPerm := 1
  axisSign := fun i => (-1) ^ k i
  offset := fun i => (k i : ℤ) * (c : ℤ)
  axisSign_unit := fun i => by
    rcases hk i with h | h <;> simp [h]
private theorem reflectedWeight_transported (a₀ : ℝ) (M m : ℕ) (k : Fin 4 → ℕ) (hk : ∀ i, k i = 0 ∨ k i = 1)
    (h : EuclideanFourSpace → ℝ) :
    WeightTransported (cellReflection M k hk) (reflectedWeight (m := m) a₀ M 0 h) (reflectedWeight a₀ M k h) := by
  intro p p' hp; unfold reflectedWeight
  apply congrArg h; unfold reflectedPoint
  congr 1; funext μ; rw [hp]
  rcases hk μ with e | e <;> simp [doubledSiteImage, cellReflection, e]
theorem reflectedCopy_mean (hH : FieldHaar.HaarInvariantUnderSymmetries) (β a₀ : ℝ) (M : ℕ) [NeZero M]
    (h : EuclideanFourSpace → ℝ) (k : Fin 4 → Fin 2) {n : ℕ} [NeZero n] (hn : n = 2 * M) : (∫ W, curvatureObservable
    (reflectedWeight a₀ M (fun i => (k i : ℕ)) h) W ∂(wilsonLaw β n)) = wilsonCentre β a₀ M h := by
  subst n; have hk (i) : (k i : ℕ) = 0 ∨ (k i : ℕ) = 1 := by omega
  let g := cellReflection M (fun i => (k i : ℕ)) hk; obtain ⟨Ψ, hp, hc⟩ := (hH (2 * M)).2 g
  have he := TorusIsometry.measurableEmbedding_of_transports hp.measurable hc
  unfold wilsonCentre
  rw [← (measurePreserving_wilsonLaw β hp he (fun U => wilsonAction_of_transports (hc U))).integral_comp he]
  refine integral_congr_ae (ae_of_all _ fun U => sum_plaquettes_mapPlaquette g _ _ fun p hP => ?_)
  rw [weight_mapPlaquette (reflectedWeight_transported a₀ M (2 * M) _ hk h) hP,
    show plaquetteEnergyOf (Ψ U) (g.mapPlaquette p) = plaquetteEnergyOf U p from plaquetteEnergy_mapPlaquette (hc U) p]
end YangMills.Construction.SmallTorusCopies
