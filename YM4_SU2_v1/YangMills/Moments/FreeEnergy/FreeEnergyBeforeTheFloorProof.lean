import YangMills.Expansion.FreeEnergy.ActionOfAColdFieldProof
import YangMills.Expansion.FreeEnergy.MassOfTheFlow
import YangMills.Flow.FreeEnergy.FreeEnergyBeforeTheFloor
import YangMills.Flow.BoundsOnWilsonsMassProof
open MeasureTheory
namespace YangMills.Construction.HullTrees
open ClusterExpansionOfAStep WeightedResponses BlockAverages FreeEnergies HaarBalls TorusFields TorusLumps TorusFrame RenormalizationStepParameters
theorem freeEnergyLowerBound_of (hM : flowFunctionalIntegral) (h3 : ExpansionBasicBounds)
    (hH : HaarMassCubicLowerBound) (hC : ColdFieldAction.ColdActionBound) : freeEnergyLowerBoundStatement := by
  obtain ⟨c', hc', hball⟩ := hH
  intro T hT; obtain ⟨N, hN0, hact⟩ := hC T hT
  have hσ := hT.σ_pos
  set c : ℝ := min (T.threshold / 5) 1 with hc; have hc0 : 0 < c := lt_min (by positivity) one_pos
  refine ⟨25 * N * c ^ 2 + T.E - 4 * Real.log c' - 12 * Real.log c,
    max T.floorMin (((4 * T.n₀ + 2 ^ 16 : ℕ) : ℝ) ^ 100), fun y hy hS β t hr n _ hn => ?_⟩
  have hy₀ : T.floorMin ≤ y := (le_max_left _ _).trans hy; have hfit := hT.fits y hy₀
  have hfl : 4 * T.n₀ + 2 ^ 16 ≤ clusterRange y := _root_.YangMills.Construction.ClusterExpansionOfAStep.BlockActivityMeasurability.le_clusterRange ((le_max_right _ _).trans hy)
  obtain ⟨hI, hpos, hmass, hZ⟩ := hM _ hfit β t n
  obtain ⟨-, f, hf, Λ, Dq, Φ, φ, hHr⟩ := (hS.at_level hr le_rfl).1
  have hx : y ≤ flowCoupling (T.stepParameters y) β t := hr t le_rfl
  set x : ℝ := flowCoupling (T.stepParameters y) β t with hxdef; have hx1 : 1 ≤ x := hfit.y₁_ge.trans hx
  have hrange : 4 * (T.stepParameters y).n₀ + 2 ^ 16 ≤ clusterRange x :=
    hfl.trans (WilsonExpansion.clusterRange_mono (zero_le_one.trans hfit.y₁_ge) hx)
  obtain ⟨h21, -, -⟩ := h3 (T.stepParameters y) t x _ f Λ Dq Φ φ hfit hfit.E_ge (by linarith) hrange hf hHr
  have hn₀ : T.n₀ ≤ n := by
    have hside : 0 < T.side := Nat.pos_of_ne_zero (NeZero.ne _)
    exact (Nat.le_mul_of_pos_left T.n₀ hside).trans (show T.side * T.n₀ ≤ n from hn.2)
  have hv : 0 < flowFunctionalAtTrivial (T.stepParameters y) β t n := hpos (trivialField n)
  rw [← hmass]
  refine (ReflectedCopies.logMass_nearOne (D := 25 * N * c ^ 2 + T.E)
    hx1 hc0 (min_le_right _ _) hc' hball hv hI hpos (@fun e he0 hec heq W hW => ?_)).2
  have h5e : 5 * e ≤ T.threshold := by linarith [(min_le_left _ _ : c ≤ T.threshold / 5)]
  have hcW : IsCold (5 * e) W := fun z μ ν _ => (hW z μ ν).trans_lt (by linarith)
  have hcσ : IsCold (T.stepParameters y).threshold W := fun z μ ν h => (hcW z μ ν h).trans_le h5e
  have hA' := hact t n hn₀ (5 * e) W (by positivity) h5e hcW
  exact ResponseInTheExpansion.StageMass.lower_of_log_expansion (hpos W) hv (zero_le_one.trans hx1)
    (hf.form n hn₀ W hcσ) (fun z => h21 n hn₀ z W hcσ) hA' (by linear_combination (25 * N) * heq)
end YangMills.Construction.HullTrees
