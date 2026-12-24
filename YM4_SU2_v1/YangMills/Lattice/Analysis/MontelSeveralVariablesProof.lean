import YangMills.Lattice.Coordinates.HolomorphyAndPowerSeries
open Filter Set Topology
namespace YangMills.Construction.ComplexAnalysis.Montel
open YangMills.Construction.Coordinates
variable {n : ℕ}
open scoped UniformConvergence
/-- Schwarz gives equicontinuity on the open set. Arzelà–Ascoli in the
compact-open topology supplies a locally uniformly convergent subsequence. -/
theorem exists_holomorphic_subseq {O : Set (ComplexCoordinates n)} (hO : IsOpen O) (f : ℕ → ComplexCoordinates n → ℂ)
    (hf : ∀ j, ComplexCoordinates.IsHolomorphicIn (N' := 1) O fun z _ => f j z) {M : ℝ} (hM : ∀ j, ∀ z ∈ O,
    ‖f j z‖ ≤ M) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ComplexCoordinates n → ℂ, ComplexCoordinates.IsHolomorphicIn
    (N' := 1) O (fun z _ => g z) ∧ ∀ z ∈ O, Tendsto (fun l => f (φ l) z) atTop (𝓝 (g z)) := by
  classical
  letI : LocallyCompactSpace O := hO.locallyCompactSpace
  let F : ℕ → C(O, ℂ) := fun j => ⟨fun z => f j z, (continuousOn_pi.1 (hf j).2.1 0).domRestrict⟩
  have hE : Equicontinuous (fun g : range F => (g.val : O → ℂ)) := by
    refine fun x => Metric.equicontinuousAt_iff.mpr fun ε hε => ?_
    obtain ⟨δ,hδ,hvar⟩ := ComplexCoordinates.variation_lt_of_bounded hO x.2 M hε; refine ⟨δ,hδ,fun z hz => ?_⟩
    rintro ⟨_, j, rfl⟩; rw [dist_comm]; exact hvar _ (hf j) (hM j) z hz
  have hK : IsCompact (closure (range F)) := by
    letI : T2Space (O →ᵤ[{K | IsCompact K}] ℂ) := UniformOnFun.t2Space_of_covering
      (eq_univ_iff_forall.mpr fun x => mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun g : C(O, ℂ) => (g : O → ℂ)) (𝔖 := {K | IsCompact K}) (fun _ h => h)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
      (fun K _ => hE.equicontinuousOn K) ?_
    refine fun _ _ x _ => ⟨Metric.closedBall 0 M, isCompact_closedBall _ _, ?_⟩; rintro _ ⟨j, rfl⟩
    change f j x ∈ Metric.closedBall 0 M; simpa using hM j x x.2
  obtain ⟨g, -, φ, hφ, hg⟩ := hK.tendsto_subseq (x := F) fun j => subset_closure (mem_range_self j)
  let G (z : ComplexCoordinates n) := if hz : z ∈ O then g ⟨z,hz⟩ else 0
  have hlim : TendstoLocallyUniformlyOn (fun l => f (φ l)) G atTop O := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe,
      show G ∘ ((↑) : O → ComplexCoordinates n) = (g : O → ℂ) from funext fun z => dif_pos z.2]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hg
  have hd (j) := (ComplexCoordinates.HolomorphicDifferentiable.holomorphicIn_scalar_iff.mp (hf (φ j))).2
  have ha := ComplexCoordinates.PowerSeriesHolomorphy.analyticOnNhd_of_limit hO hd hlim
  exact ⟨φ, hφ, G, ComplexCoordinates.HolomorphicDifferentiable.holomorphicIn_scalar_iff.mpr
    ⟨hO, ha.differentiableOn⟩, fun _ hz => hlim.tendsto_at hz⟩
end YangMills.Construction.ComplexAnalysis.Montel
