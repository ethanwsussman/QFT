import YangMills.Gibbs.Tests.SchwingerFunctions
import YangMills.Lattice.Coordinates.PeriodizedTestFunctions
import YangMills.Gibbs.Tests.RegularityAndSupportsOfTheUnitKernelsProof
import YangMills.Gibbs.Reflection.HalfSpacesAndSeparatedTuples
open Matrix Set

namespace YangMills.Construction.SeparatedTuplesR4
open TorusMetric
theorem norm_le_euclidNormVec (v : Fin 4 → ℝ) : ‖v‖ ≤ euclidNormVec v := TestFunctions.Periodized.norm_le_euclidean v
theorem setDistR4_pos_of_disjoint {A B : Set (Fin 4 → ℝ)} (hA : IsCompact A) (hB : IsClosed B)
    (h : Disjoint A B) : 0 < TestFunctions.setDistR4 A B := by
  obtain ⟨δ, hδ, hdisj⟩ := h.exists_thickenings hA hB
  refine (ENNReal.ofReal_pos.2 hδ).trans_le (le_iInf₂ fun a ha => le_iInf₂ fun b hb => ENNReal.ofReal_le_ofReal ?_)
  by_contra hlt; rw [not_le] at hlt
  suffices hab : dist b a < δ from Set.disjoint_left.1 hdisj (Metric.mem_thickening_iff.2 ⟨a, ha, hab⟩)
    (Metric.self_subset_thickening hδ B hb)
  · rw [dist_comm, dist_eq_norm]; exact (norm_le_euclidNormVec _).trans_lt hlt
theorem iInf_setDistR4_pos {n : ℕ} {A : Fin n → Set (Fin 4 → ℝ)} (hc : ∀ i, IsCompact (A i)) (hd : Pairwise fun i j =>
    Disjoint (A i) (A j)) : 0 < ⨅ i, ⨅ j, ⨅ _ : i ≠ j, TestFunctions.setDistR4 (A i) (A j) := by
  let d (p : {p : Fin n × Fin n // p.1 ≠ p.2}) := TestFunctions.setDistR4 (A p.1.1) (A p.1.2)
  have h : 0 < Finset.univ.inf d := (Finset.lt_inf_iff ENNReal.zero_lt_top).2 fun p _ =>
    setDistR4_pos_of_disjoint (hc p.1.1) (hc p.1.2).isClosed (hd p.2)
  exact h.trans_le (le_iInf fun i => le_iInf fun j => le_iInf fun hij =>
    Finset.inf_le (f := d) (Finset.mem_univ ⟨(i, j), hij⟩))

open InfiniteLattice (AmbientSpace)
open Metric Filter Topology
/-- A finite disjoint family of compact supports has a common positive collar. -/
theorem exists_disjoint_cthickenings {n : ℕ} {A : Fin n → Set AmbientSpace}
    (hc : ∀ i, IsCompact (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ r > 0, Pairwise fun i j => Disjoint (cthickening r (A i)) (cthickening r (A j)) := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → Disjoint (cthickening r (A i)) (cthickening r (A j)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij => ?_
    obtain ⟨r, hr, hs⟩ := (hd hij).exists_cthickenings (hc i) (hc j).isClosed
    filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
    exact hs.mono (cthickening_mono hδ.2.le _) (cthickening_mono hδ.2.le _)
  obtain ⟨r, hr, hs⟩ := (eventually_mem_nhdsWithin.and h).exists; exact ⟨r, hr, fun ⦃i j⦄ => hs i j⟩

noncomputable def SeparatedInBalls {n : ℕ} (A : Fin n → Set AmbientSpace) (R d : ℝ) : Prop := (∀ l, ∃ x,
    A l ⊆ TestFunctions.closedBallR4 x R) ∧ Pairwise fun k l => ENNReal.ofReal d ≤ TestFunctions.setDistR4 (A k) (A l)
theorem SeparatedInBalls.mono {n : ℕ} {A B : Fin n → Set AmbientSpace} {R d : ℝ}
    (h : SeparatedInBalls A R d) (hs : ∀ i, B i ⊆ A i) : SeparatedInBalls B R d := by
  refine ⟨fun i => ?_, fun i j hne => (h.2 hne).trans ?_⟩
  · obtain ⟨x, hx⟩ := h.1 i; exact ⟨x, (hs i).trans hx⟩
  · exact le_iInf₂ fun x hx => le_iInf₂ fun y hy => iInf₂_le_of_le x (hs i hx) (iInf₂_le y (hs j hy))
theorem exists_separatedInBalls {q : ℕ} {A : Fin q → Set AmbientSpace} (hc : ∀ l, IsCompact (A l))
    (hd : Pairwise fun k l => Disjoint (A k) (A l)) : ∃ R d : ℝ, 0 < R ∧ 0 < d ∧ SeparatedInBalls A R d := by
  obtain ⟨C, hC⟩ := (isCompact_iUnion hc).isBounded.exists_norm_le
  obtain ⟨d, -, hd₀, hd₁⟩ := ENNReal.lt_iff_exists_real_btwn.1 (iInf_setDistR4_pos hc hd)
  refine ⟨2 * |C| + 1, d, by positivity, ENNReal.ofReal_pos.1 hd₀, fun i => ⟨0, fun x hx => ?_⟩, ?_⟩
  · change TorusMetric.euclidNormVec (x - 0) ≤ _; rw [sub_zero]
    have hx' := (hC x (Set.mem_iUnion.2 ⟨i, hx⟩)).trans (le_abs_self C)
    linarith [Parametrix.UnitKernelSupport.euclidNormVec_le_two_mul_norm x]
  · simpa only [Pairwise, le_iInf_iff] using hd₁.le
end YangMills.Construction.SeparatedTuplesR4
