import Solution.WilsonModelProof

open Filter MeasureTheory
open scoped Topology
namespace YangMills.Wilson
open Construction

/-- One volume subsequence at this cutoff gives every separated centered moment of
the prescribed infinite-volume Gibbs limit. -/
theorem volume_moments_at_state {L : ℕ} [NeZero L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (K : ℕ+) {β : ℝ} (hb : 0 < β)
    {ν : Measure (InfiniteLattice.GaugeField (PeriodicLattice.meshSize L (K:ℤ)))}
    (hν : InfiniteLattice.IsInfiniteVolumeLimit L K β ν) :
    ∃ m : ℕ → ℕ+, Tendsto (fun j => physicalSide L (m j)) atTop atTop ∧
      ∀ n (X : TestSpaces.SepTupleOfCard n), Tendsto (fun j => (centeredMoment su2Model L (m j) K β X.1:ℂ))
         atTop (𝓝 (InfiniteLattice.centeredMoment ν X.1)) := by
  obtain ⟨u, hside, hnear⟩ := FamiliesOfLimits.torusCenteredMomentsAlongGrowingTori
    TheStatementsProvedTogether.cutoff_cover_periodic_lift TheStatementsProvedTogether.functions_of_link_subsets
    WilsonLaw.liftedWilsonMeasure_isProbability PeriodicLattice.WilsonWeightGaugeInvariance.statement_holds
    hL (fun _ => K) (fun _ => β) (fun _ => hb) (fun _ => ν) (fun _ => hν) fun j => ((j : ℕ) : ℝ)
  let m (j : ℕ) : ℕ+ := u j.succPNat
  have hsucc : Tendsto Nat.succPNat atTop atTop := tendsto_atTop_atTop.2 fun b =>
    ⟨(b : ℕ), fun a ha => by rw [← PNat.coe_le_coe, Nat.succPNat_coe]; omega⟩
  have hm (j : ℕ) : (j : ℝ) ≤ physicalSide L (m j) := by
    have hj : (j : ℝ) ≤ ((j.succPNat : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
    exact hj.trans (hside j.succPNat)
  have hL2 : 2 ≤ L := by have := hL.2; omega
  refine ⟨m, tendsto_atTop_mono hm tendsto_natCast_atTop_atTop, fun n X => ?_⟩
  have hX (i : Fin n) : Continuous (X.1 i) ∧ HasCompactSupport (X.1 i) :=
    ⟨(X.2.1 i).1.continuous, (X.2.1 i).2.1⟩
  have ht := ((hnear n X.1 hX).comp hsucc).add
    (tendsto_const_nhds (x := InfiniteLattice.centeredMoment ν X.1))
  rw [zero_add] at ht
  apply ht.congr
  intro j
  exact (sub_add_cancel _ _).trans (centeredMoment_eq β hL2 (m j).pos X).symm

end YangMills.Wilson
