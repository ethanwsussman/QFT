import YangMills.Gibbs.Coordinates.BondsOfTheTorusLatticeAndThePeriodicExtension
import YangMills.Foundations.Analysis.WeakIntegralConvergence
noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace YangMills.Construction.InfiniteLattice
def IsWeakLimitAlongSides (L K : ℕ) (β : ℝ) (ν : Measure (GaugeField (PeriodicLattice.meshSize L (K : ℤ)))) :
    Prop := IsProbabilityMeasure ν ∧ ∃ n : ℕ → ℕ, (∀ i, 0 < n i) ∧ Tendsto
    (fun i => PeriodicLattice.torusSide L (n i)) atTop atTop ∧ ∀ F : GaugeField (PeriodicLattice.meshSize L (K : ℤ)) →
    ℂ, Continuous F → Tendsto (fun i => ∫ U, F U ∂liftedWilsonMeasure L (n i) K β) atTop (𝓝 (∫ U, F U ∂ν))
/-- The same weakly convergent torus subsequence, shifted to have positive
exponents, converges against complex continuous observables. -/
theorem IsInfiniteVolumeLimit.weakLimitAlongSides {L K : ℕ} {β : ℝ}
    {ν : Measure (GaugeField (PeriodicLattice.meshSize L (K : ℤ)))} (h : IsInfiniteVolumeLimit L K β ν) (hL : 1 < L)
    (hProb : ∀ m, 0 < m → IsProbabilityMeasure (liftedWilsonMeasure L m K β)) : IsWeakLimitAlongSides L K β ν := by
  obtain ⟨hν, φ, hφ, hWeak⟩ := h
  let n (j : ℕ) := φ (j + 1)
  have hn (j : ℕ) : 0 < n j := (Nat.succ_pos j).trans_le hφ.le_apply
  have hm (j : ℕ) : IsProbabilityMeasure (liftedWilsonMeasure L (n j) K β) := hProb _ (hn j)
  have hshift : Tendsto (fun j : ℕ => j + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hSide : Tendsto (PeriodicLattice.torusSide L) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (L : ℝ) by exact_mod_cast hL)).const_mul_atTop two_pos
  refine ⟨hν, n, hn, hSide.comp (hφ.tendsto_atTop.comp hshift), fun F hF => ?_⟩
  exact WeakIntegralConvergence.rclike_of_real (μ := fun j => liftedWilsonMeasure L (n j) K β) (ν := ν)
    (fun g => (hWeak g).comp hshift) (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩)

variable {a : ℝ}
def periodSubgroup (ν : Measure (GaugeField a)) : AddSubgroup (LatticePoint a) where
  carrier := {v | IsSymmetricUnder ν (shift v)}
  zero_mem' := fun A _ => by rw [shift_actOn_zero]
  add_mem' := fun {v w} hv hw A hA => by rw [shift_actOn_add, hv _ (hA.actOn _), hw A hA]
  neg_mem' := fun {v} hv A hA => by rw [← hv _ (hA.actOn _), ← shift_actOn_add, add_neg_cancel, shift_actOn_zero]
end YangMills.Construction.InfiniteLattice
