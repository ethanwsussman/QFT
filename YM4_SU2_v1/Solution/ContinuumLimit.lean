import YangMills.Assembly.NonGaussianLimit

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace YangMills

open Construction

open Construction.LimitTheorem
noncomputable section

/-- The mixture and almost every component admit smooth witnesses of non-Gaussianity. -/
def SeparatedLimitData (L : ℕ) (K m : ℕ → ℕ+) (β : ℕ → ℝ)
    (ν : ∀ j, Measure (InfiniteLattice.GaugeField (PeriodicLattice.meshSize L (K j : ℤ)))) : Prop :=
  ∃ (S : CumulantFamily) (X₂ : TestSpaces.SepTupleOfCard 2) (X₄ : TestSpaces.SepTupleOfCard 4),
    (∀ n (X : TestSpaces.SepTupleOfCard n), let z : ℂ := TestSpaces.centredOfCumulants S ⟨n,X⟩
      Tendsto (fun j => InfiniteLattice.centeredMoment (ν j) X.1) atTop (𝓝 z) ∧
      Tendsto (fun j => su2_centeredMoment L (m j) (K j) (β j) X) atTop (𝓝 z)) ∧
    (∀ i, ContDiff ℝ ∞ (X₂.1 i)) ∧ 0 < S 2 le_rfl X₂ ∧
    (∀ i, ContDiff ℝ ∞ (X₄.1 i)) ∧ 0 < S 4 (by decide) X₄ ∧
    ∃ (D : SystemsWithFiveBounds.LimitConstants) (A : SeparatedTuples.DecompositionData),
      D.Valid ∧ SystemsWithFiveBounds.LimitProperties D S ∧
      A.IsMixtureOf (centredOf S) ∧ (∀ ξ, SystemsWithFiveBounds.ComponentProperties D (A.comp ξ)) ∧
        ∀ᵐ ξ ∂A.law, ∃ X : TestSpaces.SepTupleOfCard 4,
          (∀ i, ContDiff ℝ ∞ (X.1 i)) ∧ 0 < connectedFn (A.comp ξ) X

/-- Uniform bounds give the ultraviolet slope on the entire input sequence.
For the moments, choose infinite-volume states first and then use compactness. -/
theorem su2_continuum_limit_of_bounded_runs
    {p : TorusLumps.StepParameters} {Bs g : ℝ}
    (hL : Conventions.IsAdmissibleBlockingFactor p.side)
    (hc : TotalDensitySystem.CouplingConditions p Bs g)
    (K : ℕ → ℕ+) (β : ℕ → ℝ) (hK : Tendsto (fun j => (K j : ℕ)) atTop atTop)
    (hβ : ∀ j, 0 < β j)
    (hp : ∀ j, TotalDensitySystem.BoundedPair p Bs g (K j) (β j)) :
    Tendsto (fun j => β j / ((K j : ℝ) * Real.log p.side))
      atTop (𝓝 (11 / (3 * Real.pi ^ 2) : ℝ)) ∧
    ∃ (φ : ℕ → ℕ) (m : ℕ → ℕ+) (ν : ∀ j, Measure (InfiniteLattice.GaugeField
          (PeriodicLattice.meshSize p.side ((K (φ j) : ℕ) : ℤ)))),
      StrictMono φ ∧
      (∀ j, InfiniteLattice.IsInfiniteVolumeLimit p.side (K (φ j)) (β (φ j)) (ν j)) ∧
      Tendsto (fun j => PeriodicLattice.torusSide p.side (m j)) atTop atTop ∧
      SeparatedLimitData p.side (K ∘ φ) m (β ∘ φ) ν := by
  obtain ⟨δ, hδ, herr⟩ := hc.flow.asymptotically_free
  have hratio : Tendsto (fun j => β j / Real.log (1 / PeriodicLattice.meshSize p.side
      ((K j : ℕ) : ℤ))) atTop (𝓝 SystemsWithFiveBounds.asymptoticFreedomSlope) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j => herr _ _ (K j).pos (hp j))
      (hδ.comp hK)
  have hslope : SystemsWithFiveBounds.asymptoticFreedomSlope = 11 / (3 * Real.pi ^ 2) := by
    unfold SystemsWithFiveBounds.asymptoticFreedomSlope
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [hslope] at hratio
    apply hratio.congr
    intro j
    rw [NonGaussianLimits.log_inv_meshSize (lt_of_lt_of_le (by decide : 0 < 13) hL.2)]
  have hstate (j : ℕ+) := TheStatementsProvedTogether.infinite_volume_limits_exist p.side (K j.val)
    hL (K j.val).pos _ (hβ j.val)
  choose ν hν using hstate
  let Q : SystemsWithFiveBounds.PairSequence p.side (TotalDensitySystem.BoundedPair p Bs g) :=
    ⟨fun j => K j.val, hK.comp tendsto_PNat_val_atTop_atTop,
      fun j => β j.val, fun j => hp _, ν, hν⟩
  obtain ⟨ψ, hψ, S, hψmono, hS⟩ := hc.volumeFirstLimits Q
  let Q' := Q.subseq ψ hψ
  obtain ⟨C, hC, hv, hNG, _, hErg⟩ := hc.constants
  obtain ⟨X₂, hs₂, hpos₂⟩ := hNG.two_pos
  let Y₂ (u : ℕ) : TestSpaces.SepTupleOfCard 2 :=
    ⟨TotalDensities.dyadicRescale u X₂.1, NonGaussianLimits.dyadicRescale_mem u X₂⟩
  have hY₂ (u : ℕ) (k : Fin 2) : ContDiff ℝ ∞ ((Y₂ u).1 k) := (hs₂ k).comp (by fun_prop)
  obtain ⟨X, hsX, hpos₄⟩ := hNG.four_pos
  let Y (u : ℕ) : TestSpaces.SepTupleOfCard 4 :=
    ⟨TotalDensities.dyadicRescale u X.1, NonGaussianLimits.dyadicRescale_mem u X⟩
  have hY (u : ℕ) (k : Fin 4) : ContDiff ℝ ∞ ((Y u).1 k) := (hsX k).comp (by fun_prop)
  have hAss := hErg Q' S hS
  obtain ⟨A, hA, hsym, hos⟩ := hAss.decomposition
  have hUniform := hv Q' S hS
  have hCumulants := hAss.limit.conditions.cumulants_eq
  obtain ⟨u₂, hs₂⟩ := AxialTransfer.positive_at_scale hUniform hCumulants
    (by decide : 2 ≤ 2) (by decide) X₂ hpos₂
  obtain ⟨u, hs₄⟩ := AxialTransfer.positive_at_scale hUniform hCumulants
    (by decide : 2 ≤ 4) (by decide) X hpos₄
  have hcomp : ∀ᵐ ξ ∂A.law, ∃ Z : TestSpaces.SepTupleOfCard 4,
      (∀ i, ContDiff ℝ ∞ (Z.1 i)) ∧ 0 < connectedFn (A.comp ξ) Z := by
    filter_upwards [AxialTransfer.component_positive hUniform hAss.limit.symmetries hA
      hsym X hpos₄] with ξ hξ
    obtain ⟨i, hi⟩ := hξ
    exact ⟨Y i, hY i, hi⟩
  obtain ⟨m, hm, hlim⟩ := FamiliesOfLimits.torusCenteredMomentsAlongGrowingTori
    TheStatementsProvedTogether.cutoff_cover_periodic_lift TheStatementsProvedTogether.functions_of_link_subsets
    WilsonLaw.liftedWilsonMeasure_isProbability PeriodicLattice.WilsonWeightGaugeInvariance.statement_holds
    hL Q'.cutoff Q'.coupling (fun j => hβ (ψ j).val) Q'.state Q'.isLimit
    (fun j => ((Q'.cutoff j : ℕ) : ℝ))
  have hside : Tendsto (fun j => PeriodicLattice.torusSide p.side (m j)) atTop atTop :=
    tendsto_atTop_mono hm (tendsto_natCast_atTop_atTop.comp Q'.tendsto_cutoff)
  let i := Nat.succPNat
  have hi : Tendsto i atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.succ_le_succ h)
      (fun b => ⟨b.val, Nat.le_succ _⟩)
  let φ (j : ℕ) := (ψ (i j)).val
  have hmono : StrictMono φ := fun _ _ h => hψmono (Nat.succ_lt_succ h)
  refine ⟨φ, fun j => m (i j), fun j => Q'.state (i j), hmono,
    fun j => Q'.isLimit (i j), hside.comp hi,
    S, Y₂ u₂, Y u, ?_, hY₂ u₂, hs₂, hY u, hs₄, C, A, hC, hAss.limit, hA, hos, hcomp⟩
  · intro n X
    have hStateMoment : Tendsto (fun j => InfiniteLattice.centeredMoment (Q'.state j) X.1) atTop
        (𝓝 (TestSpaces.centredOfCumulants S ⟨n,X⟩ : ℂ)) := by
      have h := TheStatementsProvedTogether.limit_representative_identifications
        p.side hL Q'.cutoff Q'.state (fun j => (Q'.isLimit j).1) S hS ⟨n,X⟩
      simpa only [Function.comp_def, evalOnMap, centredOf, TupleLists.ofList_toList,
        InfiniteLattice.centeredMoment, Probability.complexExpectation, integral_complex_ofReal,
        ← Complex.ofReal_sub, ← Complex.ofReal_prod, InfiniteLattice.CutoffRepresentative.centredProduct,
        InfiniteLattice.CutoffRepresentative.centredSmearedField] using
        (Complex.continuous_ofReal.tendsto _).comp h
    refine ⟨hStateMoment.comp hi, ?_⟩
    have hX (k : Fin n) : Continuous (X.1 k) ∧ HasCompactSupport (X.1 k) :=
      ⟨(X.2.1 k).1.continuous, (X.2.1 k).2.1⟩
    have ht := (hlim n X.1 hX).add hStateMoment
    rw [zero_add] at ht
    exact (ht.comp hi).congr fun j => sub_add_cancel _ _

end
end YangMills
