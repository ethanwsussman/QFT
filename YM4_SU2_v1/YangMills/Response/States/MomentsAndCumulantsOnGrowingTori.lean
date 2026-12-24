import YangMills.Response.States.WilsonsLawIsAProbabilityProof
import YangMills.Foundations.Analysis.FiniteCenteredMoments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import YangMills.Response.Fields.PeriodisationAndThreeIdentitiesOfTheCoveringProof
import YangMills.Response.Model.WhatALimitInheritsForm
import YangMills.Continuum.Limits.RepresentativeAndTheIdentifications
noncomputable section
open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction
open Topology

namespace YangMills.Construction.FamiliesOfLimits
open InfiniteLattice Probability

private def faceObservable {a : ℝ} (hF : FieldsAtSpacing.FaceFunctionProperties a)
    (p : ElementaryPlaquette a) : GaugeField a →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun U => faceEnergy U p) (continuous_faceEnergy p)
    2 (fun U => by
      obtain ⟨h₁, h₂⟩ := hF.1 p U
      simpa only [Real.norm_eq_abs, abs_of_nonneg h₁] using h₂)

private theorem centeredMoment_real {a : ℝ} (μ : Measure (GaugeField a)) {n : ℕ} (f : Fin n → AmbientSpace → ℝ) :
    centeredMoment μ f = (∫ U, ∏ i, (smearedEnergy (f i) U - ∫ V, smearedEnergy (f i) V ∂μ) ∂μ : ℝ) := by
  unfold centeredMoment complexExpectation
  simp only [integral_complex_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_prod]

/-- On each bounded box and through any finite order, the centered moments converge
uniformly over test functions with a common bound. -/
theorem eventually_centeredMoment_near {a : ℝ} (hF : FieldsAtSpacing.FaceFunctionProperties a)
    {μ : ℕ → Measure (GaugeField a)} {ν : Measure (GaugeField a)}
    [∀ k, IsProbabilityMeasure (μ k)] [IsProbabilityMeasure ν]
    (h : ∀ g : GaugeField a →ᵇ ℝ, Tendsto (fun k => ∫ U, g U ∂μ k) atTop (𝓝 (∫ U, g U ∂ν)))
    (R : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ n ≤ N, ∀ f : Fin n → AmbientSpace → ℝ,
      (∀ i, Function.support (f i) ⊆ Metric.closedBall (0 : AmbientSpace) R) → (∀ i x, ‖f i x‖ ≤ (N : ℝ)) →
      ‖centeredMoment (μ k) f - centeredMoment ν f‖ ≤ ε := by
  classical
  let D := Metric.closedBall (0 : AmbientSpace) R
  let hD := hF.2.1 D Metric.isBounded_closedBall; let P := hD.toFinset
  have hp (p : ElementaryPlaquette a) : p ∈ P ↔ p.center ∈ D := hD.mem_toFinset
  let G (p : P) : GaugeField a →ᵇ ℝ := faceObservable hF p.1
  filter_upwards [eventually_finiteCenteredMoment_near h G N hε] with k hk n hn f hs hB
  let w (i : Fin n) (p : P) := f i p.1.center
  have hsm (i : Fin n) (U : GaugeField a) : smearedEnergy (f i) U = (∑ p : P, w i p • G p) U := by
    simp only [BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply]
    let A (p : ElementaryPlaquette a) : ℝ := faceEnergy U p * f i p.center
    let C (p : ElementaryPlaquette a) : ℝ := f i p.center * faceEnergy U p; change (∑ᶠ p, A p) = ∑ p : P, C p
    rw [Finset.sum_coe_sort P C, finsum_eq_sum_of_support_subset A (s := P)]
    · exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    · exact @fun p hp' => (hp p).2 (hs i (fun hz => hp' (by simp [A, hz])))
  have hc (τ : Measure (GaugeField a)) : centeredMoment τ f =
      (finiteCenteredMoment τ (fun i => ∑ p : P, w i p • G p) : ℂ) := by
    simp only [centeredMoment_real, finiteCenteredMoment, hsm]
  rw [hc, hc, ← Complex.ofReal_sub, Complex.norm_real]; exact hk n hn w (fun i p => hB i p.1.center)

private theorem tendsto_torusSide {L : ℕ} (hL : 1 < L) : Tendsto (PeriodicLattice.torusSide L) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (L : ℝ) by exact_mod_cast hL)).const_mul_atTop two_pos

/-- A single growing volume at each cutoff works for every fixed tuple of tests. -/
theorem centeredMomentsAlongGrowingTori (hF : FieldsAtSpacing.LinkFunctionsStatement)
    (hP : WilsonLaw.LiftedWilsonMeasureIsProbability) {L : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L)
    (K : ℕ+ → ℕ+) (β : ℕ+ → ℝ) (ν : ∀ j, Measure (GaugeField (PeriodicLattice.meshSize L (K j : ℤ))))
    (hν : ∀ j, IsInfiniteVolumeLimit L (K j) (β j) (ν j)) (b : ℕ+ → ℝ) :
    ∃ m : ℕ+ → ℕ+, (∀ j, b j ≤ PeriodicLattice.torusSide L (m j)) ∧
      ∀ (n : ℕ) (f : Fin n → AmbientSpace → ℝ), (∀ i, Continuous (f i) ∧ HasCompactSupport (f i)) →
        Tendsto (fun j => centeredMoment (liftedWilsonMeasure L (m j) (K j) (β j)) f -
          centeredMoment (ν j) f) atTop (𝓝 0) := by
  have he (j : ℕ+) : ∃ m : ℕ+, b j ≤ PeriodicLattice.torusSide L m ∧ ∀ n ≤ (j : ℕ), ∀ f : Fin n → AmbientSpace → ℝ,
        (∀ i, Function.support (f i) ⊆ Metric.closedBall (0 : AmbientSpace) (j : ℕ)) → (∀ i x, ‖f i x‖ ≤ (j : ℕ)) →
        ‖centeredMoment (liftedWilsonMeasure L m (K j) (β j)) f - centeredMoment (ν j) f‖ ≤ 1 / ((j : ℕ) : ℝ) := by
    obtain ⟨hprob, φ, hφ, hweak⟩ := hν j
    have ha := PeriodicLattice.meshSize_pos hL.pos (K j : ℤ)
    have hmprob (k : ℕ) : IsProbabilityMeasure (liftedWilsonMeasure L (φ k) (K j) (β j)) := hP L _ _ _ hL.two_le
    have hside := ((tendsto_torusSide hL.two_le).comp hφ.tendsto_atTop).eventually_ge_atTop (b j)
    have hn := eventually_centeredMoment_near (hF _ ha).2 hweak (j : ℕ) j (ε := 1 / ((j : ℕ) : ℝ)) (by positivity)
    obtain ⟨k, hk, hk', hk''⟩ := ((hφ.tendsto_atTop.eventually_ge_atTop 1).and (hside.and hn)).exists
    exact ⟨⟨φ k, hk⟩, hk', hk''⟩
  choose m hm hnear using he
  refine ⟨m, hm, fun n f hf => ?_⟩
  obtain ⟨r, hr⟩ := (isCompact_iUnion fun i => (hf i).2).isBounded.subset_closedBall (0 : AmbientSpace)
  choose B hB using fun i => (hf i).2.exists_bound_of_continuous (hf i).1
  have htop : Tendsto (fun j : ℕ+ => ((j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hbounds : ∀ᶠ j : ℕ+ in atTop, ∀ i, B i ≤ ((j : ℕ) : ℝ) := eventually_all.2 fun i => htop.eventually_ge_atTop _
  refine squeeze_zero_norm' ?_ ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp tendsto_PNat_val_atTop_atTop)
  filter_upwards [htop.eventually_ge_atTop r, tendsto_PNat_val_atTop_atTop.eventually_ge_atTop n,
    hbounds] with j hj hn hb
  exact hnear j n hn f (fun i =>
    (subset_tsupport _).trans ((Set.subset_iUnion (fun i => tsupport (f i)) i).trans
      (hr.trans (Metric.closedBall_subset_closedBall hj)))) (fun i x => (hB i x).trans (hb i))
end YangMills.Construction.FamiliesOfLimits

namespace YangMills.Construction.FamiliesOfLimits
open InfiniteLattice PeriodicLattice Probability

/-- The Wilson moment of centered periodized observables. -/
def torusCenteredMoment (L m K : ℕ) (β : ℝ) {n : ℕ} (f : Fin n → AmbientSpace → ℝ) : ℂ :=
  let μ := wilsonGibbsMeasure L m K β
  let O := fun i => smearedObservable (j := (K : ℤ)) (TestFunctions.periodize (torusSide L m) (f i))
  (∫ U, ∏ i, (O i U - ∫ V, O i V ∂μ) ∂μ : ℝ)

theorem integral_liftedWilson_test (hCover : CutoffCoverLift.Statement)
    (hF : FieldsAtSpacing.LinkFunctionsStatement) (hW : WilsonWeightGaugeInvariance.statement)
    (s : Conventions.StandingParameters) (β : ℝ) {n : ℕ}
    (f : Fin n → AmbientSpace → ℝ) (hf : ∀ i, HasCompactSupport (f i))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (G : (Fin n → ℝ) → E) (hG : Measurable G) :
    (∫ U, G (fun i => smearedEnergy (f i) U) ∂liftedWilsonMeasure s.L s.m s.K β) =
    ∫ U, G (fun i => smearedObservable (TestFunctions.periodize (torusSide s.L s.m) (f i)) U)
      ∂wilsonGibbsMeasure s.L s.m s.K β := by
  obtain ⟨hS, hP, hE⟩ := hCover s
  have hL : 1 < s.L := s.isAdmissible.two_le
  have ha := PeriodicLattice.meshSize_pos s.isAdmissible.pos (s.K : ℤ)
  have hℓ : 0 < torusSide s.L s.m := by unfold torusSide; positivity
  let μ := wilsonGibbsMeasure s.L s.m s.K β
  let F := fun i => smearedEnergy (a := meshSize s.L (s.K : ℤ)) (f i)
  have hR := (hF _ ha).2
  have hFm (i : Fin n) : Measurable (F i) := (InfiniteLattice.continuous_smearedEnergy
    (PeriodizationIdentities.finite_faces_center_support hR (hf i))).measurable
  have hmem : ∀ᵐ U ∂μ, U ∈ compactGaugeFields s.L s.m (s.K : ℤ) :=
    ae_iff.2 (hW s.L s.m s.K β hL s.m.pos s.K.pos).supported
  refine (integral_map (measurable_liftField s.L s.m (s.K : ℤ)).aemeasurable
    (hG.comp (Measurable.of_eval hFm)).aestronglyMeasurable (μ := μ)).trans (integral_congr_ae ?_)
  filter_upwards [hmem] with U hU
  exact congrArg G (funext fun i => PeriodizationIdentities.smearedEnergy_lift_of_faceEnergy hS hP hE hR hℓ (hf i) ⟨U, hU⟩)

theorem centeredMoment_liftedWilson_eq (hCover : CutoffCoverLift.Statement)
    (hF : FieldsAtSpacing.LinkFunctionsStatement) (hW : WilsonWeightGaugeInvariance.statement)
    (s : Conventions.StandingParameters) {β : ℝ} (hβ : 0 < β) {n : ℕ}
    (f : Fin n → AmbientSpace → ℝ) (hf : ∀ i, HasCompactSupport (f i)) :
    centeredMoment (liftedWilsonMeasure s.L s.m s.K β) f = torusCenteredMoment s.L s.m s.K β f := by
  let μ := wilsonGibbsMeasure s.L s.m s.K β
  let lifted := liftedWilsonMeasure s.L s.m s.K β
  let O := fun i => smearedObservable (j := (s.K : ℤ)) (TestFunctions.periodize (torusSide s.L s.m) (f i))
  let F := fun i => smearedEnergy (a := meshSize s.L (s.K : ℤ)) (f i)
  have hE' (i : Fin n) : (∫ U, F i U ∂lifted) = ∫ U, O i U ∂μ :=
    integral_liftedWilson_test hCover hF hW s β f hf (fun z => z i) (measurable_pi_apply i)
  rw [centeredMoment_real]; apply congrArg Complex.ofReal
  refine (integral_liftedWilson_test hCover hF hW s β f hf (fun z => ∏ i, (z i - ∫ V, F i V ∂lifted))
    (Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).sub_const _)).trans ?_
  simp only [hE']; rfl

/-- Growing physical sides coupled to the cutoff yield the same centered moments
as the selected infinite-volume states. -/
theorem torusCenteredMomentsAlongGrowingTori (hCover : CutoffCoverLift.Statement)
    (hF : FieldsAtSpacing.LinkFunctionsStatement) (hP : WilsonLaw.LiftedWilsonMeasureIsProbability)
    (hW : WilsonWeightGaugeInvariance.statement) {L : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L)
    (K : ℕ+ → ℕ+) (β : ℕ+ → ℝ) (hβ : ∀ j, 0 < β j) (ν : ∀ j, Measure (GaugeField (meshSize L (K j : ℤ))))
    (hν : ∀ j, IsInfiniteVolumeLimit L (K j) (β j) (ν j)) (b : ℕ+ → ℝ) : ∃ m : ℕ+ → ℕ+, (∀ j, b j ≤ torusSide L (m j)) ∧
      ∀ (n : ℕ) (f : Fin n → AmbientSpace → ℝ), (∀ i, Continuous (f i) ∧ HasCompactSupport (f i)) →
        Tendsto (fun j => torusCenteredMoment L (m j) (K j) (β j) f - centeredMoment (ν j) f) atTop (𝓝 0) := by
  obtain ⟨m, hm, hc⟩ := centeredMomentsAlongGrowingTori hF hP hL K β ν hν b
  refine ⟨m, hm, fun n f hf => (hc n f hf).congr fun j => ?_⟩
  exact congrArg (fun x => x - centeredMoment (ν j) f)
    (centeredMoment_liftedWilson_eq hCover hF hW ⟨L,hL,K j,m j⟩ (hβ j) f (fun i => (hf i).2))

end YangMills.Construction.FamiliesOfLimits

namespace YangMills
open Construction

/-- The SU(2) Wilson expectation of a product of centered smeared plaquette energies. -/
def su2_centeredMoment (L m K : ℕ) (β : ℝ) {n : ℕ} (X : TestSpaces.SepTupleOfCard n) : ℂ :=
  FamiliesOfLimits.torusCenteredMoment L m K β X.1

end YangMills

namespace YangMills.Construction.FamiliesOfLimits
open InfiniteLattice PeriodicLattice Probability SystemsWithFiveBounds LimitTheorem
theorem cumulant_liftedWilson_eq (hCover : CutoffCoverLift.Statement) (hF : FieldsAtSpacing.LinkFunctionsStatement)
    (hW : WilsonWeightGaugeInvariance.statement) (s : Conventions.StandingParameters) {β : ℝ} (hβ : 0 < β) {n : ℕ}
    (f : Fin n → AmbientSpace → ℝ) (hf : ∀ i, HasCompactSupport (f i)) :
    smearedEnergyCumulant (liftedWilsonMeasure s.L s.m s.K β) f =
      torusUrsellFunction s.L s.m s.K β (fun i => TestFunctions.periodize (torusSide s.L s.m) (f i)) := by
  unfold smearedEnergyCumulant torusUrsellFunction gibbsCumulant Cumulants.mixedCumulant
  refine congrArg (fun H : (Fin n → ℂ) → ℂ => iteratedFDeriv ℂ n H 0 fun i => Pi.single i 1) ?_
  exact funext fun z => congrArg Complex.log (integral_liftedWilson_test hCover hF hW s β f hf
    (fun x => Complex.exp (∑ i, z i * (x i : ℂ)))
    (Complex.measurable_exp.comp (Finset.measurable_sum _ fun i _ =>
      (Complex.measurable_ofReal.comp (measurable_pi_apply i)).const_mul _)))

theorem cumulants_along_tori
    (hF : FieldsAtSpacing.LinkFunctionsStatement) (hP : WilsonLaw.LiftedWilsonMeasureIsProbability)
    (hC : GibbsLimitInheritance.InheritanceTheorem) (hi : CutoffRepresentatives.IdentificationsHold)
    {L : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) {IsPair : ℕ+ → ℝ → Prop} (Q : PairSequence L IsPair)
    (S : CumulantFamily) (hs : Q.Defines S) : ∃ m : ℕ+ → ℕ+, Tendsto (fun j => torusSide L (m j)) atTop atTop ∧
      ∀ n, 2 ≤ n → ∀ X : TestSpaces.SepTupleOfCard n,
        Tendsto (fun j => smearedEnergyCumulant (liftedWilsonMeasure L (m j) (Q.cutoff j) (Q.coupling j)) X.1) atTop
          (𝓝 (connectedFn (centredOf S) X : ℂ)) := by
  obtain ⟨m, hm, ht⟩ := centeredMomentsAlongGrowingTori hF hP hL Q.cutoff Q.coupling Q.state
    Q.isLimit (fun j => (Q.cutoff j : ℕ))
  refine ⟨m, tendsto_atTop_mono hm (tendsto_natCast_atTop_atTop.comp Q.tendsto_cutoff), ?_⟩
  let ρ : GibbsLimitInheritance.ConfigMeasures L Q.cutoff :=
    fun j => liftedWilsonMeasure L (m j) (Q.cutoff j) (Q.coupling j)
  have he : ∀ j, IsProbabilityMeasure (ρ j) := fun j => hP L _ _ _ hL.two_le
  have hσ := hi L hL Q.cutoff Q.state (fun j => (Q.isLimit j).1) S hs
  refine hC L hL Q.cutoff ρ ρ (centredOf S) he fun X => ?_
  have hd := Complex.continuous_re.continuousAt.tendsto.comp
    (ht X.1 X.2.1 (fun i => ⟨(X.2.2.1 i).1.continuous, (X.2.2.1 i).2.1⟩))
  simp only [Function.comp_def, Complex.sub_re, Complex.zero_re, centeredMoment_real, Complex.ofReal_re] at hd
  have h := hd.add (hσ X)
  unfold CutoffRepresentative.centredProduct CutoffRepresentative.centredSmearedField at h ⊢
  simpa only [sub_add_cancel, zero_add, ρ] using h
end YangMills.Construction.FamiliesOfLimits
