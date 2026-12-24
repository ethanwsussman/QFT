import YangMills.Gibbs.Fields.SmearedDensityAndActionOfIsometriesProof
import YangMills.Response.Reflection.ContinuityOfTheLimitOfABoundedLatticeApproximationProof
import YangMills.Continuum.Tests.SharpNormOfATestFunctionAndNeighbourhoodsOfDisjointCompactSetsProof
import YangMills.Gibbs.Reflection.CovarianceAlgebraAndLocalisationOfTheRepresentativesProof
import YangMills.Polymers.Fields.PeriodicGibbsStatesAtEverySpacingAndEveryCouplingProof
import YangMills.Gibbs.Fields.WeaklyConvergentSubsequencesOfStatesProof
import YangMills.Polymers.Fields.ExtremeGibbsStatesAndMomentMixtures
import YangMills.Continuum.Limits.RepresentativeAndTheIdentificationsProof
import YangMills.Continuum.Limits.WhatPassesToTheLimitProof
import YangMills.Continuum.Spectrum.LatticeRepresentativesAndPlateaux
import YangMills.Response.Model.TheoremOverASystemWithFiveBounds
import YangMills.Moments.Model.WindowStatesAndGrowth
import YangMills.Continuum.Tests.CompactlySupportedC1Bounds
import YangMills.Response.Model.WhatALimitInheritsForm
noncomputable section
namespace YangMills.Construction
section
open MeasureTheory Filter InfiniteLattice
open scoped Topology ComplexOrder Matrix
namespace WindowLimits
section OfTheStates
open SystemsWithFiveBounds
open LimitConventions (ApproxTriple)
open ReflectionPositivity.ApproximatingSequences (LatticeApproximation)
open LimitTheorem (evalOnMap)
open SeparatedTuples (TupleFunctional SepTuple)
variable {F : StatedSideFamily} {Q : WindowStates F}
open ReflectionPositivity.RepresentativeCovariance
private theorem expectation_eq (A : StatesApproximation Q) (j : ℕ+) (X : SepTuple) :
    expectationFunctional Q.latticeApprox j X = Q.pairedValue j (TupleLists.ofList X) := by
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  show (X.1.map fun f => LatticeApproximation.smearedField Q.latticeApprox j f U).prod =
    ∏ i : Fin X.1.length, (smearedEnergy (X.1.get i) U - ∫ V, smearedEnergy (X.1.get i) V ∂Q.ν j)
  rw [← Fin.prod_univ_fun_getElem]; refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨h₁, h₂⟩ := X.2.1 _ (List.get_mem _ _ : X.1.get i ∈ X.1)
  have hc : Continuous (X.1.get i) := ContDiff.continuous (n := 1) h₁
  exact A.smearedField_eq j _ ⟨hc.measurable, h₂.exists_bound_of_continuous hc, h₂⟩ U
theorem convergesTo_latticeApprox (A : StatesApproximation Q) {σ : TupleFunctional}
    (hσ : Q.HasLimit σ) : ApproxTriple.ConvergesTo Q.latticeApprox σ := fun X => by
  have hX := hσ (TupleLists.ofList X); rw [evalOnMap, TupleLists.toList_ofList] at hX
  exact hX.congr fun j => (expectation_eq A j X).symm
end OfTheStates
end WindowLimits
end
section
open MeasureTheory Filter InfiniteLattice
open scoped Topology
namespace WindowLimits
open TestFunctions
theorem isLipschitzFor_of_c1 {f : (Fin 4 → ℝ) → ℝ} (hf : f ∈ TestSpaces.c1CompactSupp (Set.univ : Set (Fin 4 → ℝ))) :
    TestFunctions.IsLipschitzFor TestFunctions.euclidDistR4 f := by
  exact Continuum.SeparatedFourTuples.SharpNormAndThickenings.isLipschitzFor_of_contDiff hf.1 hf.2.1
end WindowLimits
namespace SystemsWithFiveBounds
open WindowLimits TestFunctions
section Moments
variable {F : StatedSideFamily} {N : BoundConstants} (B : BoundsHoldAt F N) {K : ℕ+} {β : ℝ}
  {ρ ν : Measure (GaugeField (PeriodicLattice.meshSize F.L ((K : ℕ) : ℤ)))}
include B in
private theorem abs_centredMoment_le
    (hD : F.IsBoundedFlow K β) (hρs : ρ ∈ periodicGibbsSet F.L K β) (hνs : ν ∈ periodicGibbsSet F.L K β)
    {n : ℕ} (f : Fin n → AmbientSpace → ℝ) (hf : ∀ i, f i ∈ TestSpaces.c1CompactSupp (Set.univ : Set (Fin 4 → ℝ)))
    {d R : ℝ} (hd : 0 < d) (hR : 0 < R) (hb : ∀ i, ∃ x, tsupport (f i) ⊆ closedBallR4 x R)
    (hs : HasSeparatedSupportsR4 f d) : |∫ U, ∏ i, (smearedEnergy (f i) U - ∫ V, smearedEnergy (f i) V ∂ν) ∂ρ| ≤
      momentWeight N n d R * ∏ i, sharpNormR4 F.M (f i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsProbabilityMeasure ρ := hρs.1.1
    simp [momentWeight, BoundConstants.momentBound]
  exact (B.ball_le K β hD ρ hρs n hn R d hR hd f (fun i => isLipschitzFor_of_c1 (hf i)) hb hs).2 ν hνs
end Moments
end SystemsWithFiveBounds
end
section
open MeasureTheory Filter InfiniteLattice Set
open scoped Topology
namespace SystemsWithFiveBounds
open WindowLimits TestFunctions LimitTheorem
section ALimit
variable {F : StatedSideFamily} {N : BoundConstants} (Q : WindowStates F) {σ : SeparatedTuples.TupleFunctional}
private theorem continuous_energy {a : ℝ} (ha : 0 < a) {f : AmbientSpace → ℝ}
    (hf : f ∈ TestSpaces.c1CompactSupp Set.univ) : Continuous (smearedEnergy f : GaugeField a → ℝ) := by
  obtain ⟨hfin, -⟩ := SmearedEnergyAndSymmetryAction.main_holds _ ha f
    (CutoffRepresentatives.mem_compactTestFunctions_of_c1 hf)
  exact InfiniteLattice.continuous_smearedEnergy hfin

theorem pairedValue_singleton (j : ℕ+) (X : TestSpaces.SepTupleOfCard 1) :
    Q.pairedValue j ⟨1, X⟩ = (∫ U, smearedEnergy (X.1 0) U ∂Q.ρ j) - ∫ U, smearedEnergy (X.1 0) U ∂Q.ν j := by
  have hp : IsProbabilityMeasure (Q.ρ j) := (Q.ρ_mem j).1.1
  have hi := (continuous_energy (Q.mesh_pos j) (X.2.1 0)).integrable_of_hasCompactSupport
    (μ := Q.ρ j) (HasCompactSupport.of_compactSpace _)
  have e (U) : CutoffRepresentative.centredProduct F.L (Q.K j) (Q.ν j) ⟨1, X⟩ U =
      smearedEnergy (X.1 0) U - ∫ V, smearedEnergy (X.1 0) V ∂Q.ν j := by
    simp [CutoffRepresentative.centredProduct, CutoffRepresentative.centredSmearedField]
  show ∫ U, CutoffRepresentative.centredProduct F.L (Q.K j) (Q.ν j) ⟨1, X⟩ U ∂Q.ρ j = _
  rw [integral_congr_ae (Eventually.of_forall e), integral_sub hi (integrable_const _)]; simp
theorem tendsto_K_coe : Tendsto (fun j => ((Q.K j : ℕ+) : ℕ)) atTop atTop :=
  tendsto_PNat_val_atTop_atTop.comp Q.tendsto_K

def unitTest : TestSpaces.SepTupleOfCard 1 := TestSpaces.singletonSepTuple (unitBump.normed volume)
    ⟨unitBump.contDiff_normed, unitBump.hasCompactSupport_normed, subset_univ _⟩

end ALimit
end SystemsWithFiveBounds
namespace WindowLimits
open TestFunctions LimitTheorem
private theorem exists_ballAndGap (X : TestSpaces.SepTuple) : ∃ d R : ℝ, 0 < d ∧ 0 < R ∧
    (∀ i, ∃ c, tsupport (X.2.1 i) ⊆ closedBallR4 c R) ∧ HasSeparatedSupportsR4 X.2.1 d := by
  obtain ⟨R, d, hR, hd, hA⟩ := SeparatedTuplesR4.exists_separatedInBalls
    (A := fun i => tsupport (X.2.1 i)) (fun i => (X.2.2.1 i).2.1) X.2.2.2
  exact ⟨d, R, hd, hR, hA.1, hd, fun _ _ h => hA.2 h⟩
end WindowLimits
namespace SystemsWithFiveBounds
open WindowLimits TestFunctions LimitTheorem
section Values
variable {F : StatedSideFamily} (Q : WindowStates F)
private def momentIn (j : ℕ+) (ρ : Measure (GaugeField (PeriodicLattice.meshSize F.L ((Q.K j : ℕ) : ℤ))))
    (X : TestSpaces.SepTuple) : ℝ := ∫ U, CutoffRepresentative.centredProduct F.L (Q.K j) (Q.ν j) X U ∂ρ
private def tupleBound (F : StatedSideFamily) (N : BoundConstants) (X : TestSpaces.SepTuple) : ℝ := momentWeight N X.1
    (exists_ballAndGap X).choose (exists_ballAndGap X).choose_spec.choose * ∏ i, sharpNormR4 F.M (X.2.1 i)
end Values
open AdmissibleConstants.DiagonalSubsequence
open ReflectionPositivity.RepresentativeCovariance
open TopologicalSpace (Compacts denseSeq denseRange_denseSeq)
open C1Banach (Supported)

section Space
variable {F : StatedSideFamily} {N : BoundConstants} (Q : WindowStates F)
private def momentFunctions : Set (TestSpaces.SepTuple → ℝ) :=
  {s | ∃ j ρ, ρ ∈ periodicGibbsSet F.L (Q.K j) (Q.β j) ∧ s = momentIn Q j ρ}
private def MomentHull : Type := ↥(closure (momentFunctions Q))
private instance : TopologicalSpace (MomentHull Q) := inferInstanceAs (TopologicalSpace ↥(closure (momentFunctions Q)))
private instance : T2Space (MomentHull Q) := inferInstanceAs (T2Space ↥(closure (momentFunctions Q)))
private instance : MeasurableSpace (MomentHull Q) := borel _
private instance : BorelSpace (MomentHull Q) := ⟨rfl⟩
variable {Q}
private def MomentHull.eval (s : MomentHull Q) (X : TestSpaces.SepTuple) : ℝ := s.1 X
private theorem MomentHull.continuous_eval (X : TestSpaces.SepTuple) :
    Continuous fun s : MomentHull Q => s.eval X := (continuous_apply X).comp continuous_subtypeVal
private theorem MomentHull.closure_induction {P : (TestSpaces.SepTuple → ℝ) → Prop} (hc : IsClosed {s | P s})
    (h : ∀ j ρ, ρ ∈ periodicGibbsSet F.L (Q.K j) (Q.β j) → P (momentIn Q j ρ)) (s : MomentHull Q) : P s.1 :=
  closure_minimal (t := {s | P s}) (by
    rintro _ ⟨j, ρ, hρ, rfl⟩
    exact h j ρ hρ) hc s.2
private theorem eval_nil (s : MomentHull Q) : s.eval (TupleLists.ofList SeparatedTuples.SepTuple.nil) = 1 := by
  refine MomentHull.closure_induction (P := fun s => s (TupleLists.ofList SeparatedTuples.SepTuple.nil) = 1)
    (isClosed_eq (continuous_apply _) continuous_const) (fun j ρ hρ => ?_) s
  have hp : IsProbabilityMeasure ρ := hρ.1.1
  have : IsEmpty (Fin (TupleLists.ofList SeparatedTuples.SepTuple.nil).1) := inferInstanceAs (IsEmpty (Fin 0))
  simp [momentIn, CutoffRepresentative.centredProduct]
private def MomentHull.functional (s : MomentHull Q) : SeparatedTuples.TupleFunctional :=
  ⟨fun X => s.eval (TupleLists.ofList X), eval_nil s⟩
private theorem MomentHull.linear (s : MomentHull Q) (hA : ∀ W : WindowStates F, StatesApproximation W) :
    s.functional.IsEntrywiseLinear := by
  intro k i a b f g h hf hg hh hfg hi hhf; let t (X : SeparatedTuples.SepTuple) := TupleLists.ofList X
  refine MomentHull.closure_induction
    (P := fun v => v (t ⟨_,hh⟩) = a * v (t ⟨_,hf⟩) + b * v (t ⟨_,hg⟩))
    (isClosed_eq (continuous_apply _) (by fun_prop)) ?_ s
  intro j ρ hρ
  let W : WindowStates F := {Q with
    ρ := Function.update Q.ρ j ρ
    ρ_mem := fun l => by
      by_cases e : l = j
      · subst l; simpa using hρ
      · simpa [e] using Q.ρ_mem l}
  have he (X) : momentIn Q j ρ (t X) = expectationFunctional W.latticeApprox j X := by
    rw [expectation_eq (hA W)]
    simp only [WindowStates.pairedValue, W, Function.update_self]; rfl
  rw [he, he, he]
  exact isEntrywiseLinear_expectationFunctional W.latticeApprox j (Q.mesh_pos j) k i a b f g h hf hg hh hfg hi hhf

private def compactCover (t : Finset (ℕ × ℕ)) : Compacts AmbientSpace := ⟨ballUnion t, isCompact_ballUnion t⟩
private abbrev SupportFamily (n : ℕ) := {t : Fin n → Finset (ℕ × ℕ) //
  Pairwise fun i j => Disjoint (ballUnion (P := AmbientSpace) (t i)) (ballUnion (t j))}
private abbrev Tests {n : ℕ} (t : SupportFamily n) := (i : Fin n) → Supported (compactCover (t.1 i))
private def tupleOn {n : ℕ} (O : Fin n → Compacts AmbientSpace) (hd : Pairwise fun i j =>
    Disjoint (O i : Set AmbientSpace) (O j)) (z : ∀ i, Supported (O i)) : TestSpaces.SepTuple := by
  let f (i) : c1Supported (O i) := z i
  exact ⟨n, fun i => (f i).1, fun i => ⟨(f i).2.1, C1Banach.hasCompactSupport_of_mem (f i),
    Set.subset_univ _⟩, fun i j h => (hd h).mono (f i).2.2 (f j).2.2⟩
open ReflectionPositivity.LimitContinuity
private theorem MomentHull.onSupports_eq (s : MomentHull Q) (hA : ∀ W : WindowStates F, StatesApproximation W)
    {n : ℕ} (O : Fin n → Compacts AmbientSpace) (hd : Pairwise fun i j => Disjoint (O i : Set AmbientSpace) (O j))
    (z : ∀ i, Supported (O i)) : s.eval (tupleOn O hd z) = onSupports (s.linear hA) O hd z := by
  change s.eval (tupleOn O hd z) = s.eval (TupleLists.ofList (TupleLists.toList (tupleOn O hd z)))
  rw [TupleLists.ofList_toList]

variable (B : BoundsHoldAt F N)
include B
private theorem compactSpace_momentHull : CompactSpace (MomentHull Q) := by
  have hbox : IsCompact (Set.pi Set.univ fun X : TestSpaces.SepTuple =>
      Icc (-tupleBound F N X) (tupleBound F N X)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine isCompact_iff_compactSpace.1 (hbox.of_isClosed_subset isClosed_closure (closure_minimal ?_ hbox.isClosed))
  rintro _ ⟨j, ρ, hρ, rfl⟩ X -
  obtain ⟨hd, hR, hb, hs⟩ := (exists_ballAndGap X).choose_spec.choose_spec
  exact abs_le.1 (abs_centredMoment_le B (Q.isBoundedFlow j) hρ (Q.ν_mem j) X.2.1 X.2.2.1 hd hR hb hs)
open ReflectionPositivity.ApproximatingSequences.BoundedOfLimits in
private theorem MomentHull.continuous_onSupports (s : MomentHull Q) (hA : ∀ W : WindowStates F, StatesApproximation W)
    {n : ℕ} (O : Fin n → Compacts AmbientSpace) (hD : Pairwise fun i j => Disjoint (O i : Set AmbientSpace) (O j)) :
    Continuous (onSupports (s.linear hA) O hD) := by
  let Φ := onSupports (s.linear hA) O hD
  obtain ⟨R, d, hR, hd, hS⟩ := SeparatedTuplesR4.exists_separatedInBalls
    (A := fun i => O i) (fun i => (O i).isCompact) hD
  suffices hb : ∀ z : (∀ i, Supported (O i)), ‖Φ z‖ ≤ |momentWeight N n d R| * (80 * F.M) ^ n * ∏ i, ‖z i‖ from
    (Φ.mkContinuous _ hb).cont
  intro z; rw [Real.norm_eq_abs, ← s.onSupports_eq hA O hD z]
  refine MomentHull.closure_induction
    (P := fun v => |v (tupleOn O hD z)| ≤ |momentWeight N n d R| * (80 * F.M) ^ n * ∏ i, ‖z i‖)
    (isClosed_le (continuous_apply _).abs continuous_const) ?_ s
  intro j ρ hρ
  let f (i) : c1Supported (O i) := z i; have hs := hS.mono fun i => (f i).2.2
  refine (abs_centredMoment_le B (Q.isBoundedFlow j) hρ (Q.ν_mem j)
    (fun i => (f i).1) (tupleOn O hD z).2.2.1 hd hR hs.1 ⟨hd, fun _ _ h => hs.2 h⟩).trans ?_
  have hp := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => sharpNormR4_nonneg F.M (f i).1)
    (fun i _ => sharpNormR4_le_c1NormR4 F.one_le_M ⟨(f i).2.1, C1Banach.hasCompactSupport_of_mem (f i)⟩)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp; rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) hp (Finset.prod_nonneg fun _ _ => sharpNormR4_nonneg _ _) (abs_nonneg _)

/-- Each separated tuple lies in a product of disjoint compact supports drawn
from a countable basis. On every such product, a dense sequence suffices. -/
private theorem momentHull_metrizable (hA : ∀ W : WindowStates F, StatesApproximation W) :
    TopologicalSpace.MetrizableSpace (MomentHull Q) := by
  classical
  have hK := compactSpace_momentHull (Q := Q) B
  let e : MomentHull Q → (Σ n, SupportFamily n) → ℕ → ℝ := fun s t i =>
    s.eval (tupleOn (fun i => compactCover (t.2.1 i)) t.2.2 (denseSeq (Tests t.2) i))
  have hcont : Continuous e := continuous_pi fun _ => continuous_pi fun _ => MomentHull.continuous_eval _
  refine (hcont.isClosedEmbedding ?_).isEmbedding.metrizableSpace
  refine @fun s s' h => Subtype.ext (funext ?_)
  rintro ⟨n,X⟩; have hc (i) : IsCompact (tsupport (X.1 i)) := (X.2.1 i).2.1
  obtain ⟨r, hr, hD⟩ := SeparatedTuplesR4.exists_disjoint_cthickenings hc X.2.2
  choose t ht hu using fun i => exists_ballUnion_cover (hc i) hr
  have hsub (i) : ballUnion (t i) ⊆ Metric.cthickening r (tsupport (X.1 i)) :=
    fun y hy => Metric.thickening_subset_cthickening _ _ (Metric.mem_thickening_iff.mpr (hu i y hy))
  let T : SupportFamily n := ⟨t, fun i j hij => (hD hij).mono (hsub i) (hsub j)⟩
  let z : Tests T := fun i => ⟨X.1 i, (X.2.1 i).1, ht i⟩; let O i := compactCover (T.1 i)
  have hc (p : MomentHull Q) : Continuous fun u : Tests T => p.eval (tupleOn O T.2 u) := by
    simp only [p.onSupports_eq hA O T.2]; exact p.continuous_onSupports B hA O T.2
  exact congrFun ((denseRange_denseSeq (Tests T)).equalizer (hc s) (hc s') (congrFun h ⟨n,T⟩)) z

/-- A convergent sequence of windows lands in the same moment hull used to
extract subsequences, so continuity follows from the same product estimate. -/
theorem regular_of_limit (hA : ∀ W : WindowStates F, StatesApproximation W)
    {σ : SeparatedTuples.TupleFunctional} (hσ : Q.HasLimit σ) : σ.IsEntrywiseLinear ∧ σ.IsAdmissiblyContinuous := by
  have hin : evalOnMap σ ∈ closure (momentFunctions Q) := by
    refine isClosed_closure.mem_of_tendsto (tendsto_pi_nhds.mpr hσ) ?_
    exact Eventually.of_forall fun j => subset_closure ⟨j, _, Q.ρ_mem j, rfl⟩
  let s : MomentHull Q := ⟨evalOnMap σ, hin⟩
  have he : s.functional = σ := by
    have hf : s.functional.toFun = σ.toFun := funext fun X => by
      change evalOnMap σ (TupleLists.ofList X) = σ X; rw [evalOnMap, TupleLists.toList_ofList]
    exact (show ∀ p q : SeparatedTuples.TupleFunctional, p.toFun = q.toFun → p = q by
      rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl) _ _ hf
  rw [← he]
  exact ⟨s.linear hA, isAdmissiblyContinuous_of_continuous _ (s.linear hA)
    (fun O hd => s.continuous_onSupports B hA O hd)⟩
end Space
end SystemsWithFiveBounds
namespace SystemsWithFiveBounds
open WindowLimits LimitTheorem
section ALimit
variable {F : StatedSideFamily} {N : BoundConstants} (Q : WindowStates F) {σ : SeparatedTuples.TupleFunctional}
theorem WindowStates.abs_limitMoment_le (B : BoundsHoldAt F N)
    (hσ : Q.HasLimit σ) {n : ℕ} (X : TestSpaces.SepTupleOfCard n) {d R : ℝ} (hd : 0 < d) (hR : 0 < R)
    (hb : ∀ i, ∃ x, tsupport (X.1 i) ⊆ TestFunctions.closedBallR4 x R)
    (hs : TestFunctions.HasSeparatedSupportsR4 X.1 d) :
    |evalOnMap σ ⟨n, X⟩| ≤ momentWeight N n d R * ∏ i, TestFunctions.sharpNormR4 F.M (X.1 i) := by
  refine le_of_tendsto (hσ ⟨n, X⟩).abs (Eventually.of_forall fun j => ?_)
  exact abs_centredMoment_le B (Q.isBoundedFlow j) (Q.ρ_mem j) (Q.ν_mem j) X.1 X.2.1 hd hR hb hs
theorem abs_onePointConst_le (B : BoundsHoldAt F N) (hσ : Q.HasLimit σ) {c : ℝ}
    (hc : ∀ X : TestSpaces.SepTupleOfCard 1, evalOnMap σ ⟨1, X⟩ = c * ∫ x, X.1 0 x) : |c| ≤ unitBallBound F.M N := by
  have hs : tsupport (unitBump.normed volume) ⊆ TestFunctions.closedBallR4 0 1 := by
    rw [unitBump.tsupport_normed_eq]; intro y hy; have hd : dist y 0 ≤ 1 / 2 := hy
    show TorusMetric.euclidNormVec (y - 0) ≤ 1; rw [dist_eq_norm] at hd
    exact (Parametrix.UnitKernelSupport.euclidNormVec_le_two_mul_norm _).trans (by linarith)
  have h := Q.abs_limitMoment_le B hσ unitTest one_pos one_pos (fun _ => ⟨0, hs⟩)
    ⟨one_pos, fun _ _ hne => (hne (Subsingleton.elim _ _)).elim⟩
  rw [hc, show ∫ x, unitTest.1 0 x = 1 from unitBump.integral_normed, mul_one] at h
  simpa [unitTest, TestSpaces.singletonSepTuple, unitBallBound,
    momentWeight, BoundConstants.momentBound, powerConst] using h
theorem momentWeight_le {N : BoundConstants} (h : N.Admissible) (n : ℕ) (d : ℝ) : momentWeight N n d 1 ≤
    (powerConst N * N.separationWeightAt d) ^ n * (n.factorial : ℝ) ^ (max 1 N.factorialExponent) := by
  have hp : 0 < powerConst N := mul_pos h.aStar_pos (h.ballConst_pos _ one_pos)
  have hd : 0 ≤ N.separationWeightAt d := zero_le_one.trans (le_max_left ..)
  unfold momentWeight BoundConstants.momentBound; rw [mul_right_comm N.aStar]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast n.factorial_pos) (le_max_right ..)) (pow_nonneg (mul_nonneg hp.le hd) _)
end ALimit
section PurePhases
variable {F : StatedSideFamily} (Q : WindowStates F) {σ : SeparatedTuples.TupleFunctional}
open ReflectionPositivity (centredCube posAdicGridPoints functionalSize)
theorem pureLimitProperties (hG : InfiniteLattice.PeriodicGibbsAtSpacing.Statement) (A : StatesApproximation Q)
    (hC : σ.IsAdmissiblyContinuous) (hP : ReflectionPositivity.LimitPlateaux.LimitPlateauxTheorem) (hσ : Q.HasLimit σ)
    (hpure : ∀ j, Q.ρ j ∈ extremalPhases F.L (Q.K j) (Q.β j)) : ComponentConditions.ClustersAtInfinity σ := by
  let Bp : ReflectionPositivity.LatticeSequence F.L := Q.latticeApprox
  have hRP : Bp.IsRP := fun j =>
    PeriodicGibbsAtSpacing.reflectionPositiveAcross hG (Q.mesh_pos j) (Q.β_pos j) (Q.ρ_mem j)
  have hBlim : Bp.HasLimit σ := ⟨σ.map_nil, convergesTo_latticeApprox A hσ⟩
  have hErg : Bp.IsErgodicSeq := ⟨hRP, fun j => ⟨(hpure j).1.2, (hpure j).2.2.2.2⟩⟩
  have hPl := hP F.L F.admissible Bp σ hC hRP hBlim hErg
  intro X Y
  have bounded (Z : SeparatedTuples.SepTuple) :
      ∃ b : ℝ, ∀ f ∈ Z.1, ∀ x ∈ tsupport f, ReflectionPositivity.maxNorm x ≤ b := by
    have hc : IsCompact (⋃ f ∈ Z.1, tsupport f) := (List.finite_toSet Z.1).isCompact_biUnion fun f hf => (Z.2.1 f hf).2
    obtain ⟨b, hb⟩ := hc.isBounded.exists_norm_le
    exact ⟨b, fun f hf x hx => (ReflectionPositivity.maxNorm_eq_norm _).trans_le (hb _ (Set.mem_iUnion₂.2 ⟨f, hf, hx⟩))⟩
  obtain ⟨a, ha⟩ := bounded X; obtain ⟨b, hb⟩ := bounded Y
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (max a b)); let ϖ : ℝ := n
  have hmem : ϖ ∈ posAdicGridPoints F.L := by
    refine ⟨Set.mem_iUnion.2 ⟨0, (n : ℤ), ?_⟩, Set.mem_Ioi.2 ((le_max_left _ _).trans_lt hn)⟩
    simp [ϖ, PeriodicLattice.meshSize]
  have hX : X ∈ ReflectionPositivity.tuplesSupportedIn (centredCube ϖ) :=
    fun f hf x hx => ((ha f hf x hx).trans ((le_max_left a b).trans (le_max_right _ _))).trans_lt hn
  have hY : Y ∈ ReflectionPositivity.tuplesSupportedIn (centredCube ϖ) :=
    fun f hf x hx => ((hb f hf x hx).trans ((le_max_right a b).trans (le_max_right _ _))).trans_lt hn
  refine ⟨16 * SmearingFilter.spectralRateConst * √(functionalSize σ ϖ X) *
    √(functionalSize σ ϖ Y) * ϖ ^ 2, 8 * ϖ, fun v hv => ?_⟩
  obtain ⟨h, bound⟩ := (hPl ϖ hmem _ hX _ hY).2 v hv
  rw [ReflectionPositivity.push_translate_eq]; refine ⟨h, ?_⟩
  rw [SeparatedTuples.SepTuple.juxt, dite_eq_left h]; rwa [div_pow, div_eq_mul_inv, ← mul_assoc] at bound
end PurePhases
end SystemsWithFiveBounds
end
open MeasureTheory Filter InfiniteLattice Set
open scoped Topology ENNReal
namespace SystemsWithFiveBounds
open WindowLimits TestFunctions LimitTheorem
section Decomposition
variable {F : StatedSideFamily} (Q : WindowStates F)
theorem WindowStates.continuous_centredProduct (j : ℕ+) (X : TestSpaces.SepTuple) :
    Continuous (CutoffRepresentative.centredProduct F.L (Q.K j) (Q.ν j) X) := by
  refine continuous_finsetProd _ fun i _ => Continuous.sub ?_ continuous_const
  exact continuous_energy (Q.mesh_pos j) (X.2.2.1 i)

private def pureMoments (j : ℕ+) : Set (MomentHull Q) :=
  {x | ∃ ρ ∈ extremalPhases F.L (Q.K j) (Q.β j), ∀ X, x.eval X = momentIn Q j ρ X}
end Decomposition
section Triple
variable {F : StatedSideFamily} {N : BoundConstants} {Q : WindowStates F} (B : BoundsHoldAt F N)
def PairSequence.toLimitWindow {F : StatedSideFamily} (Q : PairSequence F.L F.IsBoundedFlow) :
    WindowStates F where
  K := Q.cutoff
  tendsto_K := tendsto_atTop.2 fun b => (tendsto_atTop.1 Q.tendsto_cutoff (b : ℕ)).mono fun _ hj =>
    PNat.coe_le_coe _ _ |>.1 hj
  β := Q.coupling
  isBoundedFlow := Q.pair
  ρ := Q.state
  ν := Q.state
  ρ_mem j := F.volumeLimits_mem _ _ (Q.pair j) _ (Q.isLimit j)
  ν_mem j := F.volumeLimits_mem _ _ (Q.pair j) _ (Q.isLimit j)

include B in
/-- The same compact moment space gives the initial convergent subsequence. -/
theorem subsequentialLimit_of_momentHull (hA : ∀ W : WindowStates F, StatesApproximation W)
    (hI : GibbsLimitInheritance.InheritanceTheorem) (P : PairSequence F.L F.IsBoundedFlow) : ∃ (φ : ℕ+ → ℕ+)
    (hφ : Tendsto φ atTop atTop) (S : LimitTheorem.CumulantFamily), StrictMono φ ∧ (P.subseq φ hφ).Defines S := by
  let Q : WindowStates F := PairSequence.toLimitWindow (F := F) P
  have hK := compactSpace_momentHull (Q := Q) B
  have hmet := momentHull_metrizable (Q := Q) B hA
  let w (j) : MomentHull Q := ⟨momentIn Q j (Q.ν j), subset_closure ⟨j, _, Q.ν_mem j, rfl⟩⟩
  obtain ⟨z, f, hf, hz⟩ := CompactSpace.tendsto_subseq (fun i : ℕ => w i.succPNat)
  let φ (i : ℕ+) := (f i.natPred).succPNat
  have hφ : StrictMono φ := Nat.succPNat_strictMono.comp (hf.comp PNat.natPred_strictMono)
  have ht : Tendsto φ atTop atTop := tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => ha.trans hφ.le_apply⟩
  let τ := z.functional; refine ⟨φ, ht, GibbsLimitInheritance.cumulantFamilyOf τ, hφ, ?_⟩
  apply hI F.L F.admissible (Q.K ∘ φ) (fun i => Q.ν (φ i)) (fun i => Q.ν (φ i)) τ (fun i => (Q.ν_mem _).1.1)
  intro X; show Tendsto _ _ (𝓝 (z.eval (TupleLists.ofList (TupleLists.toList X))))
  rw [TupleLists.ofList_toList]
  exact (((MomentHull.continuous_eval (Q := Q) X).tendsto z).comp hz).comp
    InfiniteLattice.PeriodicExtensions.tendsto_pnatNatPred_atTop

include B in
theorem exists_decomposition (hA : ∀ W : WindowStates F, StatesApproximation W)
    (hf : BasicStructure.Statement) (hp : PeriodicGibbsSymmetries.Statement) {σ : SeparatedTuples.TupleFunctional}
    (hρν : Q.ρ = Q.ν) (hσ : Q.HasLimit σ) : ∃ A : SeparatedTuples.DecompositionData, A.IsMixtureOf σ ∧
    ∀ ξ, ∃ Q' : WindowStates F, Q'.HasLimit (A.comp ξ) ∧ ∀ j, Q'.ρ j ∈ extremalPhases F.L (Q'.K j) (Q'.β j) := by
  classical
  have hK := compactSpace_momentHull (Q := Q) B
  have hmet := momentHull_metrizable (Q := Q) B hA
  have hμ (j) := ErgodicMixtures.moment_mixture hf hp (Q.mesh_pos j) (F.pos_of_isBoundedFlow _ _ (Q.isBoundedFlow j))
    (Q.ν_mem j) (pureMoments Q j) (fun X x => x.eval X) (fun X => MomentHull.continuous_eval X)
    (fun X => CutoffRepresentative.centredProduct F.L (Q.K j) (Q.ν j) X) (Q.continuous_centredProduct j)
    (fun ρ hρ => ⟨⟨momentIn Q j ρ, subset_closure ⟨j, ρ, hρ.1, rfl⟩⟩, ⟨ρ, hρ, fun _ => rfl⟩, fun _ => rfl⟩)
  choose μ hintμ hopen using hμ
  obtain ⟨m, ϕ, hϕ, hconv⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => μ n.succPNat)
  set mm : Measure (MomentHull Q) := (m : Measure (MomentHull Q)) with hmm
  have : IsProbabilityMeasure mm := m.2
  have hsucc : Tendsto (fun n => (ϕ n).succPNat) atTop atTop :=
    OrderIso.pnatIsoNat.symm.tendsto_atTop.comp hϕ.tendsto_atTop
  have hint (X) : Tendsto (fun n => momentIn Q (ϕ n).succPNat (Q.ν _) X) atTop (𝓝 (∫ s, s.eval X ∂mm)) := by
    have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv)
      (BoundedContinuousFunction.mkOfCompact ⟨fun s => s.eval X, MomentHull.continuous_eval X⟩)
    exact hf.congr fun n => hintμ _ X
  have hmean (X) : evalOnMap σ X = ∫ s, s.eval X ∂mm := by
    refine tendsto_nhds_unique (((hσ X).comp hsucc).congr fun n => ?_) (hint X)
    simp only [Function.comp_apply, WindowStates.pairedValue, hρν, momentIn]
  let := TopologicalSpace.metrizableSpaceMetric (MomentHull Q)
  set Xs := mm.support; have hcl : IsClosed Xs := Measure.isClosed_support
  have hXm : MeasurableSet Xs := hcl.measurableSet
  have hae : ∀ᵐ s ∂mm, s ∈ Xs := Measure.support_mem_ae
  have hfull : mm Xs = 1 := (prob_compl_eq_zero_iff hXm).mp Measure.measure_compl_support
  have hrestrict : mm.restrict Xs = mm := Measure.restrict_eq_self_of_ae_mem hae
  let τ (ξ : ↥Xs) := ξ.1.functional
  refine ⟨SeparatedTuples.DecompositionData.mk (space := ↥Xs) (law := Measure.comap Subtype.val mm)
    (comp := τ), ⟨isCompact_iff_compactSpace.1 hcl.isCompact, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨show Measure.comap Subtype.val mm Set.univ = 1 from ?_⟩
    rw [comap_subtypeVal_apply hXm]; simpa using hfull
  · refine ⟨fun O hO ⟨ξ, hξ⟩ => ?_⟩
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO; show Measure.comap Subtype.val mm (Subtype.val ⁻¹' O') ≠ 0
    rw [comap_subtypeVal_apply hXm, Subtype.image_preimage_coe]
    rw [inter_comm, ← Measure.restrict_apply hO'.measurableSet, hrestrict]
    exact ((Measure.mem_support_iff_forall _).mp ξ.2 _ (hO'.mem_nhds hξ)).ne'
  · exact fun X => (MomentHull.continuous_eval (TupleLists.ofList X)).comp continuous_subtypeVal
  · intro X
    show (∫ ξ : ↥Xs, (ξ.1 : MomentHull Q).eval (TupleLists.ofList X) ∂Measure.comap Subtype.val mm) = σ X
    rw [integral_subtype_comap hXm fun s : MomentHull Q => s.eval (TupleLists.ofList X), hrestrict,
      ← hmean, evalOnMap, TupleLists.toList_ofList]
  · intro ξ; have hξ := (Measure.mem_support_iff_forall _).mp ξ.2
    obtain ⟨N, hN⟩ := (𝓝 ξ.1).exists_antitone_basis
    have hpos (l) : 0 < mm (interior (N l)) := hξ _ (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 (hN.mem l)))
    have hfreq (l) : ∃ᶠ k in atTop, 0 < ((μ (ϕ k).succPNat : ProbabilityMeasure _) : Measure _) (interior (N l)) := by
      have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv (isOpen_interior (s := N l))
      exact (eventually_lt_of_lt_liminf (lt_of_lt_of_le (hpos l) h)).frequently
    obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently hfreq; let jj : ℕ → ℕ+ := fun l => (ϕ (φ l)).succPNat
    have hU (l) : ∃ ρ ∈ extremalPhases F.L (Q.K (jj l)) (Q.β (jj l)), ∃ x ∈ interior (N l),
        ∀ X, (x : MomentHull Q).eval X = momentIn Q (jj l) ρ X := by
      obtain ⟨x, ⟨ρ, hρ, hx⟩, hN⟩ := hopen (jj l) _ isOpen_interior (hP l); exact ⟨ρ, hρ, x, hN, hx⟩
    choose ρ hρ x hx he using hU
    have hs : Tendsto x atTop (𝓝 ξ.1) := hN.tendsto fun l => interior_subset (hx l)
    have hjj : Tendsto jj atTop atTop := hsucc.comp hφ.tendsto_atTop
    let Q' : WindowStates F :=
      { K := fun p => Q.K (jj p.natPred)
        tendsto_K := Q.tendsto_K.comp (hjj.comp _root_.YangMills.Construction.InfiniteLattice.PeriodicExtensions.tendsto_pnatNatPred_atTop)
        β := fun p => Q.β (jj p.natPred)
        isBoundedFlow := fun p => Q.isBoundedFlow _
        ρ := fun p => ρ p.natPred
        ν := fun p => Q.ν (jj p.natPred)
        ρ_mem := fun p => (hρ _).1
        ν_mem := fun p => Q.ν_mem _ }
    refine ⟨Q', fun X => ?_, fun p => hρ p.natPred⟩
    show Tendsto _ _ (𝓝 (ξ.1.eval (TupleLists.ofList (TupleLists.toList X)))); rw [TupleLists.ofList_toList]
    have hc := (((MomentHull.continuous_eval (Q := Q) X).tendsto ξ.1).comp hs).comp _root_.YangMills.Construction.InfiniteLattice.PeriodicExtensions.tendsto_pnatNatPred_atTop
    exact hc.congr fun p => he p.natPred X
end Triple
end SystemsWithFiveBounds
end YangMills.Construction
end
