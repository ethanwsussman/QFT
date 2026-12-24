import YangMills.Continuum.MultilinearityOfALimitFunctional
import YangMills.Gibbs.Reflection.ReflectionFormsAndContraction
import YangMills.Moments.Model.CanonicalDecompositionAlongStatesProof
namespace YangMills.Construction
namespace SystemsWithFiveBounds
open MeasureTheory Filter InfiniteLattice
open scoped ComplexOrder Matrix
open LimitTheorem
open SeparatedTuples (TupleFunctional SepTuple)
private theorem finsum_mul_sub_eq {a : ℝ} (ha : 0 < a) {f : AmbientSpace → ℝ} (hf : HasCompactSupport f)
    (U : GaugeField a) (c : ℝ) : ∑ᶠ p : ElementaryPlaquette a, f p.center * (faceEnergy U p - c) =
      smearedEnergy f U - c * ∑ᶠ p : ElementaryPlaquette a, f p.center := by
  have hfin := ReflectionPositivity.RepresentativeCovariance.finite_center_support ha hf
  have h₁ : (Function.support fun p : ElementaryPlaquette a => faceEnergy U p • f p.center).Finite :=
    hfin.subset (Function.support_smul_subset_right (faceEnergy U) fun p => f p.center)
  have h₂ := hfin.subset (Function.support_mul_subset_right (fun _ => c) fun p : ElementaryPlaquette a => f p.center)
  unfold smearedEnergy; rw [mul_finsum, ← finsum_sub_distrib h₁ h₂]
  exact finsum_congr fun p => by simp only [smul_eq_mul]; ring
open WindowLimits
open TestSpaces (SepTupleOfCard)
variable {F : StatedSideFamily} {N : BoundConstants} (Q : WindowStates F) {σ : TupleFunctional}
structure WindowEstimates : Prop where
  growth : SeparatedPowerBound.GrowthFromPowerSepBound
  periodicGibbs : InfiniteLattice.PeriodicGibbsAtSpacing.Statement
  plateaux : ReflectionPositivity.LimitPlateaux.LimitPlateauxTheorem
  basic : InfiniteLattice.BasicStructure.Statement
  symmetries : InfiniteLattice.PeriodicGibbsSymmetries.Statement
  expectation : InfiniteLattice.PeriodicGibbsObservableExpectation
  limits : ReflectionPositivity.LimitSymmetries.LimitHasSymmetries

theorem WindowEstimates.approximation (P : WindowEstimates) (Q : WindowStates F) : StatesApproximation Q := by
  refine ⟨fun j => ?_, @fun j f hf U => ?_⟩
  · have : IsProbabilityMeasure (Q.ρ j) := (Q.ρ_mem j).1.1
    have hSj := P.periodicGibbs (Q.mesh j) (Q.mesh_pos j) (Q.β j) (Q.β_pos j) (Q.ρ j) (Q.ρ_mem j)
    exact ⟨hSj.1, fun H hH => (hSj.2.2 H hH).2.2.2⟩
  · have hmean := (P.expectation.1 F.L (Q.K j) (Q.β j) F.admissible (Q.β_pos j) (Q.ν j) (Q.ν_mem j)).2 f hf
    rw [hmean.1]; refine Eq.trans ?_ (finsum_mul_sub_eq (Q.mesh_pos j) hf.2.2 U _)
    refine finsum_congr fun p => ?_; simp only [RCLike.ofReal_real_eq_id, id]; rfl
open scoped Topology
private theorem exists_onePoint_eq (hE : InfiniteLattice.PeriodicGibbsObservableExpectation) (hσ : Q.HasLimit σ) :
    ∃ c : ℝ, ∀ X : SepTupleOfCard 1, evalOnMap σ ⟨1, X⟩ = c * ∫ x, X.1 0 x := by
  have hL := F.admissible
  let z : ℕ+ → ℝ := fun j =>
    6 * (refinedSpacing F.L (Q.K j) ^ 4)⁻¹ * meanFaceEnergy (L := F.L) (K := Q.K j) (Q.ρ j) -
    6 * (refinedSpacing F.L (Q.K j) ^ 4)⁻¹ * meanFaceEnergy (L := F.L) (K := Q.K j) (Q.ν j)
  have hmoment (X : SepTupleOfCard 1) (j : ℕ+) : Q.pairedValue j ⟨1, X⟩ = z j * realRiemannSum F.L (Q.K j) (X.1 0) := by
    have hT := LimitTheorem.CutoffRepresentatives.mem_compactTestFunctions_of_c1 (X.2.1 0)
    have e₁ := (hE.1 F.L (Q.K j) (Q.β j) hL (Q.β_pos j) (Q.ρ j) (Q.ρ_mem j)).2 _ hT
    have e₂ := (hE.1 F.L (Q.K j) (Q.β j) hL (Q.β_pos j) (Q.ν j) (Q.ν_mem j)).2 _ hT
    rw [SystemsWithFiveBounds.pairedValue_singleton Q, e₁.1, e₁.2, e₂.1, e₂.2]; exact (sub_mul _ _ _).symm
  have htend (X : SepTupleOfCard 1) : Tendsto (fun j => z j * realRiemannSum F.L (Q.K j) (X.1 0)) atTop
    (𝓝 (evalOnMap σ ⟨1, X⟩)) := (hσ ⟨1, X⟩).congr fun j => hmoment X j
  have hriem (X : SepTupleOfCard 1) : Tendsto (fun j : ℕ+ => realRiemannSum F.L (Q.K j) (X.1 0)) atTop
    (𝓝 (∫ x, X.1 0 x)) := (hE.2 _ hL _ (X.2.1 0).1 (X.2.1 0).2.1).comp (SystemsWithFiveBounds.tendsto_K_coe Q)
  refine ⟨evalOnMap σ ⟨1, unitTest⟩, fun X => ?_⟩
  have he := (htend X).mul (hriem unitTest)
  rw [show ∫ x, unitTest.1 0 x = 1 from unitBump.integral_normed, mul_one] at he
  exact tendsto_nhds_unique he (((htend unitTest).mul (hriem X)).congr fun j => mul_right_comm _ _ _)
structure LimitAlongStatesConditions (σ : TupleFunctional) : Prop where
  isSepFunctional : YangMills.Construction.TestSpaces.IsSepFunctional (evalOnMap σ)
  continuous : σ.IsAdmissiblyContinuous
  symmetries : TupleSymmetries σ
  onePoint_eq : ∃ c : ℝ, ∀ X : SepTupleOfCard 1, evalOnMap σ ⟨1, X⟩ = c * ∫ x, X.1 0 x

theorem WindowEstimates.limit_conditions (P : WindowEstimates) (B : BoundsHoldAt F N)
    (Q : WindowStates F) (hσ : Q.HasLimit σ) : LimitAlongStatesConditions σ := by
  obtain ⟨hm, hc⟩ := regular_of_limit B P.approximation hσ
  obtain ⟨hp, hi, hr⟩ := P.limits (unitAxisMirrorData F.admissible) _ σ
    hc (P.approximation Q).isReflPos (convergesTo_latticeApprox (P.approximation Q) hσ)
  have hvalue (X : SepTuple) : σ X = evalOnMap σ (TupleLists.ofList X) := by
    simp only [evalOnMap, TupleLists.toList_ofList]
  exact ⟨ReflectionPositivity.LimitSymmetries.isMultilinearSepFunctional_of_tupleFunctional _ σ hvalue hm, hc,
    ⟨hp, hi.1, ReflectionPositivity.FormProperties.isPosSemidef_reflectionForm σ (fun _ _ X hX c => hr _ rfl X hX c)⟩,
    exists_onePoint_eq Q P.expectation hσ⟩

open TestSpaces (IsSepFunctional) in
private theorem schwingerSequence_of_testSpaceGrowth {k : ℕ} {c C κ : ℝ} {σ : TupleFunctional}
    (hf : IsSepFunctional (evalOnMap σ)) (hg : TestSpaces.GrowthBound k c C κ (evalOnMap σ)) :
    ∃ T, LimitTheorem.HasSchwingerSequence σ T ∧ LimitTheorem.SatisfiesGrowth T k c C κ := by
  obtain ⟨hk, hc, hC, hκ, U, hU, hUb⟩ := hg
  refine ⟨U, ⟨hf,hU⟩, fun m φ => ?_⟩
  have hcoef : 0 ≤ c * C ^ (m + 1) * ((m + 1).factorial : ℝ) ^ κ := by positivity
  have h := hUb (m+1) (Nat.succ_pos _) φ; have hfin := φ.2.1.2 _ (Nat.mul_pos hk (Nat.succ_pos m))
  have he := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin).ne h
  rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoef] at he

theorem WindowEstimates.growth_bound (P : WindowEstimates) (B : BoundsHoldAt F N) (Q : WindowStates F) (hσ : Q.HasLimit σ) :
    LimitTheorem.GrowthBound (windowLimitConstants F.M N) σ := by
  have h := P.limit_conditions B Q hσ
  obtain ⟨c, hc⟩ := h.onePoint_eq
  have habs := abs_onePointConst_le Q B hσ hc
  have hN := B.admissible_constants
  apply schwingerSequence_of_testSpaceGrowth h.isSepFunctional
  refine P.growth F.M N.sepExponent (powerConst N) (max 1 N.factorialExponent) _ c _ F.one_le_M
    (mul_pos hN.aStar_pos (hN.ballConst_pos 1 one_pos)).le
    (zero_le_one.trans (le_max_left 1 _)) habs h.isSepFunctional hc (@fun n _ d hd X hX => ?_)
  have hb := Q.abs_limitMoment_le B hσ X hd one_pos hX.1
    ⟨hd, fun i j hij => hX.2.trans (iInf_le_of_le i (iInf_le_of_le j (iInf_le_of_le hij le_rfl)))⟩
  exact hb.trans (mul_le_mul_of_nonneg_right (momentWeight_le hN n d)
    (Finset.prod_nonneg fun _ _ => sharpNormR4_nonneg _ _))

end SystemsWithFiveBounds
end YangMills.Construction
