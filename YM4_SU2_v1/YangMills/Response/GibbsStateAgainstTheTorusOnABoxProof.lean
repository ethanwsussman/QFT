import YangMills.Response.Fields.PeriodicGibbsLimits
import YangMills.Gibbs.Chessboard.BoundaryAndTorusComparison
open MeasureTheory
open scoped ComplexOrder
namespace YangMills.Construction.ChessboardTori.GibbsBoundByTorusOnBlock
open InfiniteLattice InfiniteLattice.GibbsEquivalences
open Filter WindowComparison
theorem gibbsBoundByTorusOnBlock_holds (hElem : ElementaryLatticeFacts) (hWindow : PeriodicLift.Statement)
    (hProb : WilsonLaw.LiftedWilsonMeasureIsProbability) : GibbsBoundByTorusOnBlock.Statement := by
  intro D g ν hν H hH hreal hHmeas; have : IsProbabilityMeasure ν := hν.1
  let B := g.fundamentalBlock; let W := window D B
  obtain ⟨hf,hp,hSpec,-⟩ := hElem D.mesh D.β D.mesh_pos D.beta_pos
  let F (U) := Real.exp (H U).re; let A (U) := (F U : ℂ)
  have hA : IsBoundedObservable A := by
    obtain ⟨hm, M, hM⟩ := hH
    refine ⟨Complex.measurable_ofReal.comp (Real.measurable_exp.comp (Complex.measurable_re.comp hm)),
      Real.exp M, fun U => ?_⟩
    simpa only [A, F, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hM U))
  have hlocal : DependsOnlyOnLinks (W.links : Set D.Link) A := by
    have hfin : (positiveLinksWithin D.mesh B).Finite :=
      FieldsAtSpacing.LinkFunctions.finite_positiveLinksWithin D.mesh_pos (g.isBounded_block 0)
    have hreg : IsRegionMeasurable B H := Measurable.mono hHmeas (biSup_mono fun b hb =>
      ⟨interior_subset hb.1, interior_subset hb.2⟩) le_rfl
    rw [IsRegionMeasurable, FieldsAtSpacing.LinkFunctions.regionSigma_eq_linkSigma, ← D.coe_boxLinks hfin] at hreg
    intro U V e
    have he : H U = H V := FieldsAtSpacing.LinkFunctions.dependsOnlyOnLinks_of_isLinkMeasurable
      hreg U V fun b hb => congrFun e ⟨b,hb⟩
    simp only [A,F,he]
  let K := W.conditionalExpectation D.mesh_pos D.β A; have hK : IsBoundedObservable K := (hSpec W).1 A hA
  let d := 4 * D.β * (D.boundaryPlaquetteCount B : ℝ)
  have hmean (η) : (∫ U, A U ∂ν).re ≤ Real.exp d * (K η).re := by
    obtain ⟨_, hd⟩ := hν.2; rw [← hd W A hA]
    refine (integral_re (hK.integrable ν)).symm.trans_le ?_
    refine (integral_mono (hK.integrable ν).re (integrable_const (Real.exp d * (K η).re))
      fun ξ => kernel_le hf hp F hA (fun U => (Real.exp_pos _).le) hlocal ξ η).trans_eq (by simp)
  have hJ : Real.exp (∫ U, H U ∂ν).re ≤ (∫ U, A U ∂ν).re := by
    refine (congrArg Real.exp (integral_re (hH.integrable ν)).symm).trans_le ?_
    refine le_trans ?_ (integral_re (hA.integrable ν)).le
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) (hH.integrable ν).re (hA.integrable ν).re
  have hsub := GibbsEquivalences.links_subset_positiveLinks W
  have hfin := WilsonOperator.thickenedLinks_finite W.links; let S := hfin.toFinset
  have hside : Tendsto (fun j : ℕ+ => PeriodicLattice.torusSide D.L j) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt D.one_lt_factor).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2)).comp tendsto_PNat_val_atTop_atTop
  filter_upwards [hside.eventually_gt_atTop (PeriodicLift.endpointDiameter S)] with j hj
  let D' := D.withExponent j; let μ : Measure D.GaugeField := D'.liftedMeasure
  have : IsProbabilityMeasure μ := hProb D.L j D.K D.β (lt_of_lt_of_le (by norm_num) D.isAdmissible.2)
  have hL : (W.links : Set D.Link) ⊆ S := fun _ h => hfin.mem_toFinset.mpr (Or.inl h)
  have hd : (∫ U, K U ∂μ) = ∫ U, A U ∂μ := by
    unfold K; rw [← PeriodicGibbsOfTorusLimits.specKernel_eq_conditionalExpectation D.mesh_pos D.β W hsub A]
    exact (hWindow D'.toStandingParameters D.β D.beta_pos).2 W.links S hL
      (fun _ h => WilsonOperator.thickenedLinks_subset hsub (hfin.mem_toFinset.mp h))
      (fun _ h => hfin.mem_toFinset.mpr h) hj A hA (fun U V e => hlocal _ _ (funext fun b => congrFun e ⟨b.1,hL b.2⟩))
  have he : (fun U => Complex.exp (H U)) = A := funext fun U => by
    unfold A F; rw [Complex.ofReal_exp, show ((H U).re : ℂ) = H U from Complex.ext rfl (by simp [hreal U])]
  change _ ≤ ‖∫ U : D.GaugeField, Complex.exp (H U) ∂μ‖; rw [he, ← hd]
  have hb : d ≤ 96 * D.β * (PeriodicLattice.torusSide D.L D.m / D.mesh) ^ 3 := by
    change 4 * D.β * (D.boundaryPlaquetteCount (g.block 0) : ℝ) ≤ _
    linarith only [mul_le_mul_of_nonneg_left (BoxBoundaryCount.boundary_bound g) D.beta_pos.le]
  refine (Real.exp_le_exp.mpr (sub_le_sub_left hb _)).trans ?_
  rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _), mul_comm]; refine hJ.trans ?_
  have ht := integral_mono (integrable_const (μ := μ) (∫ U, A U ∂ν).re)
    ((hK.integrable μ).re.const_mul (Real.exp d)) hmean
  rw [integral_const_mul, integral_const, probReal_univ, one_smul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    ((integral_re (hK.integrable μ)).trans_le (Complex.re_le_norm _)) (Real.exp_pos _).le)
end YangMills.Construction.ChessboardTori.GibbsBoundByTorusOnBlock
