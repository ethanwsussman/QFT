import YangMills.Foundations.Analysis.ResamplingProductCoordinates
import YangMills.Flow.QuaternionWilsonMeasure
import YangMills.Response.Coordinates.CountingSitesBondsPlaquettes
noncomputable section
open MeasureTheory
open scoped Quaternion
namespace YangMills.Construction.ClusterExpansionOfAStep
open SoftAverages (quaternionToMatrix quaternionToMatrix_mul)
open Matrices PeriodicLattice
section Sites
variable {L m K n : ℕ}
theorem periodicSite_period_length (hn : n = 2 * L ^ (m + K)) (hL : 0 < L) :
    torusSide L m = (n : ℝ) * meshSize L (K : ℤ) := by
  rw [hn, AxialReversal.torusSide_eq_mul_meshSize hL (K : ℤ)]
  push_cast; rw [pow_add, zpow_add₀ (by exact_mod_cast hL.ne'), zpow_natCast, zpow_natCast]
private def periodicEquiv (hn : n = 2 * L ^ (m + K)) (hL : 0 < L) : TorusFields.TorusSite n ≃ Site L m (K : ℤ) :=
  Counting.siteEquiv hL (periodicSite_period_length hn hL)
private theorem torusSite_periodicSite (hn : n = 2 * L ^ (m + K)) (hL : 0 < L) (x : TorusFields.TorusSite n) :
    torusSiteOfLatticeSite n (periodicLatticeSite L m (K : ℤ) x) = x := (periodicEquiv hn hL).symm_apply_apply x
private theorem periodicSite_torusSite (hn : n = 2 * L ^ (m + K)) (hL : 0 < L) (s : Site L m (K : ℤ)) :
    periodicLatticeSite L m (K : ℤ) (torusSiteOfLatticeSite n s) = s := (periodicEquiv hn hL).apply_symm_apply s
variable [NeZero n]
theorem periodicSite_add_unitStep (hn : n = 2 * L ^ (m + K)) (hL : 0 < L) (x : TorusFields.TorusSite n)
    (μ : Fin 4) : periodicLatticeSite L m (K : ℤ) (x + TorusFields.unitStep n μ) =
      periodicLatticeSite L m (K : ℤ) x + unitStep L m (K : ℤ) μ := by
  have hs : unitStep L m (K : ℤ) μ = offsetSite (0 : Site L m (K : ℤ)) (Pi.single μ 1) := by
    simp [offsetSite, Pi.single_apply, ite_smul]
  have ha : meshSize L (K : ℤ) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hL.ne')
  refine Subtype.ext (funext fun ν => ?_); rw [hs]
  simp only [periodicLatticeSite, AddSubgroup.coe_add, Pi.add_apply, QuaternionModel.coe_offsetSite_apply,
    ← AddCircle.coe_add, ← add_mul, ← Int.cast_add, TorusMetric.gridCast_eq_iff_zmod ha (periodicSite_period_length hn hL)]
  simp only [Int.cast_add, ZMod.intCast_zmod_cast, TorusFields.unitStep, Pi.single_apply]
  split_ifs <;> simp
end Sites
section
variable {L m K n : ℕ} [NeZero n]
-- Bonds
private theorem forwardFrom_positive (s : Site L m (K : ℤ)) (μ : Fin 4) : (Bond.forwardFrom s μ).IsPositivelyOriented :=
  ⟨μ, by simp [Bond.forwardFrom]⟩
private theorem axis_of_sub_eq (hbase : 1 < L) (hlevel : 0 < (m : ℤ) + K) {b : PeriodicLattice.Bond L m (K : ℤ)}
    {μ : Fin 4} (hb : b.target - b.source = unitStep L m (K : ℤ) μ) : b.axis = μ := by
  rcases b.isNeighbour.choose_spec with h | h
  · exact unitStep_injective_of_level (by omega) (by omega) (h.symm.trans hb)
  · exact absurd (hb.symm.trans h) (unitStep_ne_neg_unitStep hbase (by omega) μ _)
private def positiveBondEquiv (hn : n = 2 * L ^ (m + K)) (hbase : 1 < L) (hlevel : 0 < (m : ℤ) + K) :
    TorusFields.TorusSite n × Fin 4 ≃ PositivelyOrientedBond L m (K : ℤ) where
  toFun p := ⟨Bond.forwardFrom (periodicLatticeSite L m (K : ℤ) p.1) p.2, forwardFrom_positive _ _⟩
  invFun b := (torusSiteOfLatticeSite n b.1.source, b.1.axis)
  left_inv p :=
    Prod.ext (torusSite_periodicSite hn (Nat.zero_lt_of_lt hbase) p.1) (axis_of_sub_eq hbase hlevel (by simp [Bond.forwardFrom]))
  right_inv b := by
    obtain ⟨b, μ, h⟩ := b
    refine Subtype.ext (Bond.ext (periodicSite_torusSite hn (Nat.zero_lt_of_lt hbase) _) ?_)
    show periodicLatticeSite L m (K : ℤ) (torusSiteOfLatticeSite n b.source) + unitStep L m (K : ℤ) b.axis = b.target
    rw [periodicSite_torusSite hn (Nat.zero_lt_of_lt hbase), axis_of_sub_eq hbase hlevel h, ← h]; abel
private theorem torusGauge_forward (hn : n = 2 * L ^ (m + K)) (hbase : 1 < L) (hlevel : 0 < (m : ℤ) + K)
    (W : TorusFields.TorusField n) (x : TorusFields.TorusSite n) (μ : Fin 4) : gaugeFieldOfTorusField L m
    (K : ℤ) W (Bond.forwardFrom (periodicLatticeSite L m (K : ℤ) x) μ) = quaternionToMatrix (W x μ : ℍ[ℝ]) := by
  rw [gaugeFieldOfTorusField, Counting.gaugeFieldOfPositive_of_pos _ (forwardFrom_positive _ _)]
  let e := positiveBondEquiv hn hbase hlevel
  exact congrArg Subtype.val (congrArg (fun p : TorusFields.TorusSite n × Fin 4 =>
    unitQuaternionEquivSpecialUnitary (W p.1 p.2)) (e.symm_apply_apply (x, μ)))
private theorem torusGauge_opposite_forward (hn : n = 2 * L ^ (m + K)) (hbase : 1 < L) (hlevel : 0 < (m : ℤ) + K)
    (W : TorusFields.TorusField n) (x : TorusFields.TorusSite n) (μ : Fin 4) : gaugeFieldOfTorusField L m (K : ℤ) W
    (Bond.forwardFrom (periodicLatticeSite L m (K : ℤ) x) μ).opposite = (quaternionToMatrix (W x μ : ℍ[ℝ]))⁻¹ := by
  let b := Bond.forwardFrom (periodicLatticeSite L m (K : ℤ) x) μ
  have hb : b.IsPositivelyOriented := forwardFrom_positive _ _
  rw [← torusGauge_forward hn hbase hlevel W x μ]
  change gaugeFieldOfPositive (fieldOnPositiveBond W) b.opposite = (gaugeFieldOfPositive (fieldOnPositiveBond W) b)⁻¹
  rw [Counting.gaugeFieldOfPositive_of_pos _ hb]
  exact Counting.gaugeFieldOfPositive_of_opposite hbase hlevel _ (b := b.opposite) hb
private theorem torusGauge_plaquette (hn : n = 2 * L ^ (m + K)) (hbase : 1 < L) (hlevel : 0 < (m : ℤ) + K)
    (W : TorusFields.TorusField n) (x : TorusFields.TorusSite n) (μ ν : Fin 4) (h : μ < ν) :
    plaquetteHolonomy (gaugeFieldOfTorusField L m (K : ℤ) W) ⟨periodicLatticeSite L m (K : ℤ) x, μ, ν, h⟩ =
      quaternionToMatrix (TorusFields.holonomy W x μ ν : ℍ[ℝ]) := by
  simp only [plaquetteHolonomy, pathHolonomy, Plaquette.boundaryBonds, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  rw [← periodicSite_add_unitStep hn (Nat.zero_lt_of_lt hbase), ← periodicSite_add_unitStep hn (Nat.zero_lt_of_lt hbase), torusGauge_forward hn hbase hlevel,
    torusGauge_forward hn hbase hlevel, torusGauge_opposite_forward hn hbase hlevel, torusGauge_opposite_forward hn hbase hlevel]
  simp only [TorusFields.holonomy, Submonoid.coe_mul, quaternionToMatrix_mul, SharedProofs.quaternionToMatrix_inv, mul_assoc]
-- Measure
private def plaquetteEquiv (hn : n = 2 * L ^ (m + K)) (hL : 0 < L) :
    {p : TorusFields.TorusPlaquette n // p.2.1 < p.2.2} ≃ Plaquette L m (K : ℤ) where
  toFun p := ⟨periodicLatticeSite L m (K : ℤ) p.1.1, p.1.2.1, p.1.2.2, p.2⟩
  invFun p := ⟨(torusSiteOfLatticeSite n p.origin, p.firstAxis, p.secondAxis), p.firstAxis_lt_secondAxis⟩
  left_inv _ := Subtype.ext (Prod.ext (torusSite_periodicSite hn hL _) rfl)
  right_inv _ := Plaquette.ext (periodicSite_torusSite hn hL _) rfl rfl
private theorem measurable_boltzmannWeight (hn : n = 2 * L ^ (m + K)) (hL : 0 < L) (β : ℝ) :
    Measurable (boltzmannWeight (L := L) (m := m) (j := (K : ℤ)) β) := by
  let : Finite (Plaquette L m (K : ℤ)) := Finite.of_equiv _ (plaquetteEquiv hn hL)
  exact (Real.continuous_exp.comp (continuous_const.mul HaarWilsonInvarianceProof.continuous_wilsonAction)).measurable
private theorem map_fieldHaar_positive (h1 : TorusFields.haarUnit.map unitQuaternionEquivSpecialUnitary =
    ComplexMatrix2.haarProb) (hn : n = 2 * L ^ (m + K)) (hbase : 1 < L) (hlevel : 0 < (m : ℤ) + K) :
    (TorusFields.fieldHaar n).map (fun W : TorusFields.TorusField n =>
    (fieldOnPositiveBond W : PositivelyOrientedBond L m (K : ℤ) → ComplexMatrix2.specialUnitary)) =
    gaugeFieldHaar L m (K : ℤ) := by
  let e := (positiveBondEquiv hn hbase hlevel).symm
  simpa only [h1] using! ProductCoordinates.map_nested_pi_readout TorusFields.haarUnit e.injective (g := fun _ =>
    unitQuaternionEquivSpecialUnitary) (fun _ => unitQuaternionEquivSpecialUnitary.continuous.measurable)
end
theorem wilsonMeasureOnTorusFields : WilsonMeasureOnTorusFields := by
  intro L m K n _ hn h2; have hp : 1 < L ^ (m + K) := by omega
  have hmk : m + K ≠ 0 := by intro h; simp [h] at hp
  have hbase : 1 < L := (Nat.one_lt_pow_iff hmk).mp hp; have hlevel : 0 < (m : ℤ) + K := by omega
  -- The change of variables combines reindexing by positive bonds with
  -- the quaternion–SU(2) isomorphism, both measurably invertible.
  let E := (MeasurableEquiv.curry (TorusFields.TorusSite n) (Fin 4) _).symm.trans (MeasurableEquiv.arrowCongr'
    (positiveBondEquiv hn hbase hlevel) unitQuaternionEquivSpecialUnitary.toHomeomorph.toMeasurableEquiv)
  have hfield : Measurable (fun W : TorusFields.TorusField n =>
      (fieldOnPositiveBond W : PositivelyOrientedBond L m (K : ℤ) → ComplexMatrix2.specialUnitary)) :=
    E.measurable
  have hmc : Measurable (gaugeFieldOfTorusField (n := n) L m (K : ℤ)) :=
    IsometryInvariance.measurable_gaugeFieldOfPositive.comp hfield
  have haction (W : TorusFields.TorusField n) :
      PeriodicLattice.wilsonAction (gaugeFieldOfTorusField L m (K : ℤ) W) = TorusFields.wilsonAction Finset.univ W := by
    rw [PeriodicLattice.wilsonAction, ← finsum_comp_equiv (plaquetteEquiv hn (Nat.zero_lt_of_lt hbase)),
      finsum_eq_sum_of_fintype, TorusFields.wilsonAction]
    classical
    rw [Finset.sum_subtype (TorusFields.plaquettesIn (Finset.univ : Finset (TorusFields.TorusSite n)))
      (p := fun p : TorusFields.TorusPlaquette n => p.2.1 < p.2.2)
      (by intro p; simp [TorusFields.plaquettesIn])]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨⟨x, μ, ν⟩, h⟩ := p; show plaquetteCost _ ⟨periodicLatticeSite L m (K : ℤ) x, μ, ν, h⟩ = _
    have := (unitQuaternionHaarTraceNorm_holds.2.1 (TorusFields.holonomy W x μ ν)).1
    rw [coe_unitQuaternionEquivSpecialUnitary] at this
    rw [plaquetteCost, torusGauge_plaquette hn hbase hlevel, TorusFields.plaquetteEnergy, this]
  have hdensity (β : ℝ) (W : TorusFields.TorusField n) :
      boltzmannWeight β (gaugeFieldOfTorusField L m (K : ℤ) W) = TorusLumps.wilsonWeight β n W := by
    rw [boltzmannWeight, haction, TorusLumps.wilsonWeight, dite_eq_right (NeZero.ne n)]
  have hhaar : (TorusFields.fieldHaar n).map (gaugeFieldOfTorusField L m (K : ℤ)) = productHaarMeasure L m (K : ℤ) := by
    rw [productHaarMeasure, ← map_fieldHaar_positive unitQuaternionHaarTraceNorm_holds.1 hn hbase hlevel,
      Measure.map_map IsometryInvariance.measurable_gaugeFieldOfPositive hfield]
    rfl
  have hmass (β : ℝ) : partitionFunction L m K β = ∫ W, TorusLumps.wilsonWeight β n W ∂(TorusFields.fieldHaar n) := by
    rw [partitionFunction, ← hhaar,
      integral_map hmc.aemeasurable (measurable_boltzmannWeight hn (Nat.zero_lt_of_lt hbase) β).aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun W => hdensity β W)
  refine
    { siteBijective := (periodicEquiv hn (Nat.zero_lt_of_lt hbase)).bijective
      gaugeField_injective := HaarWilsonInvarianceProof.gaugeFieldOfPositive_injective.comp E.injective
      range_gaugeField := ?_
      gaugeField_forwardFrom := torusGauge_forward hn hbase hlevel
      plaquetteHolonomy_eq := torusGauge_plaquette hn hbase hlevel
      measurable_gaugeField := hmc
      partitionFunction_eq := hmass
      wilsonGibbsMeasure_eq := ?_ }
  · change Set.range (gaugeFieldOfPositive ∘ E) = _
    rw [Set.range_comp, E.surjective.range_eq, Set.image_univ, Counting.range_gaugeFieldOfPositive hbase hlevel]
  · intro β; rw [wilsonGibbsMeasure, hmass, ← hhaar]
    congr 1; ext A hA
    have hf : Measurable fun U => ENNReal.ofReal (boltzmannWeight (L := L) (m := m) (j := (K : ℤ)) β U) :=
      (measurable_boltzmannWeight hn (Nat.zero_lt_of_lt hbase) β).ennreal_ofReal
    rw [withDensity_apply _ hA, Measure.map_apply hmc hA, withDensity_apply _ (hmc hA), setLIntegral_map hA hf hmc]
    simp_rw [hdensity]
end YangMills.Construction.ClusterExpansionOfAStep
end
