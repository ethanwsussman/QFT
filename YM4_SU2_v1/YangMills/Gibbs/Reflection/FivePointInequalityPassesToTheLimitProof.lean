import YangMills.Gibbs.Reflection.LatticeScalarProducts
import YangMills.Gibbs.Reflection.FivePointInequalityPassesToTheLimit
open Filter Topology MeasureTheory
open scoped ComplexOrder NNReal
namespace YangMills.Construction.ReflectionPositivity.FivePointLimit
open ReflectionPositivity.AxisMirror (MirrorData)
open ReflectionPositivity.TupleForm (PositiveSpan reflectedCorrelation)
open InfiniteLattice (LatticePoint AmbientSpace refinedSpacing latticeSubgroup axisStep)
open LimitConventions (ApproxTriple)
open ReflectionPositivity.LatticeScalarProduct (latticeExpectation conjReflMulShift meshAt)
open LatticeConventions (timeAxis)
open ReflectionPositivity.Reconstruction (fivePointCombination spatialBasisVec embedSpatial timeBasisVec)
open PeriodicLattice (adicGridPoints)
open SeparatedTuples (FormalSpan)
open LatticeScalarProduct (grid_of_mem mem_of_basis_step coe_nsmul_axisStep exists_time_steps)
theorem embedSpatial_spatialBasisVec (i : Fin 3) :
    embedSpatial (spatialBasisVec i) = (Pi.single i.castSucc (1 : ℝ) : AmbientSpace) := by
  fin_cases i <;> ext μ <;> fin_cases μ <;> simp [embedSpatial, spatialBasisVec]
theorem timeBasisVec_eq : timeBasisVec = (Pi.single timeAxis (1 : ℝ) : AmbientSpace) := rfl
theorem latticeExpectation_eq_reflectedCorrelation (D : MirrorData) (T : ApproxTriple D.L) (Z : FormalSpan) (j : ℕ+)
    (v : LatticePoint ((meshAt D T j : LatticeConventions.Spacing) : ℝ)) (w : AmbientSpace)
    (hw : (v : AmbientSpace) = w) : latticeExpectation D T Z Z w j =
      LatticeConventions.SiteFrame.reflectedCorrelation (meshAt D T j) timeAxis (T.state j)
        (T.spanRep j Z) v := LatticeScalarProduct.integral_conjReflMulShift_eq_reflectedCorrelation _ _ _ _ _ hw
theorem fivePointInequalityInLimit_of_latticeFormula
    (hFormula : ReflectionPositivity.LatticeScalarProduct.LatticeFormula)
    (hOne : LatticeConventions.ReflectionPositiveStates.Statement) : FivePointInequalityInLimit := by
  intro D T σ hRP hLim i t ht Z; obtain ⟨⟨δ, hδ, hZ, -⟩, hall⟩ := hFormula D T σ hLim Z Z
  obtain ⟨hrep, hadic⟩ := hall δ hδ hZ hZ; have htA : (t : ℝ) ∈ adicGridPoints D.L := ht.1
  have htpos : (0 : ℝ) < t := ht.2; have hsv := embedSpatial_spatialBasisVec i
  have hsv3 : embedSpatial (spatialBasisVec i) TimeAxis.timeIdx = 0 := rfl
  have hte : timeBasisVec TimeAxis.timeIdx = 1 := by simp [timeBasisVec_eq, TimeAxis.timeIdx, timeAxis]
  have htime : (t : ℝ) • timeBasisVec ∈ latticeSubgroup (t : ℝ) := mem_of_basis_step t timeAxis
  have hspace : (t : ℝ) • embedSpatial (spatialBasisVec i) ∈ latticeSubgroup (t : ℝ) :=
    by rw [hsv]; exact mem_of_basis_step t i.castSucc
  have hdouble : (2 * t : ℝ) • timeBasisVec ∈ latticeSubgroup (t : ℝ) := by
    simpa only [mul_smul, two_smul] using! add_mem htime htime
  have hfirst := hadic _ (grid_of_mem htA htime) (by simp [TimeAxis.timeComponent, hte])
  have hzero := (hadic 0 (grid_of_mem htA (zero_mem _)) (by simp [TimeAxis.timeComponent])).2
  have htwo := (hadic _ (grid_of_mem htA hdouble) (by simp [TimeAxis.timeComponent, hte])).2
  have hplus := (hadic _ (grid_of_mem htA (add_mem htime hspace)) (by simp [TimeAxis.timeComponent, hte, hsv3])).2
  have hminus := (hadic _ (grid_of_mem htA (sub_mem htime hspace)) (by simp [TimeAxis.timeComponent, hte, hsv3])).2
  refine ge_of_tendsto ((((hzero.sub (hfirst.2.const_mul 4)).add htwo).add hplus).add hminus) ?_
  filter_upwards [LatticeScalarProduct.eventually_refinedSpacing_le D.isAdmissible.two_le T hδ, hfirst.1]
    with j hj hint
  obtain ⟨k, htk, hstep2⟩ := exists_time_steps htpos.le ((meshAt D T j).2) hint
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun hk => htpos.ne' (by simpa [hk] using htk)
  have hfive := (hOne (meshAt D T j) (T.state j) (hRP j).1 (hRP j).2).2.2 i ⟨T.spanRep j Z.1, (hrep j hj).1⟩ k hk
  unfold LatticeConventions.SiteFrame.FivePointBound at hfive
  have hstep : ((k • axisStep ((meshAt D T j : LatticeConventions.Spacing) : ℝ) timeAxis :
      LatticePoint _) : AmbientSpace) = (t : ℝ) • timeBasisVec := by
    rw [coe_nsmul_axisStep, timeBasisVec_eq, ← htk]
  change _ = (2 * t : ℝ) • timeBasisVec at hstep2
  have hstepS : ((k • axisStep ((meshAt D T j : LatticeConventions.Spacing) : ℝ)
      (LatticeConventions.SpatialDirection.toDirection i) : LatticePoint _) : AmbientSpace) =
      (t : ℝ) • embedSpatial (spatialBasisVec i) := by
    rw [coe_nsmul_axisStep, hsv, ← htk]; rfl
  rw [latticeExpectation_eq_reflectedCorrelation D T Z.1 j 0 0 rfl,
    latticeExpectation_eq_reflectedCorrelation D T Z.1 j _ _ hstep,
    latticeExpectation_eq_reflectedCorrelation D T Z.1 j _ _ hstep2,
    latticeExpectation_eq_reflectedCorrelation D T Z.1 j
      (k • axisStep _ timeAxis + k • axisStep _ (LatticeConventions.SpatialDirection.toDirection i)) _
      (by rw [AddSubgroup.coe_add, hstep, hstepS]),
    latticeExpectation_eq_reflectedCorrelation D T Z.1 j
      (k • axisStep _ timeAxis - k • axisStep _ (LatticeConventions.SpatialDirection.toDirection i)) _
      (by rw [AddSubgroup.coe_sub, hstep, hstepS])]
  exact hfive
end YangMills.Construction.ReflectionPositivity.FivePointLimit
