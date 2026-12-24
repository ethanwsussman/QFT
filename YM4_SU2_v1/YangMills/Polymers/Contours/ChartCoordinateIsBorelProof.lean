import YangMills.Polymers.Contours.ChartMarkMeasurability
import YangMills.Polymers.Contours.LeastLogOfTheGroup
import YangMills.Polymers.Contours.TreesOfABlock
noncomputable section
open scoped Quaternion
open MeasureTheory
namespace YangMills.Construction.StepCosts
open BlockAverages LumpContours GaugeFixing TorusFields TorusLumps
attribute [local instance] quaternionBorel quaternionBorelSpace
theorem measurableQuaternion_minimalLog :
    MeasurableQuaternion fun g : UnitQuaternion => ((minimalLog g : imaginaryQuaternions) : ℍ[ℝ]) :=
  measurable_of_continuousOn_compl_singleton (-1 : UnitQuaternion) QuaternionLog.continuousOn_coe_minimalLog
variable {F : BlockFrame} {j : ℕ} in
theorem continuous_readAtLevel {m : ℕ} (j : ℕ) : Continuous (readAtLevel (n := m) F j) := by
  unfold readAtLevel; fun_prop
instance instSecondCountableTorusField (m : ℕ) [NeZero m] : SecondCountableTopology (TorusField m) := by
  unfold TorusField; infer_instance
instance instBorelTorusField (m : ℕ) [NeZero m] : BorelSpace (TorusField m) := by unfold TorusField; infer_instance
theorem chartCoordMeasurable_holds : ChartCoordMeasurable := by
  intro ℓ n _ b
  classical
  simp_rw [BlockTrees.chartCoord_eq]
  refine Measurable.comp (g := fun u : UnitQuaternion => ((minimalLog u : imaginaryQuaternions) : ℍ[ℝ]))
    measurableQuaternion_minimalLog ?_
  have hg (x) : Measurable fun p : TorusField n × TorusField (n * ℓ.side) => BlockTrees.blockGauge ℓ.side p.2 x :=
    (BlockTrees.measurable_blockGauge x).comp measurable_snd
  have hl : Measurable fun p : TorusField n × TorusField (n * ℓ.side) =>
      BlockTrees.blockGauge ℓ.side p.2 b.1 * p.2 b.1 b.2 *
        (BlockTrees.blockGauge ℓ.side p.2 (b.1 + TorusFields.unitStep _ b.2))⁻¹ :=
    ((hg b.1).mul ((BlockTrees.measurable_link _ _).comp measurable_snd)).mul (hg _).inv
  split_ifs
  · exact hl.mul ((BlockTrees.measurable_link _ _).comp measurable_fst).inv
  · exact hl
end YangMills.Construction.StepCosts
end
