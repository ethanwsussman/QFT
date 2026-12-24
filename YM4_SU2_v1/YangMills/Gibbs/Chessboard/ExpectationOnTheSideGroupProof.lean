import YangMills.Gibbs.Fields.IntegralsOfTheLiftedWilsonMeasure
import YangMills.Gibbs.Chessboard.ExpectationOnTheSideGroup
import YangMills.Lattice.Coordinates.WilsonWeightGaugeInvariance
open MeasureTheory
namespace YangMills.Construction.ChessboardTori.PeriodExpectation
theorem holds (hProj : ProjOnEdgesAndFaces.Statement) (hArith : ReflectionGridArithmetic.Statement)
    (hW : PeriodicLattice.WilsonWeightGaugeInvariance.statement) : Statement := fun D P hP => by
  subst hP; have hL1 : 1 < D.L := lt_of_lt_of_le (by norm_num) D.isAdmissible.2
  obtain ⟨hint, hZ, -, -, -⟩ := hW D.L D.m D.K D.β hL1 D.m.pos D.K.pos
  obtain ⟨⟨eL, hmap, hact, hlift⟩, -⟩ := hArith D; obtain ⟨-, -, hconf, -⟩ := hProj D D.cubicPeriod
  have hfam : AEMeasurable (D.linkFamily eL) D.cubicPeriod.haarMeasure := by
    have hcoe : Measurable fun u : Conventions.StandingParameters.gaugeGroup =>
        (u : Matrices.ComplexMatrix2) := continuous_subtypeVal.measurable
    have hlink (i : D.cubicPeriod.ForwardEdge) :
        Measurable fun U : D.cubicPeriod.GaugeConfig => U i := measurable_pi_apply i
    refine Measurable.aemeasurable (Measurable.of_eval fun b => ?_)
    unfold ChessboardSetup.linkFamily BoxTorus.edgeVariable
    by_cases h : (eL.symm b).IsForward
    · simp only [dite_eq_left h]; exact hcoe.comp (hlink _)
    · simp only [dite_eq_right h]; exact hcoe.comp (hlink _).inv
  have hm := hint.aestronglyMeasurable; rw [← hmap] at hm
  have hpart : D.cubicPeriod.partitionFunction = PeriodicLattice.partitionFunction D.L D.m D.K D.β := by
    rw [PeriodicLattice.partitionFunction, ← hmap, integral_map hfam hm]
    simp only [PeriodSubgroup.partitionFunction, PeriodicLattice.boltzmannWeight, hact]
  have hcover (U) : D.cubicPeriod.liftGaugeField U = D.liftField (D.linkFamily eL U) :=
    (dif_pos (hconf U)).trans (Subtype.ext (funext fun b => (hlift U b).symm))
  refine hpart.symm ▸ ⟨hZ, fun H hH => ?_⟩; have hHm : Measurable H := hH.1
  have hHl := hHm.comp (InfiniteLattice.measurable_liftField D.L D.m ((D.K : ℕ) : ℤ))
  have hd := ENNReal.measurable_ofReal.comp_aemeasurable' hint.aestronglyMeasurable.aemeasurable
  have heval := WilsonIntegration.lifted hd hHm
  have hG : AEStronglyMeasurable (fun W => PeriodicLattice.boltzmannWeight D.β W • H (D.liftField W))
      (D.cubicPeriod.haarMeasure.map (D.linkFamily eL)) := hm.smul hHl.aestronglyMeasurable
  simp only [ChessboardSetup.liftField] at hG
  change (∫ x, H x ∂InfiniteLattice.liftedWilsonMeasure D.L D.m D.K D.β) = _
  rw [heval, Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  congr 1; rw [← hmap, integral_map hfam hG]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only []; rw [hcover U, Complex.real_smul, hact U, mul_comm]
  congr 1; simp only [PeriodicLattice.boltzmannWeight]
  push_cast; rfl
end YangMills.Construction.ChessboardTori.PeriodExpectation
