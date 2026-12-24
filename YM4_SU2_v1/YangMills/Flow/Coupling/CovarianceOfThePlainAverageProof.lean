import YangMills.Flow.Coupling.PlainDifferentialAtOneOnComplexFormsProof
set_option linter.unusedSimpArgs false
namespace YangMills.Construction.RunningCouplingSlope
open Tower
theorem contourMeanGaugeCovariant_holds (hb : PeriodicLattice.BlockPaths.ForAverages) :
    ContourMeanGaugeCovariant := fun L hL n k j hn hj V v hv c hc => by
  have hdet (x) : Matrix.det (v x) = 1 := hv x
  have h1 : contourMean (PeriodicLattice.gaugeTransform v V) c =
      v (c.source.toSublattice (PeriodicLattice.levelDepth k j)) * contourMean V c *
        (v (c.target.toSublattice (PeriodicLattice.levelDepth k j)))⁻¹ := by
    have hfin := (PeriodicLattice.BlockPaths.block_count hb hL hn hj c.source).1
    have hcross := (hb L n k hL.1 hL.2 hn j hj).2 c hc
    have hgauge := PeriodicLattice.pathHolonomy_gaugeTransform_of_isGaugeMap V v hv
    have hleg := ContourMeanDerivative.leg_geometry hb hL hn hj
    rw [contourMean, contourMean, finsum_mem_eq_finite_toFinset_sum _ hfin,
      finsum_mem_eq_finite_toFinset_sum _ hfin, Matrix.mul_smul, Matrix.smul_mul]
    congr 1; rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun π _ => ?_
    rw [Set.Finite.mem_toFinset] at hx; have hx' := (hcross x hx).1
    rw [contourHolonomy, contourHolonomy, hgauge _ _ _ (hleg c.source x hx π).2, hgauge _ _ _ (hcross x hx).2.1,
      hgauge _ _ _ (hleg c.target (PeriodicLattice.shiftAcross c x) hx' π).2]
    have cancel (y : Vertex L n k j) (M : Matrices.ComplexMatrix2) : (v y)⁻¹ * (v y * M) = M := by
      rw [← mul_assoc, SharedProofs.inv_mul_of_mem_complexGaugeGroup (hv y), one_mul]
    have hu : IsUnit (Matrix.det (v (PeriodicLattice.shiftAcross c x))) := by rw [hdet]; exact isUnit_one
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hu]
    simp only [mul_assoc, cancel]
  have h2 : meanRadius (PeriodicLattice.gaugeTransform v V) c = meanRadius V c := by
    rw [meanRadius, meanRadius, h1, Matrix.det_mul, Matrix.det_mul, hdet, Matrix.det_nonsing_inv, hdet]; simp
  exact ⟨h2, by rw [normalizedMean, normalizedMean, h2, h1, Matrix.mul_smul, Matrix.smul_mul]⟩
end YangMills.Construction.RunningCouplingSlope
