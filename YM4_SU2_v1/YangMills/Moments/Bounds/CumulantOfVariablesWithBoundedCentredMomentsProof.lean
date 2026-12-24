import YangMills.Continuum.CumulantsMomentsAndCentredMoments
import YangMills.Moments.Correlations.JointCumulantThroughMoments
import YangMills.Response.Bounds.CumulantOfVariablesWithBoundedCentredMoments
import YangMills.Flow.Coupling.FactorialSum
open MeasureTheory
namespace YangMills.Construction.AdmissibleConstants.CentredMomentBound
open YangMills.Construction.Cumulants (mixedCumulant shiftTuple)
open YangMills.Construction.Probability (IsBoundedRealRV)
open YangMills.Construction.SetPartition (PartitionsFin blockCount blockFactorialSum)
private theorem prod_blocks_eq {n : ℕ} (π : PartitionsFin n) (f : Fin n → ℝ) :
    ∏ J ∈ π.parts, ∏ a ∈ J, f a = ∏ a, f a := by
  simpa only [π.biUnion_parts, id_eq] using (Finset.prod_biUnion (s := π.parts) (t := id) (f := f) π.disjoint).symm
theorem cumulantBoundByCentredMoments_holds (hCumulants : YangMills.Construction.Cumulants.CumulantMomentRelations)
    (hMoments : YangMills.Construction.Cumulants.MixedCumulantMomentExpansion)
    (hCount : YangMills.Construction.CouplingFlow.FactorialSumBound) : CumulantBoundByCentredMoments := by
  intro Ω _ ν _ n Z G hn hZ hG hJ
  let c : Fin n → ℝ := fun i => -∫ ω, Z i ω ∂ν; let Y := shiftTuple Z c
  have hY (i) : IsBoundedRealRV (Y i) := by simpa only [sub_neg_eq_add] using! (hZ i).sub_const (-c i)
  have hcum : mixedCumulant ν Z = mixedCumulant ν Y := ((hCumulants Ω ν n Z hZ).2.2.1 n Z c hn hZ).symm
  have hblock (J : Finset (Fin n)) (h : J.Nonempty) : ‖((∫ ω, ∏ l ∈ J, Y l ω ∂ν : ℝ) : ℂ)‖ ≤ ∏ l ∈ J, G l := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, Y, shiftTuple, c, sub_eq_add_neg] using hJ J h
  have hterm (π : PartitionsFin n) : ‖(-1 : ℂ) ^ (blockCount π - 1) * ((blockCount π - 1).factorial : ℂ) *
    ∏ J ∈ π.parts, ((∫ ω, ∏ l ∈ J, Y l ω ∂ν : ℝ) : ℂ)‖ ≤ ((blockCount π - 1).factorial : ℝ) * ∏ i, G i := by
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
      norm_prod, ← prod_blocks_eq π G]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun J hJp => hblock J (π.nonempty_of_mem_parts hJp)
  rw [hcum, hMoments Ω ν n Y (by omega) hY]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun π _ => hterm π).trans ?_); rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => hG i); rw [← Nat.cast_sum, mul_comm]
  exact_mod_cast (hCount n (by omega)).trans
    (Nat.mul_le_mul_left n.factorial (Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)))
end YangMills.Construction.AdmissibleConstants.CentredMomentBound
