import Solution.GaugeGroups.WilsonTrace
import YangMills.GaugeGroups.ExponentialChart
import YangMills.Polymers.Contours.LinkLaw
noncomputable section
namespace YangMills.GaugeGroups
open MeasureTheory Construction
open scoped RealInnerProductSpace Matrix


namespace SimpleModel
variable (S : SimpleModel)

theorem degree_pos : 0 < S.D.d := by
  have h := S.D.c_pos
  rw [S.normalized] at h; exact_mod_cast h

def basis : OrthonormalBasis (Fin S.D.dim) ℝ S.D.traceLieAlgebra := stdOrthonormalBasis ℝ S.D.traceLieAlgebra

/-- The mean squared Hilbert–Schmidt norm of the adjoint actions in the
normalized trace metric. -/
def casimir : ℝ := (∑ i, ∑ j, ‖⁅(S.basis i : S.D.TraceMatrix), (S.basis j : S.D.TraceMatrix)⁆‖ ^ 2) / S.D.dim

private theorem noncommuting_pair : ∃ i j, ⁅(S.basis i : S.D.TraceMatrix), (S.basis j : S.D.TraceMatrix)⁆ ≠ 0 := by
  by_contra! h
  let f : S.D.traceLieAlgebra →ₗ[ℝ] Matrix (Fin S.D.d) (Fin S.D.d) ℂ := S.D.traceLieAlgebra.subtype
  have expand (x : S.D.traceLieAlgebra) : f x = ∑ i, S.basis.repr x i • f (S.basis i) := by
    simpa only [map_sum, map_smul] using congrArg f (S.basis.sum_repr x).symm
  have comm (i j) : Commute (f (S.basis i)) (f (S.basis j)) := by apply sub_eq_zero.mp; exact h i j
  obtain ⟨X, hX, Y, hY, hXY⟩ := S.simple.1
  apply hXY
  let x : S.D.traceLieAlgebra := ⟨X, hX⟩
  let y : S.D.traceLieAlgebra := ⟨Y, hY⟩
  change f x * f y - f y * f x = 0; apply sub_eq_zero.mpr
  change Commute (f x) (f y); rw [expand x, expand y]
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    ((comm i j).smul_left _).smul_right _

theorem dim_pos : 0 < S.D.dim := by
  obtain ⟨i, _⟩ := S.noncommuting_pair
  exact lt_of_le_of_lt (Nat.zero_le _) i.isLt

theorem casimir_pos : 0 < S.casimir := by
  obtain ⟨i, j, h⟩ := S.noncommuting_pair
  refine div_pos (Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr h)⟩⟩) ?_
  exact_mod_cast S.dim_pos

def model : Wilson.GaugeModel := letI : NeZero S.D.d := ⟨S.degree_pos.ne'⟩
  Wilson.ofMatrixSubgroup S.D.closedGroup S.D.dim S.casimir

theorem haar_probability : IsProbabilityMeasure (Wilson.haar S.model) := by
  change IsProbabilityMeasure S.D.haar
  infer_instance

theorem secondCountable : SecondCountableTopology S.model.Carrier :=
  (GaugeDatum.ExponentialNeighbourhood.isInducing_toSpace S.D).secondCountableTopology

theorem trace_eq (U V : S.D.G) : S.model.normalizedRealTrace (U⁻¹ * V) = ⟪S.D.toSpace U, S.D.toSpace V⟫ := by
  let : NeZero S.D.d := ⟨S.degree_pos.ne'⟩
  exact S.D.wilson_trace S.normalized S.casimir U V

theorem trace_continuous : Continuous S.model.normalizedRealTrace := by
  have e (g : S.D.G) : S.model.normalizedRealTrace g = ⟪S.D.toSpace 1, S.D.toSpace g⟫ := by
    simpa only [inv_one, one_mul] using S.trace_eq 1 g
  rw [funext e]; exact continuous_const.inner (GaugeDatum.ExponentialNeighbourhood.continuous_toSpace S.D)

/-- The plaquette energy uses the same metric as the link fit. -/
theorem energy_eq (U V : S.D.G) :
    1 - S.model.normalizedRealTrace (U⁻¹ * V) = ‖S.D.toSpace U - S.D.toSpace V‖ ^ 2 / 2 := by
  have unit (g : S.D.G) : ‖S.D.toSpace g‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, GaugeDatum.inner_def]
    have hu : (S.D.toMatrix (S.D.toSpace g))ᴴ * S.D.toMatrix (S.D.toSpace g) = 1 := g.val.property.1
    rw [hu, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re, ← S.normalized, inv_mul_cancel₀ S.D.c_pos.ne']
  rw [S.trace_eq, norm_sub_sq_real, unit, unit]; ring

theorem trace_one : S.model.normalizedRealTrace 1 = 1 := by
  have h := S.energy_eq 1 1
  simp only [inv_one, one_mul, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at h
  exact (sub_eq_zero.mp h).symm

theorem trace_le_one (g : S.model.Carrier) : S.model.normalizedRealTrace g ≤ 1 := by
  have h (U : S.D.G) : 0 ≤ 1 - S.model.normalizedRealTrace U := by
    have e := S.energy_eq 1 U
    rw [inv_one, one_mul] at e; rw [e]
    positivity
  exact sub_nonneg.mp (h g)
