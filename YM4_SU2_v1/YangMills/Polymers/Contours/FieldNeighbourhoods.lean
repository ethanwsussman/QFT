import YangMills.Minimizers.FieldsOnATorus
import YangMills.Minimizers.Chains.UnitPartsOfQuaternions
open Filter
open scoped Topology Quaternion
namespace YangMills.Construction.TorusFields
open BlockAverages
variable {Site : Type*} [Finite Site]
theorem eventually_forall_bonds_of_mem_nhds_one {P : UnitQuaternion → Prop} (h : ∀ᶠ q in 𝓝 (1 : UnitQuaternion), P q) :
    ∀ᶠ W in 𝓝 (fun (_ : Site) (_ : Fin 4) => (1 : UnitQuaternion)), ∀ x i, P (W x i) := by
  refine eventually_all.2 fun x => eventually_all.2 fun i => ?_
  have hc : Continuous fun W : Site → Fin 4 → UnitQuaternion => W x i := (continuous_apply i).comp (continuous_apply x)
  exact hc.continuousAt.tendsto.eventually h
theorem eventually_bond_norm_sub_one_lt {ε : ℝ} (hε : 0 < ε) : ∀ᶠ W in 𝓝
    (fun (_ : Site) (_ : Fin 4) => (1 : UnitQuaternion)), ∀ x i, ‖((W x i : UnitQuaternion) : ℍ[ℝ]) - 1‖ < ε := by
  have hc : Continuous fun q : UnitQuaternion => ‖(q : ℍ[ℝ]) - 1‖ := (continuous_subtype_val.sub continuous_const).norm
  exact eventually_forall_bonds_of_mem_nhds_one (hc.continuousAt.eventually_lt continuousAt_const
      (show ‖((1 : UnitQuaternion) : ℍ[ℝ]) - 1‖ < ε by simpa using hε))
variable {n : ℕ}
theorem isCold_of_bond_norm_sub_one_lt {s : ℝ} {W : TorusField n}
    (h : ∀ x i, ‖((W x i : UnitQuaternion) : ℍ[ℝ]) - 1‖ < s / 4) : IsCold s W := by
  intro x μ ν _; unfold curvature holonomy
  have a1 := norm_coe_mul_sub_one_le (W x μ * W (x + TorusFields.unitStep n μ) ν * (W (x + TorusFields.unitStep n ν) μ)⁻¹) (W x ν)⁻¹
  have a2 := norm_coe_mul_sub_one_le (W x μ * W (x + TorusFields.unitStep n μ) ν) (W (x + TorusFields.unitStep n ν) μ)⁻¹
  have a3 := norm_coe_mul_sub_one_le (W x μ) (W (x + TorusFields.unitStep n μ) ν)
  rw [norm_coe_inv_sub_one] at a1 a2
  have b1 := h x μ; have b2 := h (x + TorusFields.unitStep n μ) ν
  linarith [h (x + TorusFields.unitStep n ν) μ, h x ν]
end YangMills.Construction.TorusFields
