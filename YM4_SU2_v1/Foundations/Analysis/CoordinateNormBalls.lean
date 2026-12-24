import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.OrderClosed

namespace YangMills

theorem isOpen_forall_real_lt {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) (r : ℝ) : IsOpen {x | ∀ i, f i x < r} := by
  rw [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun i => isOpen_lt (hf i) continuous_const

theorem isOpen_coordinateNorm_lt {ι E : Type*} [Finite ι] [SeminormedAddCommGroup E] (ρ : ℝ) :
    IsOpen {x : ι → E | ∀ i, ‖x i‖ < ρ} :=
  isOpen_forall_real_lt (fun i => (continuous_apply i).norm) ρ

theorem isOpen_scaled_coordinateNorm_lt {ι E : Type*} [Finite ι] [SeminormedAddCommGroup E]
    (l ρ : ℝ) : IsOpen {x : ι → E | ∀ i, l * ‖x i‖ < ρ} :=
  isOpen_forall_real_lt (fun i => continuous_const.mul (continuous_apply i).norm) ρ

end YangMills
