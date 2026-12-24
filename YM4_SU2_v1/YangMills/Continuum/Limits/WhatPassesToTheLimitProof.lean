import Mathlib
namespace YangMills.Construction.LimitSpaces.Ambient.LimitPassage
variable {q : ℕ}
theorem prod_comp_orderEmbOfFin (J : Finset (Fin q)) (g : Fin q → ℝ) :
    ∏ i, g (J.orderEmbOfFin rfl i) = ∏ l ∈ J, g l := by
  rw [← Finset.prod_coe_sort J g]; exact Fintype.prod_equiv (J.orderIsoOfFin rfl).toEquiv _ _ fun _ => rfl
end YangMills.Construction.LimitSpaces.Ambient.LimitPassage
