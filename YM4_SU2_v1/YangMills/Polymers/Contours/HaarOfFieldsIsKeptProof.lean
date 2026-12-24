import YangMills.Polymers.Contours.StatesOfGivenShapes
import YangMills.Polymers.Contours.HaarOfFieldsIsKept
noncomputable section
open MeasureTheory Measure
namespace YangMills.Construction.FieldHaar
open BlockAverages TorusFields
instance haarUnit_isInvInvariant : IsInvInvariant haarUnit := by
  constructor
  suffices IsProbabilityMeasure haarUnit.inv from WeightedResponses.eq_haarUnit_of_isMulLeftInvariant haarUnit.inv
  · unfold Measure.inv; infer_instance
variable {n : ℕ} [NeZero n]
theorem measurePreserving_bondwise (σ : TorusBond n ≃ TorusBond n) (φ : TorusBond n → UnitQuaternion → UnitQuaternion)
    (hφ : ∀ b, MeasurePreserving (φ b) haarUnit haarUnit) : MeasurePreserving
    (fun (A : TorusField n) x i => φ (x, i) (A (σ (x, i)).1 (σ (x, i)).2)) (fieldHaar n) (fieldHaar n) := by
  have h := ClusterExpansionOfAStep.measurePreserving_uncurry_fieldHaar (n := n)
  have hmap := measurePreserving_pi (fun _ : TorusBond n => haarUnit) (fun _ => haarUnit) hφ
  exact h.symm.comp (hmap.comp ((ClusterExpansionOfAStep.measurePreserving_comp_equiv haarUnit σ).comp h))
theorem siteEquiv_apply (g : TorusIsometry) (x : TorusSite n) : g.siteEquiv x = g.mapSite x := rfl
def preimageBond (g : TorusIsometry) (b : TorusBond n) : TorusBond n :=
  ((g.siteEquiv (n := n)).symm (if g.axisSign b.2 = 1 then b.1 else b.1 + TorusFields.unitStep n b.2), g.axisPerm b.2)
def imageBond (g : TorusIsometry) (b : TorusBond n) : TorusBond n :=
  (if g.axisSign (g.axisPerm.symm b.2) = 1 then g.mapSite b.1
    else g.mapSite b.1 - TorusFields.unitStep n (g.axisPerm.symm b.2),
    g.axisPerm.symm b.2)
def bondEquiv (g : TorusIsometry) : TorusBond n ≃ TorusBond n where
  toFun := preimageBond g
  invFun := imageBond g
  left_inv := by
    rintro ⟨y, i⟩
    by_cases hs : g.axisSign i = 1 <;> simp [preimageBond, imageBond, hs, ← siteEquiv_apply g]
  right_inv := by
    rintro ⟨x, k⟩
    by_cases hs : g.axisSign (g.axisPerm.symm k) = 1 <;> simp [preimageBond, imageBond, hs, ← siteEquiv_apply g]
theorem haarInvariantUnderSymmetries_holds : HaarInvariantUnderSymmetries := by
  refine @fun n _ => ⟨fun g => ?_, fun g => ?_⟩
  · exact (measurePreserving_bondwise (n := n) (Equiv.refl _)
      (fun b u => g b.1 * u * (g (b.1 + TorusFields.unitStep n b.2))⁻¹)
      (fun b => ClusterExpansionOfAStep.measurePreserving_mul_mul _ _) :)
  · let φ : TorusBond n → UnitQuaternion → UnitQuaternion := fun b u => if g.axisSign b.2 = 1 then u else u⁻¹
    have hφ (b) : MeasurePreserving (φ b) haarUnit haarUnit := by
      by_cases hs : g.axisSign b.2 = 1
      · simp only [φ, hs, if_true]; exact MeasurePreserving.id _
      · simp only [φ, hs, if_false]; exact Measure.measurePreserving_inv haarUnit
    refine ⟨_, measurePreserving_bondwise (bondEquiv g) φ hφ, fun A x k => ?_⟩
    by_cases hs : g.axisSign (g.axisPerm.symm k) = 1 <;> simp [hs, φ, bondEquiv, preimageBond, ← siteEquiv_apply g]
end YangMills.Construction.FieldHaar
end
