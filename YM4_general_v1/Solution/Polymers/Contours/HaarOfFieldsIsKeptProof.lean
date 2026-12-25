import Solution.Polymers.Contours.StatesOfGivenShapes  set_option autoImplicit false
noncomputable section  open MeasureTheory Measure  namespace YangMills.Construction.FieldHaar  open BlockAverages TorusFields
instance haarUnit_isInvInvariant : IsInvInvariant haarUnit := by
  constructor
  suffices IsProbabilityMeasure haarUnit.inv from WeightedResponses.eq_haarUnit_of_isMulLeftInvariant haarUnit.inv
  · unfold Measure.inv; infer_instance
variable {n : ℕ} [NeZero n]
theorem siteEquiv_apply (g : TorusIsometry) (x : TorusSite n) : g.siteEquiv x = g.mapSite x := rfl
def preimageBond (g : TorusIsometry) (b : TorusBond n) : TorusBond n := ((g.siteEquiv (n := n)).symm (if g.axisSign b.2 = 1 then b.1 else b.1 + TorusFields.unitStep n b.2), g.axisPerm b.2)
def imageBond (g : TorusIsometry) (b : TorusBond n) : TorusBond n := (if g.axisSign (g.axisPerm.symm b.2) = 1 then g.mapSite b.1
    else g.mapSite b.1 - TorusFields.unitStep n (g.axisPerm.symm b.2), g.axisPerm.symm b.2)
def bondEquiv (g : TorusIsometry) : TorusBond n ≃ TorusBond n := by
  have h : Function.LeftInverse (imageBond (n := n) g) (preimageBond g) := by rintro ⟨y, i⟩; by_cases hs : g.axisSign i = 1 <;> simp [preimageBond, imageBond, hs, ← siteEquiv_apply g]
  exact ⟨preimageBond g, imageBond g, h, h.rightInverse_of_surjective (Finite.surjective_of_injective h.injective)⟩
