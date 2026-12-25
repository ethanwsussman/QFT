import Solution.Polymers.Defects.CostOnWholeCellsIsTheLeastAction  import Solution.Polymers.Observables.ExpansionOfTheResponse  import Solution.Polymers.Contours.CostsOfTwoSettings  set_option autoImplicit false
namespace YangMills.Construction.WeightedResponses  open MeasureTheory
theorem weightNorm_nonneg (L t : ℕ) {m : ℕ} (h : PlaquetteWeight m) : 0 ≤ weightNorm L t h := le_max_of_le_left (Real.iSup_nonneg fun _ => abs_nonneg _)
-- Constant-weight isometries suffice for the unweighted block term.
-- The induction never translates arbitrary weighted test functions.
