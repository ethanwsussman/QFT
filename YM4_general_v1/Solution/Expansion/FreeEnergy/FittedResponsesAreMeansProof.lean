import Solution.Response.Contours.CountsOnATorus  import Solution.Flow.Towers.TheLowerWindowLiesInTheHullProof  set_option autoImplicit false
noncomputable section  open MeasureTheory  namespace YangMills.Construction.FreeEnergies  open TorusFields TorusLumps WeightedResponses  variable {ℓ : StepParameters}
def bondSourceCoeff (ℓ : StepParameters) (al : ℝ) (s : ℕ) {n : ℕ} [NeZero n] (h : PlaquetteWeight (fineSide ℓ.side (s + 1) n)) (c : TorusBond n) : ℝ := ℓ.coupling / 2 * al * (blockMean ℓ.side (s + 1) n c.1 h + blockMean ℓ.side (s + 1) n (c.1 + unitStep n c.2) h)
