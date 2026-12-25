import Solution.Lattice.Coordinates.WilsonGibbsMeasure  import Solution.Polymers.Observables.ExpansionOfTheResponse  set_option autoImplicit false
open MeasureTheory  namespace YangMills.Construction.WeightedResponses  variable {m : ℕ}
noncomputable def SupportsSeparated (L t : ℕ) (d : ℝ) (h h' : PlaquetteWeight m) : Prop := ∀ p p' : OrientedPlaquette m, h p.1 ≠ 0 → h' p'.1 ≠ 0 → d ≤ barycentreDist L t p.1 p'.1
