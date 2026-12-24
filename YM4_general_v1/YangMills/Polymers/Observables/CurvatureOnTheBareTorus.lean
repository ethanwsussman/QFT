import YangMills.Lattice.Coordinates.WilsonGibbsMeasure  import YangMills.Polymers.Observables.ExpansionOfTheResponse
open MeasureTheory  namespace YangMills.Construction.WeightedResponses  variable {m : ℕ}
noncomputable def SupportsSeparated (L t : ℕ) (d : ℝ) (h h' : PlaquetteWeight m) : Prop := ∀ p p' : OrientedPlaquette m, h p.1 ≠ 0 → h' p'.1 ≠ 0 → d ≤ barycentreDist L t p.1 p'.1
