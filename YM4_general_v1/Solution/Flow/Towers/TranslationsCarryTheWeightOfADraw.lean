import Solution.Polymers.Observables.ChainStatesAndDensities  set_option autoImplicit false
namespace YangMills.Construction.CellWindows  open TorusFields
noncomputable def translateBonds {m : ℕ} [NeZero m] (a : TorusSite m) (B : Finset (TorusBond m)) : Finset (TorusBond m) := open Classical in Finset.univ.filter fun c => (c.1 + a, c.2) ∈ B
