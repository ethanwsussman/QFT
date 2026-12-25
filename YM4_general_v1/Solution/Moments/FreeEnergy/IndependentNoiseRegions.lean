import Solution.Polymers.Observables.CurvatureOnTheBareTorus  import Solution.Expansion.FreeEnergy.LocalHullOfAChain  set_option autoImplicit false
open scoped unitInterval Classical  namespace YangMills.Construction.ChainNoise  open TorusFields TorusLumps MeasureTheory
-- Independence
-- Paste two independent samples so that the first supplies one region
-- and the second supplies the other. The pasted sample has the same law.
-- Noise
theorem sitesInBlocks_mono {L n : ℕ} [NeZero L] [NeZero n] {c c' : Finset (TorusSite n)} (h : c ⊆ c') : sitesInBlocks L c ⊆ sitesInBlocks L c' := Finset.monotone_filter_right _ fun _ _ hx => h hx
