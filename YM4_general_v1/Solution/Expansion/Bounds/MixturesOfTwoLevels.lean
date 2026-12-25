import Solution.Polymers.Chains.WeightChains  import Solution.Response.Observables.MaxwellFormOfTheChain  set_option autoImplicit false
namespace YangMills.Construction  open TorusFields TorusLumps  namespace TwoLevelMixtures  variable {n : ℕ}
noncomputable def bondSiteDist (L : ℕ) (b : TorusBond (n * L)) (Y : TorusSite n) : ℕ := supDist (parentBlock L b.1) Y
