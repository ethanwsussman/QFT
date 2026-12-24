import YangMills.Polymers.Chains.WeightChains  import YangMills.Response.Observables.MaxwellFormOfTheChain
namespace YangMills.Construction  open TorusFields TorusLumps  namespace TwoLevelMixtures  variable {n : ℕ}
noncomputable def bondSiteDist (L : ℕ) (b : TorusBond (n * L)) (Y : TorusSite n) : ℕ := supDist (parentBlock L b.1) Y
