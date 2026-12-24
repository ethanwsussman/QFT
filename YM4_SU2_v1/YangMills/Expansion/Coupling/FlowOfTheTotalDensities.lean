import YangMills.Polymers.Observables.JointLawOfTheChain
import YangMills.Response.Coupling.CoefficientOfATotal
namespace YangMills.Construction.TotalDensityFlow
noncomputable def sideFilter (L : ℕ) : Filter ℕ := Filter.map (fun q : ℕ => 2 * L ^ q) Filter.atTop
end YangMills.Construction.TotalDensityFlow
