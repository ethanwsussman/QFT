import YangMills.Gibbs.Fields.BondsAndCutPlaquettesAtAMirror
open scoped Matrix
namespace YangMills.Construction.InfiniteLattice.BoxQuotient
open PeriodicLattice (coordVec)
theorem coordVec_dotProduct (μ : Fin 4) (v : AmbientSpace) : coordVec μ ⬝ᵥ v = v μ := by simp [coordVec]
end YangMills.Construction.InfiniteLattice.BoxQuotient
