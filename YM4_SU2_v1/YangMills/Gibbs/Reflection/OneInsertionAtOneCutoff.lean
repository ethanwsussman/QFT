import YangMills.Gibbs.Reflection.PeriodicGibbsLimitStandingDefs
namespace YangMills.Construction
open InfiniteLattice (AmbientSpace)
namespace ReflectionsAndOneInsertion
noncomputable def complexSmeared (D : InsertionData) (h : AmbientSpace → ℝ) : D.GaugeField → ℂ :=
  fun U => ((InfiniteLattice.smearedEnergy h U : ℝ) : ℂ)
end ReflectionsAndOneInsertion
end YangMills.Construction
