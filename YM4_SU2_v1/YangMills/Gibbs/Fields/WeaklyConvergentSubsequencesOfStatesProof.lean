import YangMills.Gibbs.Fields.PositiveLinkVariables
open Filter MeasureTheory
namespace YangMills.Construction.InfiniteLattice.PeriodicExtensions
theorem tendsto_pnatNatPred_atTop : Tendsto PNat.natPred (atTop : Filter ℕ+) atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨b.succPNat, fun c hc => by
    simpa using PNat.natPred_le_natPred.2 hc⟩
end YangMills.Construction.InfiniteLattice.PeriodicExtensions
