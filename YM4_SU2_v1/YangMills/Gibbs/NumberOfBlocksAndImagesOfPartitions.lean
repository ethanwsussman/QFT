import YangMills.Gibbs.Reflection.IsometriesCentringTuplesAndTheTwoFunctionals
namespace YangMills.Construction.SetPartition
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
def blockCount {S : Finset α} (π : Partitions S) : ℕ := π.parts.card
end YangMills.Construction.SetPartition
