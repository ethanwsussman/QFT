import YangMills.Gibbs.NumberOfBlocksAndImagesOfPartitions
namespace YangMills.Construction.SetPartition
def blockFactorialSum (q : ℕ) : ℕ := ∑ π : PartitionsFin q, (blockCount π - 1).factorial
end YangMills.Construction.SetPartition
