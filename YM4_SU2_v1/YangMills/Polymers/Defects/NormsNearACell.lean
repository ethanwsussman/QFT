import YangMills.Polymers.Chains.SeminormsOfCoordinates
namespace YangMills.Construction.LocalNorms
open YangMills.Construction.BlockAverages YangMills.Construction.CellTerms
variable {F : BlockFrame}
theorem unweightedLocalNorm_parts_le (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) (z : F.Cell) :
    ∑ b ∈ bondsOver S (cellBall S z 3) 0, ‖U.fine b.1 b.2‖ ^ 4 ≤ unweightedLocalNorm S R U z ^ 4 ∧
    ∑ p ∈ plaquettesOver S (cellBall S z 3) 0, ‖linearizedCurl (R 0) U.fine p‖ ^ 2 ≤ unweightedLocalNorm S R U z ^ 2 ∧
    ∑ j ∈ Finset.range (F.top - 1), ∑ c ∈ bondsOver S (cellBall S z 3) (j + 1), ‖U.coarse j c.1 c.2‖ ^ 2 ≤
      unweightedLocalNorm S R U z ^ 2 := by
  have hsq : unweightedLocalNorm S R U z ^ 2 = localNormSq S (cellBall S z 3) R U fun _ _ => 1 := by
    exact Real.sq_sqrt (CoordinateSeminorms.localNormSq_nonneg _ _ _ _ _)
  rw [show unweightedLocalNorm S R U z ^ 4 = (unweightedLocalNorm S R U z ^ 2) ^ 2 by ring, hsq]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_mul] using ChartNorms.sum_pow_four_le_localNormSq_sq S (cellBall S z 3) R U (fun _ _ => 1)
  · simpa only [one_mul] using ChartNorms.sum_curl_sq_le_localNormSq S (cellBall S z 3) R U (fun _ _ => 1)
  · simpa only [one_mul] using ChartNorms.sum_coarse_sq_le_localNormSq S (cellBall S z 3) R U (fun _ _ => 1)
end YangMills.Construction.LocalNorms
