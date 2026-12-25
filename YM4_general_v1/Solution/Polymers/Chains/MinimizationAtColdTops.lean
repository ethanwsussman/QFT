import Solution.Polymers.Chains.SecondVariationOfTheWilsonActionProof  import Solution.Polymers.Chains.OneLeastFieldOfAColdTopProof  set_option autoImplicit false
open scoped Quaternion Topology Classical  variable {F : YangMills.Construction.BlockAverages.BlockFrame}  namespace YangMills.Construction.BlockAverages.ColdInduction
lemma regular1024 {F : BlockFrame} {S : Finset F.Cell} {m : ℕ} (hm : 1024 ≤ m) (h : IsOrthantRegular S m) : IsOrthantRegular S 1024 := by intro z; obtain ⟨e,he,hr⟩ := h z; exact ⟨e,he,fun q hq hd k hk hk' => hr q hq (hd.trans hm) k hk (fun i => (hk' i).trans (by exact_mod_cast hm))⟩
end YangMills.Construction.BlockAverages.ColdInduction  namespace YangMills.Construction.BlockAverages  open ColdInduction  end YangMills.Construction.BlockAverages  namespace YangMills.Construction.BlockAverages.ColdInduction
-- The same safety margin controls lifting and comparison after deleting cells.
-- Use the restricted minimizer on the full set and the cut floor on each retained set.
