import YangMills.Polymers.Defects.CarriedSitesAndPaths
import YangMills.Polymers.Defects.CellsPutBackProof
open scoped Quaternion
namespace YangMills.Construction.LumpContours
open BlockAverages TorusFields LumpContours FrameTransfer
namespace CutActionLevels
variable {F F' : BlockFrame}
theorem cutChainEnergy_transfer {j : ℕ} (hL : F.blockSide = F'.blockSide)
    (hp : ∀ i, i ≤ j → ∀ k, F.period i k = F'.period i k) (a : ℝ) (X : Finset (F.Site j)) (U : F.FieldChain) :
    cutChainEnergy a j (transferSet F' j X) (fun i => transferField F' i (U i)) = cutChainEnergy a j X U := by
  have h0 := hp 0 (Nat.zero_le j); have hj := hp j le_rfl
  unfold cutChainEnergy; rw [cutBelow_transferSet hL h0 hj rfl, cutPlaquettes_transferSet h0, Finset.sum_image]
  · refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [LumpContours.plaquetteEnergy, plaquetteHolonomy_transfer h0]
    · apply congrArg (a * ·); refine Finset.sum_congr rfl fun i hi => ?_
      have h1 := hp (i + 1) (Finset.mem_range.1 hi : i + 1 ≤ j)
      have h2 := hp i (Finset.mem_range.mp hi).le
      rw [cutBelow_transferSet hL h1 hj rfl, cutBonds_transferSet h1,
        Finset.sum_image (transferBond_injective h1).injOn]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [FrameTorusAction.blockFit_transferField hL (fun k => (h2 k).symm) (fun k => (h1 k).symm)]
      simp only [transferBond, FrameTorusAction.transferSite_transferSite h1]
  · exact @fun p _ q _ e => Prod.ext (transferSite_injective h0 (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2
theorem cutEffectiveAction_transfer {j : ℕ} (hL : F.blockSide = F'.blockSide)
    (hp : ∀ i, i ≤ j → ∀ k, F.period i k = F'.period i k) (a : ℝ) (X : Finset (F.Site j)) (V : F.GaugeField j) :
    cutEffectiveAction a j (transferSet F' j X) (transferField F' j V) = cutEffectiveAction a j X V := by
  have hj := hp j le_rfl
  have hp' : ∀ i, i ≤ j → ∀ k, F'.period i k = F.period i k := fun i hi k => (hp i hi k).symm
  unfold cutEffectiveAction; apply congrArg sInf; ext r
  simp only [Set.mem_range, Subtype.exists]; constructor
  · rintro ⟨U', hU', rfl⟩; refine ⟨fun i => transferField F i (U' i), ?_, ?_⟩
    · simpa only [hU'] using transferField_transferField hj V
    · have := cutChainEnergy_transfer hL.symm hp' a (transferSet F' j X) U'
      rwa [transferSet_transferSet hj] at this
  · rintro ⟨U, hU, rfl⟩
    exact ⟨fun i => transferField F' i (U i), by simp only [hU], cutChainEnergy_transfer hL hp a X U⟩
theorem cutEffectiveAction_zero (a : ℝ) (X : Finset (F.Site 0)) (V : F.GaugeField 0) :
    cutEffectiveAction a 0 X V = ∑ p ∈ cutPlaquettes X, LumpContours.plaquetteEnergy V p := by
  obtain ⟨U, rfl, hmin⟩ := ChainEnergies.exists_minimizing_chain (a := a) 0 X V
  rw [← hmin]; simp [cutChainEnergy, cutBelow_self]
end CutActionLevels
open CutActionLevels in
theorem actionAtLevelIsCutAction : ActionAtLevelIsCutAction := by
  rintro a _ L _ hodd n _ ⟨L', t, side⟩ hFL hside
  obtain rfl : L' = L := hFL; obtain rfl : side = fun _ => n := funext hside
  have hT : (⟨L', t, fun _ => n⟩ : BlockFrame) = torusFrame L' t n := rfl; rw [hT]
  have htop {m : ℕ} [NeZero m] (k : ℕ) (X : Finset (TorusSite m)) (W : TorusField m) :
      cutEffectiveAction a (k + 1) (cellsOfSites (torusFrame L' k m) X)
          (readAtLevel (torusFrame L' k m) (k + 1) W) = actionAtLevel a L' (k + 1) X W := by
    have := CutAction.cutEffectiveAction_eq_minimalAction (F := torusFrame L' k m) a hodd
      (cellsOfSites (torusFrame L' k m) X)
      (j := (torusFrame L' k m).top) le_rfl (readAtLevel (torusFrame L' k m) (torusFrame L' k m).top W)
    rwa [BlockAverages.sitesOfCells_at_top] at this
  refine ⟨htop t, fun X W => ?_⟩
  · cases t with
    | zero =>
      have hm (k) : (torusFrame L' 0 n).period 0 k = n * L' := by
        simp [BlockFrame.period, torusFrame, BlockFrame.top]
      exact (cutEffectiveAction_zero (F := torusFrame L' 0 n) a (sitesOfTorus (torusFrame L' 0 n) 0 X)
        (readAtLevel (torusFrame L' 0 n) 0 W)).trans (sum_cutPlaquettes_holonomy hm X W (fun q => 1 - (q : ℍ[ℝ]).re))
    | succ t =>
      have hp (i) (hi : i ≤ t + 1) (k) :
          (torusFrame L' t (n * L')).period i k = (torusFrame L' (t + 1) n).period i k := by
        simp only [BlockFrame.period, torusFrame, BlockFrame.top]
        have : t + 1 + 1 - i = (t + 1 - i) + 1 := by omega
        rw [this, pow_succ]; ring
      have h := cutEffectiveAction_transfer (F := torusFrame L' t (n * L')) (F' := torusFrame L' (t + 1) n)
        (j := t + 1) rfl hp a (sitesOfTorus (torusFrame L' t (n * L')) (t + 1) X)
        (readAtLevel (torusFrame L' t (n * L')) (t + 1) W)
      rw [transferSet_sitesOfTorus (hp (t + 1) le_rfl), transferField_readAtLevel (hp (t + 1) le_rfl)] at h
      exact h.trans (htop t X W)
end YangMills.Construction.LumpContours
