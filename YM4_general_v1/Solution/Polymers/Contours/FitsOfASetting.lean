import Solution.Polymers.Defects.SitesOfBlocksAndCells  import Solution.Polymers.Contours.ShareOfAChainSplitsProof  set_option autoImplicit false
namespace YangMills.Construction  namespace FreeBonds
-- Sum
end FreeBonds  end YangMills.Construction  namespace YangMills.Construction.SettingFits  open YangMills.Construction YangMills.Construction.BlockAverages YangMills.Construction.TopLevelSites YangMills.Construction.TorusFields YangMills.Construction.TorusLumps  section Boxes  variable {F : BlockFrame}
theorem readAtLevel_gaugeTransform {j m : ℕ} [NeZero m] (hp : ∀ i, F.period j i = m) (g : TorusSite m → UnitQuaternion) (W : TorusField m) : readAtLevel F j (TorusFields.gaugeTransform g W) = BlockAverages.gaugeTransform (fun y => g (toTorusSite m y)) (readAtLevel F j W) := funext fun y => funext fun i => by
  show g (toTorusSite m y) * W (toTorusSite m y) i * (g (toTorusSite m y + TorusFields.unitStep m i))⁻¹ = g (toTorusSite m y) * W (toTorusSite m y) i * (g (toTorusSite m (y + BlockAverages.unitStep j i)))⁻¹
  rw [FrameTorusAction.toTorusSite_add hp, FrameTorusAction.toTorusSite_unitStep hp]
-- Translating the two-block locality principle to torus fields also allows
-- the two sets of lumps and their base choices to differ outside the blocks.
