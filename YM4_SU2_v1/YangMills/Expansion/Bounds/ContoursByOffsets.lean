import YangMills.Polymers.Contours.BlocksOnATorus
namespace YangMills.Construction.ContourMeans
theorem blockCentreSite_add {n L : ℕ} [NeZero n] [NeZero L] (Y : TorusFields.TorusSite n) (v : Fin 4 → ℤ) :
    TorusBlocks.blockCentreSite L (Y + TorusFields.siteOfInt v) = TorusBlocks.blockCentreSite L Y +
    TorusFields.siteOfInt fun i => (L : ℤ) * v i := CongruentBoxes.blockCentre_add (n := n) (L := L) Y v
end YangMills.Construction.ContourMeans
