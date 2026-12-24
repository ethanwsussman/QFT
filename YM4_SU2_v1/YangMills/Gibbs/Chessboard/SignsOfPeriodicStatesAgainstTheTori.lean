import YangMills.Gibbs.Chessboard.GridsCellsAndCopies
import YangMills.Gibbs.Fields.SupportsAndWilsonKernels
open Set MeasureTheory
noncomputable section
namespace YangMills.Construction.ChessboardTori
open InfiniteLattice (AmbientSpace)
namespace ReflectionGrid
variable {D : ChessboardSetup} (g : ReflectionGrid D)
def fundamentalBlock : Set AmbientSpace := g.block 0
theorem fundamentalBlock_mem_blocks : g.fundamentalBlock ∈ g.blocks := ⟨0, rfl⟩
def fundamentalBlockInterior : Set AmbientSpace := interior g.fundamentalBlock
end ReflectionGrid
end YangMills.Construction.ChessboardTori
end
