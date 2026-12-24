import YangMills.Lattice.StandingParameters
noncomputable section
namespace YangMills.Construction.OneLoop
def pauliX : Matrices.ComplexMatrix2 := !![0, 1; 1, 0]
def pauliY : Matrices.ComplexMatrix2 := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Matrices.ComplexMatrix2 := !![1, 0; 0, -1]
end YangMills.Construction.OneLoop
end
