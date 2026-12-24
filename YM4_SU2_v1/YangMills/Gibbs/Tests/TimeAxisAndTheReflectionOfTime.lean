import YangMills.Gibbs.Fields.GaugeFieldsAndStates
open Set
noncomputable section
namespace YangMills.Construction.TimeAxis
open InfiniteLattice (AmbientSpace)
def timeIdx : Fin 4 := 3
def timeComponent (x : AmbientSpace) : ℝ := x timeIdx
def timeReflection (x : AmbientSpace) : AmbientSpace := ![x 0, x 1, x 2, -x 3]
def upperHalfSpace : Set AmbientSpace := {x | timeComponent x > 0}
def IsPurelySpatial (v : AmbientSpace) : Prop := timeComponent v = 0
end YangMills.Construction.TimeAxis
