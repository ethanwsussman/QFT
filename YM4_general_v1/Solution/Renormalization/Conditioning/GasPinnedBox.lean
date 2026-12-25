import Solution.Renormalization.Conditioning.SignedBox  import Solution.Renormalization.Conditioning.GasPinnedClosure
/-! Common coordinates for the free bonds in two different tori. A coordinate is specified by a displacement on the coarse torus, a position in its block, and a direction. -/  noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.RG.StepSetup.Pinned  open Construction TorusFields TorusLumps  open SignedCase (Index position)  open StepSettings (siteOffset)  open BlockPlaces ColdStepAtMirrorFrames GridBochner.Colours Classical
variable {S : SimpleModel} {R : StepSetup S} {n n' : ℕ} [NeZero n] [NeZero n'] {d : R.Defects n} {d' : R.Defects n'} {Y : TorusSite n} {Y' : TorusSite n'} {k t : ℕ}
local notation "L" => R.params.side
abbrev box (d : R.Defects n) (Y : TorusSite n) (k : ℕ) := SignedCase.freeBox R (free d) Y k
theorem mem_box {i : Index L} : i ∈ box d Y k ↔ OffsetInBox k i.1 ∧ position Y i ∈ free d := SignedCase.mem_freeBox
theorem box_card : (box d Y k).card ≤ ((2*k+1)^4 * L^4)*4 := SignedCase.freeBox_card
def separation (i j : free d) : ℝ := supDist (parentBlock L i.val.1) (parentBlock L j.val.1)
theorem separation_metric : IsPseudoMetricOnBonds (separation (d:=d)) := SignedCase.freeDistance_metric (W:=free d)
namespace Box
export SignedCase.Box (inside place injective aligned outside margin compare)
abbrev Coordinates (d : R.Defects n) := (free d → EuclideanSpace ℝ (Fin S.D.dim))
