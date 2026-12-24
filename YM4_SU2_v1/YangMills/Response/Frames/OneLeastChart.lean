import YangMills.Polymers.Frames.MirrorTorusAndFrames
import YangMills.Polymers.Frames.ExpansionOfAFamilyOnTori
namespace YangMills.Construction.ColdStepAtMirrorFrames
noncomputable section
open YangMills.Construction.BlockAverages
def blockDist (F : BlockFrame) (y z : F.Cell) : ℝ := cellSupDist y z
def bondBlock (F : BlockFrame) (b : FrameChordBond F) : F.Cell := enclosingCell b.1.1
end

open YangMills.Construction.BlockAverages
def SiteTranslationByCell : Prop := ∀ (F : BlockFrame) (h : F.Cell) (x : F.Site F.depth), Odd F.blockSide →
    (∀ i, 2 ≤ F.extent i) → enclosingCell (x + cellCentre F.depth h) = enclosingCell x + h ∧
    cellOffset (x + cellCentre F.depth h) = cellOffset x
def MinimizingChartTranslation : Prop := ∀ (F : BlockFrame) (a ρ : ℝ) (V : F.GaugeField F.top)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (h : F.Cell), Odd F.blockSide →
    (∀ i, 2 ≤ F.extent i) → IsMinimizingChart a (finiteCells F) V ρ w →
    IsMinimizingChart a (finiteCells F) (translateField h V) ρ fun x i => w (x - cellCentre F.depth h) i
def TranslationOfMinimizingChart : Prop := SiteTranslationByCell ∧ MinimizingChartTranslation

def ReflectedFieldSmallCurvature : Prop := ∀ (F : BlockFrame) (m : ℕ) (y : F.Cell)
    (V : F.GaugeField F.top) (s : ℝ), 0 < m → IsSmallCurvature s V → IsSmallCurvature s (reflectedField m y V)
end YangMills.Construction.ColdStepAtMirrorFrames
