import YangMills.Continuum.Tests.SeparationAndOpenHalfSpaces
import YangMills.Continuum.Tests.OpenConfigurationSpaces
noncomputable section
namespace YangMills.Construction.ConfigSpace
def shiftAct (w : Fin 4 → ℝ) {n : ℕ} (φ : Config n → ℂ) : Config n → ℂ := fun x => φ fun i => x i - w

def flatOffPosTimeAt (n : ℕ) : Set (Config n → ℂ) :=
  {φ | φ ∈ TestSpaces.schwartzSet n ∧ TestSpaces.VanishesToInfiniteOrderOff φ (TestSpaces.positiveTimeLocus n)}
end YangMills.Construction.ConfigSpace
end
