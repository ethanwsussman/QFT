import YangMills.Minimizers.Chains.UnitPartsOfQuaternions
open scoped Quaternion
noncomputable section
namespace YangMills.Construction.GroupMeans
open YangMills.Construction.BlockAverages
def quatAverage {ι : Type} (s : Finset ι) (f : ι → ℍ[ℝ]) : ℍ[ℝ] := (1 / (s.card : ℝ)) • ∑ i ∈ s, f i
def average {ι : Type} (s : Finset ι) (f : ι → ℝ) : ℝ := (1 / (s.card : ℝ)) * ∑ i ∈ s, f i
def meanDirection {ι : Type} (s : Finset ι) (g : ι → UnitQuaternion) : UnitQuaternion :=
  polarUnit (quatAverage s fun i => (g i : ℍ[ℝ]))
def variance {ι : Type} (s : Finset ι) (g : ι → UnitQuaternion) : ℝ :=
  average s fun i => ‖(g i : ℍ[ℝ]) - meanDirection s g‖ ^ 2
def pointwiseProd {ι : Type} (l : List (ι → UnitQuaternion)) (i : ι) : UnitQuaternion := (l.map fun g => g i).prod
def prodMeanDirections {ι : Type} (s : Finset ι) (l : List (ι → UnitQuaternion)) : UnitQuaternion :=
  (l.map (meanDirection s)).prod
end YangMills.Construction.GroupMeans
end

namespace YangMills.Construction.TurnedMeans
open BlockAverages GroupMeans
def OscillationAtMost {E : Type} (I : Finset E) (f : E → UnitQuaternion) (η : ℝ) : Prop :=
  ∀ e ∈ I, ∀ e' ∈ I, ‖(f e : ℍ[ℝ]) - f e'‖ ≤ η
end YangMills.Construction.TurnedMeans
