import YangMills.Continuum.Spectrum.ShiftedTubesInLightConeCoordinates
import YangMills.Continuum.Symmetry.OrderedTuplesOfFunctionsAndTheCosineOfAnAperture
noncomputable section
namespace YangMills.Construction
open RealPlane Filter Topology
namespace ForwardTube
def rotatedTubePow (θ : rightAngleMultiples) (q : ℕ) : Set (Fin q → ℂ × ℂ) := Set.univ.pi fun _ => rotatedForwardTube θ
def unrotate (θ : rightAngleMultiples) {q : ℕ} (v : Fin q → ℂ × ℂ) : Fin q → ℂ × ℂ :=
  fun i => complexBoost ((-(θ : ℝ) : ℝ) : ℂ) (v i)
def complexDifferences {q : ℕ} (z : Fin (q + 1) → ℂ × ℂ) : Fin q → ℂ × ℂ := fun i => z i.succ - z i.castSucc
theorem complexDifferences_embedPlaneTuple {q : ℕ} (x : Fin (q + 1) → RealPlane) :
    complexDifferences (embedPlaneTuple x) = embedPlaneTuple (successiveDifferences x) := funext fun i => by
  simp [complexDifferences, embedPlaneTuple, successiveDifferences, embedPlane, Fin.succ,
    Fin.castSucc, Fin.castAdd, Fin.castLE]
def orderedTube (k : rightAngleMultiples) {q : ℕ} (σ : Equiv.Perm (Fin (q + 1))) : Set (Fin (q + 1) → ℂ × ℂ) :=
  {z | ∀ i : Fin q, z (σ i.succ) - z (σ i.castSucc) ∈ rotatedForwardTube k}
def orderedTubeUnion (q : ℕ) : Set (Fin (q + 1) → ℂ × ℂ) :=
  ⋃ (k : rightAngleMultiples) (σ : Equiv.Perm (Fin (q + 1))), orderedTube k σ
def orderedRealTuples (q : ℕ) : Set (Fin (q + 1) → RealPlane) := embedPlaneTuple ⁻¹' orderedTubeUnion q
def addConstTuple {n : ℕ} (z : Fin n → ℂ × ℂ) (u : ℂ × ℂ) : Fin n → ℂ × ℂ := fun i => z i + u
def complexBoostTuple (z : ℂ) {q : ℕ} (v : Fin q → ℂ × ℂ) : Fin q → ℂ × ℂ := fun i => complexBoost z (v i)
def planeTupleDiffs {q : ℕ} (y : Fin (q + 1) → RealPlane) : Fin q → ℂ × ℂ := embedPlaneTuple (successiveDifferences y)
end ForwardTube
def RealPlane.translateTuple {n : ℕ} (y : Fin n → RealPlane) (u : RealPlane) : Fin n → RealPlane := fun i => y i + u

namespace EuclideanFunctionals
open ForwardTube
def centeredFnAtProducts (S : ConnFamily) {n : ℕ} (f : Fin n → RealPlane → ℂ) (ψ : Fin n → realLabels) : ℂ :=
  centeredFnFree S (complexTuple fun i => productFunction (f i) (ψ i))
def differenceIntegral {q : ℕ} (f : Fin (q + 1) → RealPlane → ℂ) (g : (Fin q → ℂ × ℂ) → ℂ) : ℂ :=
  profileIntegral f fun y => g (embedPlaneTuple (successiveDifferences y))
structure IsPlaneKernel (S : ConnFamily) {q : ℕ} (ψ : Fin (q + 1) → realLabels)
    (K : (Fin q → ℂ × ℂ) → ℂ) : Prop where
  holomorphic : HolomorphicOnTuples (forwardTubePow q) K
  integral_eq : ∀ f : Fin (q + 1) → RealPlane → ℂ, (∀ i, f i ∈ complexProfiles) →
    ForwardTube.ProfilesWithGap 0 f → centeredFnAtProducts S f ψ = differenceIntegral f K
def planeKernel (S : ConnFamily) {q : ℕ} (ψ : Fin (q + 1) → realLabels) : (Fin q → ℂ × ℂ) → ℂ :=
  Classical.epsilon (IsPlaneKernel S ψ)
namespace PlaneKernelProps
variable {m : SharpScale} {S : ConnFamily}
def RotatedFrameRep (S : ConnFamily) {q : ℕ} (ψ : Fin (q + 1) → realLabels) (θ : rightAngleMultiples) :
    Prop := HolomorphicOnTuples (rotatedTubePow θ q) (fun v => planeKernel S ψ (unrotate θ v)) ∧
    ∀ f : Fin (q + 1) → RealPlane → ℂ, (∀ i, f i ∈ complexProfiles) → FunsDirectionSeparated θ f →
    centeredFnAtProducts S f ψ = differenceIntegral f fun v => planeKernel S ψ (unrotate θ v)
structure Properties (d : PlaneDataWithAperture m S) {q : ℕ}
    (ψ : Fin (q + 1) → realLabels) : Prop where
  bound : ∀ v ∈ forwardTubePow q, ‖planeKernel S ψ v‖ ≤
    (∏ i, d.base.labelConst (ψ i)) * (tubeMargin v) ^ (-(d.base.expo * ((q + 1 : ℕ) : ℝ)))
  real : ∀ v ∈ realLocus (forwardTubePow q), (planeKernel S ψ v).im = 0
  tendsto : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ ρ : ℕ+ → RealPlane → ℝ, d.IsRadialMollifier ε ρ →
    ∀ v ∈ shiftedForwardTubePow q ε,
      Tendsto (fun j => d.mollifiedKernel ε ρ (fun i => (ψ i : RealPlane → ℝ)) j v)
        atTop (𝓝 (planeKernel S ψ v))
  frame : ∀ θ : rightAngleMultiples, RotatedFrameRep S ψ θ
def Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily) (d : PlaneDataWithAperture m S) (q : ℕ), 1 ≤ q →
    ∀ ψ : Fin (q + 1) → realLabels, Properties d ψ
end PlaneKernelProps

def orderedFrameKernel (F : ConnFamily) (k : rightAngleMultiples) {q : ℕ}
    (σ : Equiv.Perm (Fin (q + 1))) (z : Fin (q + 1) → ℂ × ℂ) (a : Fin (q + 1) → realLabels) : ℂ :=
  planeKernel F (permuteTuple σ a) (unrotate k (complexDifferences (permuteTuple σ z)))
def ExtendsOrderedKernels (S : ConnFamily) {q : ℕ} (φ : Fin (q + 1) → realLabels)
    (K : (Fin (q + 1) → ℂ × ℂ) → ℂ) : Prop :=
  ∀ (υ : rightAngleMultiples) (σ : Equiv.Perm (Fin (q + 1))), ∀ z ∈ orderedTube υ σ, K z = orderedFrameKernel S υ σ z φ
def unionKernel (S : ConnFamily) {q : ℕ} (φ : Fin (q + 1) → realLabels) : (Fin (q + 1) → ℂ × ℂ) → ℂ :=
  Classical.epsilon (ExtendsOrderedKernels S φ)
namespace UnionKernel
variable {q : ℕ}
def StableOpenSet (υ : rightAngleMultiples) (σ : Equiv.Perm (Fin (q + 1))) : Prop := IsOpen (orderedTube υ σ) ∧
    Convex ℝ (orderedTube υ σ) ∧ ∀ z ∈ orderedTube υ σ, (∀ u : ℂ × ℂ, addConstTuple z u ∈ orderedTube υ σ) ∧
    (∀ s : ℝ, imagBoostTuple s z ∈ orderedTube υ σ) ∧ embedPlaneTuple (tupleRe z) ∈ orderedTube υ σ
def IntegralRepresentation (S : ConnFamily) (υ : rightAngleMultiples) (σ : Equiv.Perm (Fin (q + 1)))
    (φ : Fin (q + 1) → realLabels) : Prop := ∀ f : Fin (q + 1) → RealPlane → ℂ, (∀ i, f i ∈ complexProfiles) →
    (∀ y : Fin (q + 1) → RealPlane, (∀ i, y i ∈ tsupport (f i)) → embedPlaneTuple y ∈ orderedTube υ σ) →
    (∀ i, f i ≠ 0) → (Pairwise fun i j => Disjoint (tsupport (f i)) (tsupport (f j))) ∧
    centeredFnAtProducts S f φ = profileIntegral f fun y => orderedFrameKernel S υ σ (embedPlaneTuple y) φ
def HolomorphicExtension (S : ConnFamily) (φ : Fin (q + 1) → realLabels) : Prop := ExtendsOrderedKernels S φ
    (unionKernel S φ) ∧ IsOpen (orderedTubeUnion q) ∧ HolomorphicOnTuples (orderedTubeUnion q) (unionKernel S φ)
def Invariance (S : ConnFamily) (σ : Equiv.Perm (Fin (q + 1))) (φ : Fin (q + 1) → realLabels) : Prop := ∀ z ∈
    orderedTubeUnion q, (∀ s : ℝ, imagBoostTuple s z ∈ orderedTubeUnion q) ∧ unionKernel S (permuteTuple σ φ)
    (permuteTuple σ z) = unionKernel S φ z ∧ ∀ u : ℂ × ℂ, unionKernel S φ (addConstTuple z u) = unionKernel S φ z
def Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily) (d : PlaneDataWithAperture m S) (q : ℕ), 1 ≤ q →
    ∀ (φ : Fin (q + 1) → realLabels) (υ : rightAngleMultiples) (σ : Equiv.Perm (Fin (q + 1))),
      StableOpenSet υ σ ∧ IntegralRepresentation S υ σ φ ∧ HolomorphicExtension S φ ∧ Invariance S σ φ
end UnionKernel

open Complex (I)

def angleFunction (S : ConnFamily) (_ : openingAngles) {q : ℕ} (y : Fin (q + 1) → RealPlane)
    (φ : Fin (q + 1) → realLabels) (ζ : ℂ) : ℂ := unionKernel S φ (complexBoostTuple ζ (embedPlaneTuple y))
namespace AngleFunctionOnPencil
variable {m : SharpScale} {S : ConnFamily}
def GrowthBound (d : PlaneDataWithAperture m S) {q : ℕ} (hq : 1 ≤ q)
    (y : Fin (q + 1) → RealPlane) (φ : Fin (q + 1) → realLabels) : Prop :=
  ∀ t s : ℝ, ‖angleFunction S d.angle y φ ((t : ℂ) + I * (s : ℂ))‖ ≤ (∏ i, d.base.labelConst (φ i)) *
          (min 1 (openingAngleCos d.angle * minGapLength (Nat.succ_le_succ hq) y)) ^
            (-(d.base.expo * ((q + 1 : ℕ) : ℝ))) *
          Real.exp (d.base.expo * ((q + 1 : ℕ) : ℝ) * |s|)
def Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily) (d : PlaneDataWithAperture m S) (q : ℕ) (hq : 1 ≤ q),
    ∀ y ∈ pencilSet d.angle (q + 1), ∀ φ : Fin (q + 1) → realLabels, Differentiable ℂ
    (angleFunction S d.angle y φ) ∧ ((fun ζ : ℂ => angleFunction S d.angle y φ (ζ + ((Real.pi / 2 : ℝ) : ℂ))) =
    angleFunction S d.angle y φ ∧ ∀ t : ℝ, (angleFunction S d.angle y φ (t : ℂ)).im = 0) ∧ GrowthBound d hq y φ
end AngleFunctionOnPencil
def angleHarmonic (S : ConnFamily) (θ₀ : openingAngles) {q : ℕ} (y : Fin (q + 1) → RealPlane)
    (φ : Fin (q + 1) → realLabels) (ν : ℤ) : ℂ := ((2 / Real.pi : ℝ) : ℂ) *
    ∫ t : ℝ in (0 : ℝ)..(Real.pi / 2), angleFunction S θ₀ y φ (t : ℂ) * Complex.exp (-(4 * I * (ν : ℂ) * (t : ℂ)))
def harmonicFrequencies (S : ConnFamily) (θ : openingAngles) (q : ℕ) : Set ℕ :=
  {0} ∪ {k | ∃ ν : ℤ, ν.natAbs = k ∧ ∃ y ∈ pencilSet θ (q + 1),
    ∃ φ : Fin (q + 1) → realLabels, angleHarmonic S θ y φ ν ≠ 0}
def maxFrequency (S : ConnFamily) (θ : openingAngles) : ℕ → ℕ
  | 0 => 0
  | q + 1 => if 1 ≤ q then sSup (harmonicFrequencies S θ q) else 0
end EuclideanFunctionals
end YangMills.Construction
end
