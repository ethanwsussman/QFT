import YangMills.Lattice.Coordinates.HolomorphyAndPowerSeries
import YangMills.Continuum.Schwinger.PlateVectorsAndInsertionBounds
import YangMills.Lattice.GaugeGroup.ExponentialChartsOfPowersOfG
import YangMills.Continuum.Symmetry.PencilsOfThePlane
open YangMills.Construction.Matrices.GroupLieProduct.Subspaces.AnalyticCalculus (scalarEquiv)
open MeasureTheory Filter
noncomputable section
namespace YangMills.Construction
namespace EuclideanFunctionals
structure PlaneDataWithAperture (m : SharpScale) (S : ConnFamily) where
  base : PlaneStandingData m S
  angle : RealPlane.openingAngles
end EuclideanFunctionals
namespace ForwardTube
def pairTupleLinearEquiv (p : ℕ) : (Fin p → ℂ × ℂ) ≃ₗ[ℂ] Coordinates.ComplexCoordinates (p * 2) :=
  (LinearEquiv.piCongrRight fun _ => (LinearEquiv.finTwoArrow ℂ ℂ).symm).trans
    ((LinearEquiv.curry ℂ ℂ (Fin p) (Fin 2)).symm.trans (LinearEquiv.funCongrLeft ℂ ℂ finProdFinEquiv.symm))
def pairTupleEquiv (p : ℕ) := (pairTupleLinearEquiv p).toEquiv
def pairTupleCLE (p : ℕ) := (pairTupleLinearEquiv p).toContinuousLinearEquiv
def HolomorphicOnTuples {p : ℕ} (U : Set (Fin p → ℂ × ℂ)) (g : (Fin p → ℂ × ℂ) → ℂ) : Prop :=
  Coordinates.ComplexCoordinates.IsHolomorphicVia (pairTupleEquiv p) scalarEquiv U g
theorem holomorphicOnTuples_iff_differentiableOn {p : ℕ} {U : Set (Fin p → ℂ × ℂ)}
    {g : (Fin p → ℂ × ℂ) → ℂ} : HolomorphicOnTuples U g ↔ IsOpen U ∧ DifferentiableOn ℂ g U :=
  Coordinates.ComplexCoordinates.HolomorphicDifferentiable.holomorphicVia_linearEquiv_iff
    (pairTupleCLE p) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
theorem HolomorphicOnTuples.of_locally {p : ℕ} {O : Set (Fin p → ℂ × ℂ)} {f : (Fin p → ℂ × ℂ) → ℂ} (hO : IsOpen O)
    (h : ∀ a ∈ O, ∃ (U : Set (Fin p → ℂ × ℂ)) (g : (Fin p → ℂ × ℂ) → ℂ), a ∈ U ∧
      HolomorphicOnTuples U g ∧ ∀ z ∈ U, f z = g z) : HolomorphicOnTuples O f :=
  holomorphicOnTuples_iff_differentiableOn.2 ⟨hO, fun a ha => by
    obtain ⟨U, g, haU, hg, hfg⟩ := h a ha
    obtain ⟨hU, hd⟩ := holomorphicOnTuples_iff_differentiableOn.1 hg; have hnear := hU.mem_nhds haU
    exact ((hd a haU).differentiableAt hnear |>.congr_of_eventuallyEq
      (by filter_upwards [hnear] with z hz using hfg z hz)).differentiableWithinAt⟩
theorem HolomorphicOnTuples.sub {p : ℕ} {O : Set (Fin p → ℂ × ℂ)} {f g : (Fin p → ℂ × ℂ) → ℂ}
    (hf : HolomorphicOnTuples O f) (hg : HolomorphicOnTuples O g) : HolomorphicOnTuples O fun z => f z - g z := by
  obtain ⟨hO, hf'⟩ := holomorphicOnTuples_iff_differentiableOn.1 hf
  exact holomorphicOnTuples_iff_differentiableOn.2 ⟨hO, hf'.sub (holomorphicOnTuples_iff_differentiableOn.1 hg).2⟩
theorem HolomorphicOnTuples.comp {p q : ℕ} {D : Set (Fin p → ℂ × ℂ)} {T : Set (Fin q → ℂ × ℂ)} {K : (Fin q → ℂ × ℂ) →
    ℂ} (hK : HolomorphicOnTuples T K) (hD : IsOpen D) {F : (Fin p → ℂ × ℂ) → Fin q → ℂ × ℂ} (hF : Differentiable ℂ F)
    (hmaps : Set.MapsTo F D T) : HolomorphicOnTuples D fun w => K (F w) := holomorphicOnTuples_iff_differentiableOn.2
    ⟨hD, (holomorphicOnTuples_iff_differentiableOn.1 hK).2.comp hF.differentiableOn hmaps⟩
theorem HolomorphicOnTuples.comp_linearMap {p q : ℕ} {T : Set (Fin q → ℂ × ℂ)}
    {K : (Fin q → ℂ × ℂ) → ℂ} (hK : HolomorphicOnTuples T K)
    (L : (Fin p → ℂ × ℂ) →ₗ[ℂ] (Fin q → ℂ × ℂ)) : HolomorphicOnTuples (L ⁻¹' T) (K ∘ L) :=
  let hL := L.toContinuousLinearMap.differentiable
  hK.comp ((holomorphicOnTuples_iff_differentiableOn.1 hK).1.preimage hL.continuous)
    hL (fun _ hz => hz)
def realLocus {p : ℕ} (K : Set (Fin p → ℂ × ℂ)) : Set (Fin p → ℂ × ℂ) :=
  {w | w ∈ K ∧ ∃ z : Fin p → RealPlane, ∀ k, w k = embedPlane (z k)}
end ForwardTube
namespace RealPlane
def profileIntegrand {n : ℕ} (a : Fin n → RealPlane → ℂ) (F : (Fin n → RealPlane) → ℂ) : (Fin n → RealPlane) → ℂ :=
  (Set.univ.pi fun k => tsupport (a k)).indicator fun z => (∏ k, a k (z k)) * F z
def profileIntegral {n : ℕ} (a : Fin n → RealPlane → ℂ) (F : (Fin n → RealPlane) → ℂ) : ℂ := ∫ z, profileIntegrand a F z
end RealPlane
end YangMills.Construction
end
