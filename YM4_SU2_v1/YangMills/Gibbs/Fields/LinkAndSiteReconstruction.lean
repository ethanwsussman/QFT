import YangMills.Foundations.LinearAlgebra.CommutingPairsOfAContractionAndAUnitary
import YangMills.Gibbs.Fields.ReflectionFormAndTranslations
noncomputable section
open MeasureTheory
open YangMills.Construction.OneLoopNotation YangMills.Construction.ComplexHilbert YangMills.Construction.ContractionUnitary
open scoped InnerProductSpace

namespace YangMills.Construction.LatticeConventions
namespace NormalHyperplane
open InfiniteLattice (GaugeField IsSymmetricUnder LatticePoint observableSupNorm shift)
variable {a : ℝ} {Q : NormalHyperplane}
def TransportsClassesBy (hQ : Q.IsLatticeMirror a) (ν : Measure (GaugeField a)) [IsProbabilityMeasure ν]
    (v : LatticePoint a) (B : BddOp (MirrorHilbertSpace hQ ν)) : Prop := ∀ F : upperObservables a Q,
    ∃ F' : upperObservables a Q, F'.1 = (shift v).actOn F.1 ∧ B (mirrorClass hQ ν F) = mirrorClass hQ ν F'
def stepOperator (hQ : Q.IsLatticeMirror a) (ν : Measure (GaugeField a)) [IsProbabilityMeasure ν]
    (h : LatticePoint a) : BddOp (MirrorHilbertSpace hQ ν) := Classical.epsilon (TransportsClassesBy hQ ν h)
def vectorUnitary (hQ : Q.IsLatticeMirror a) (ν : Measure (GaugeField a))
    [IsProbabilityMeasure ν] (w : LatticePoint a) : BddOp (MirrorHilbertSpace hQ ν) :=
  Classical.epsilon fun V : BddOp (MirrorHilbertSpace hQ ν) =>
    TransportsClassesBy hQ ν w V ∧ IsUnitaryMap (V : MirrorHilbertSpace hQ ν →ₗ[ℂ] MirrorHilbertSpace hQ ν)
def TransverseMatrixElements (hQ : Q.IsLatticeMirror a)
    (ν : Measure (GaugeField a)) [IsProbabilityMeasure ν] (h : LatticePoint a)
    {ι : Type} (w : ι → LatticePoint a) : Prop :=
  IsSymmetricOp (stepOperator hQ ν h) ∧ OpGE (stepOperator hQ ν h) 0 ∧
    OpLE (stepOperator hQ ν h) (idOp (MirrorHilbertSpace hQ ν)) ∧ (∀ i, IsUnitaryMap (vectorUnitary hQ ν (w i) :
      MirrorHilbertSpace hQ ν →ₗ[ℂ] MirrorHilbertSpace hQ ν)) ∧
    (∀ i, Commute (stepOperator hQ ν h) (vectorUnitary hQ ν (w i))) ∧
    (∀ i j, Commute (vectorUnitary hQ ν (w i)) (vectorUnitary hQ ν (w j))) ∧ DenseRange (mirrorClass hQ ν) ∧
    ∀ (F F' : upperObservables a Q) (i : ι) (n : ℕ) (y : ℤ), ⟪mirrorClass hQ ν F,
          (stepOperator hQ ν h ^ n * zpowOp (vectorUnitary hQ ν (w i)) y) (mirrorClass hQ ν F')⟫_ℂ =
        ∫ U, conjFun ((reflectSymmetry hQ).actOn F.1) U * (shift (n • h + y • w i)).actOn F'.1 U ∂ν
end NormalHyperplane
open NormalHyperplane
def MirrorReconstruction : Prop := ∀ (a : Spacing) (S S' : NormalHyperplane) (hS : S.IsLatticeMirror (a : ℝ))
    (hS' : S'.IsLatticeMirror (a : ℝ)) (h : InfiniteLattice.LatticePoint (a : ℝ)) {ι : Type}
    (w : ι → InfiniteLattice.LatticePoint (a : ℝ))
    (ν : Measure (InfiniteLattice.GaugeField (a : ℝ))) [IsProbabilityMeasure ν],
    S'.IsMidPlaneOf (a : ℝ) S (h : Point) → (∀ i, euclidDot S.normal (w i : Point) = 0) →
    InfiniteLattice.IsSymmetricUnder ν (InfiniteLattice.shift h) →
    (∀ i, InfiniteLattice.IsSymmetricUnder ν (InfiniteLattice.shift (w i))) →
    IsReflectionPositiveAcrossMirror hS ν → IsReflectionPositiveAcrossMirror hS' ν → TransverseMatrixElements hS ν h w
end YangMills.Construction.LatticeConventions

namespace YangMills.Construction.LatticeConventions.LinkFrame
open NormalHyperplane
open YangMills.Construction.InfiniteLattice (GaugeField IsShiftInvariant LatticeSymmetry
  localRegionObservables axisStep)
variable (a : Spacing) (μ : Direction)
section Objects
variable (ν : Measure (GaugeField (a : ℝ))) [IsProbabilityMeasure ν]
structure IsAdmissibleState : Prop where
  shiftInvariant : IsShiftInvariant ν
  reflectionPositive_axial : ∀ q : ℤ, IsReflectionPositiveAcrossMirror (axial_isLatticeMirror (a := (a : ℝ)) μ q) ν
theorem isReflectionPositiveAcrossMirror_congr {P P' : NormalHyperplane} (e : P = P')
    (hP : P.IsLatticeMirror (a : ℝ)) (hP' : P'.IsLatticeMirror (a : ℝ))
    (hpos : IsReflectionPositiveAcrossMirror hP ν) : IsReflectionPositiveAcrossMirror hP' ν := by
  subst e; exact hpos
end Objects
end YangMills.Construction.LatticeConventions.LinkFrame

namespace YangMills.Construction
open OneLoopNotation
namespace LatticeConventions
theorem euclidDot_basisVector_left (μ : Direction) (x : Point) :
    euclidDot (basisVector μ) x = x μ := by simp [euclidDot, basisVector, Pi.single_apply]
namespace SiteFrame
open NormalHyperplane
open InfiniteLattice (GaugeField LatticeSymmetry LatticePoint localRegionObservables axisStep)
variable (a : Spacing) (μ : Direction)
abbrev vertexPlane : NormalHyperplane := axial μ 0
abbrev midPlane : NormalHyperplane := axial μ ((a : ℝ) / 2)
theorem smul_basisVector_eq_axisStep (t : ℝ) (μ : Direction) : t • basisVector μ = (axisStep t μ : Point) := by
  rw [basisVector, ← Pi.single_smul, smul_eq_mul, mul_one]; rfl
theorem sitePicture_normalStep : (sitePicture a μ).normalStep = (axisStep (a : ℝ) μ : Point) :=
  smul_basisVector_eq_axisStep a μ
theorem vertexPlane_isLatticeMirror : (vertexPlane μ).IsLatticeMirror (a : ℝ) :=
  by simpa [vertexPlane] using axial_isLatticeMirror (a := (a : ℝ)) μ 0
def siteReflectionMap (x : Point) : Point := x - (2 * x μ) • basisVector μ
theorem siteReflectionMap_eq_reflect : siteReflectionMap μ = (vertexPlane μ).reflect := funext fun x => by
  have hn : euclidNorm (basisVector μ) ^ 2 = 1 := Eq.trans (euclidNorm_sq_eq_dotProduct _) (by simp [basisVector])
  simp [siteReflectionMap, NormalHyperplane.reflect, axial, euclidDot_basisVector_left, hn]
def siteReflection : LatticeSymmetry (a : ℝ) := reflectSymmetry (vertexPlane_isLatticeMirror a μ)
theorem siteReflection_toFun : (siteReflection a μ).toFun = siteReflectionMap μ := (siteReflectionMap_eq_reflect μ).symm
abbrev upperSpace : Submodule ℂ (GaugeField (a : ℝ) → ℂ) := upperObservables (a : ℝ) (vertexPlane μ)
theorem coe_upperSpace : (upperSpace a μ : Set (GaugeField (a : ℝ) → ℂ)) =
      localRegionObservables (a : ℝ) {x : Point | 0 ≤ x μ} := by
  have h : (vertexPlane μ).upperHalfSpace = {x : Point | 0 ≤ x μ} := by
    ext x; simp [vertexPlane, upperHalfSpace, axial, euclidDot_basisVector_left]
  change localRegionObservables (a : ℝ) (vertexPlane μ).upperHalfSpace = _; rw [h]
section Objects
variable (ν : Measure (GaugeField (a : ℝ))) [IsProbabilityMeasure ν]
def siteForm (F F' : upperSpace a μ) : ℂ := ∫ U, conjFun ((siteReflection a μ).actOn F.1) U * F'.1 U ∂ν
abbrev SiteHilbertSpace : Type := MirrorHilbertSpace (vertexPlane_isLatticeMirror a μ) ν
def siteClass (F : upperSpace a μ) : SiteHilbertSpace a μ ν := mirrorClass (vertexPlane_isLatticeMirror a μ) ν F
def transferOperator : BddOp (SiteHilbertSpace a μ ν) :=
  stepOperator (vertexPlane_isLatticeMirror a μ) ν (axisStep (a : ℝ) μ)
def transverseShift (κ : {l : Direction // l ≠ μ}) : BddOp (SiteHilbertSpace a μ ν) :=
  vectorUnitary (vertexPlane_isLatticeMirror a μ) ν (axisStep (a : ℝ) κ.1)
end Objects
end SiteFrame

open InfiniteLattice (GaugeField localRegionObservables)
namespace SiteFrame
variable (a : Spacing)
def timeReflection : InfiniteLattice.LatticeSymmetry (a : ℝ) := siteReflection a timeAxis
theorem timeReflection_toFun : (timeReflection a).toFun = siteReflectionMap timeAxis := siteReflection_toFun a timeAxis
end SiteFrame
end LatticeConventions
end YangMills.Construction

namespace YangMills.Construction
open OneLoopNotation ComplexHilbert ContractionUnitary
namespace LatticeConventions
open InfiniteLattice (GaugeField IsBoundedObservable axisStep shift)
def SiteFrame.TransferMatrixElements (a : Spacing) (μ : Direction)
    (ν : Measure (GaugeField (a : ℝ))) [IsProbabilityMeasure ν] : Prop :=
  IsSymmetricOp (transferOperator a μ ν) ∧ OpGE (transferOperator a μ ν) 0 ∧
  OpLE (transferOperator a μ ν) (idOp (SiteHilbertSpace a μ ν)) ∧ (∀ lam : {l : Direction // l ≠ μ},
    IsUnitaryMap (transverseShift a μ ν lam : SiteHilbertSpace a μ ν →ₗ[ℂ] SiteHilbertSpace a μ ν)) ∧
  (∀ lam : {l : Direction // l ≠ μ}, Commute (transferOperator a μ ν) (transverseShift a μ ν lam)) ∧
  (∀ lam lam' : {l : Direction // l ≠ μ}, Commute (transverseShift a μ ν lam) (transverseShift a μ ν lam')) ∧
  DenseRange (siteClass a μ ν) ∧ ∀ (F F' : upperSpace a μ) (lam : {l : Direction // l ≠ μ}) (n : ℕ) (y : ℤ),
    ⟪siteClass a μ ν F,
        (transferOperator a μ ν ^ n * zpowOp (transverseShift a μ ν lam) y) (siteClass a μ ν F')⟫_ℂ =
      ∫ U, conjFun ((siteReflection a μ).actOn F.1) U *
        (shift (n • axisStep (a : ℝ) μ + y • axisStep (a : ℝ) lam.1)).actOn F'.1 U ∂ν
def CoordinatePictureOperators : Prop := ∀ (a : Spacing) (μ : Direction) (ν : Measure (GaugeField (a : ℝ)))
    [IsProbabilityMeasure ν], LinkFrame.IsAdmissibleState a μ ν → SiteFrame.TransferMatrixElements a μ ν
end LatticeConventions
end YangMills.Construction

namespace YangMills.Construction.LatticeConventions.CoordinatePictures
open OneLoopNotation ComplexHilbert ContractionUnitary FormCompletion NormalHyperplane
open InfiniteLattice (GaugeField IsBoundedObservable IsShiftInvariant LatticePoint axisStep shift)
theorem coordinatePictureOperators_holds
    (hRec : MirrorReconstruction) (hRows : MirrorExpansions.Statement) : CoordinatePictureOperators := by
  intro a μ ν _ hst; have row := hRows a μ
  have hmid := row.isMidPlane; rw [SiteFrame.sitePicture_normalStep] at hmid
  refine hRec a _ _ (SiteFrame.vertexPlane_isLatticeMirror a μ) row.midPlane_isLatticeMirror
    (axisStep (a : ℝ) μ) (fun κ : {l : Direction // l ≠ μ} => axisStep (a : ℝ) κ.1)
    ν hmid ?_ (hst.shiftInvariant _) (fun _ => hst.shiftInvariant _)
    (LinkFrame.isReflectionPositiveAcrossMirror_congr a ν (congrArg (axial μ) (by simp))
      _ _ (hst.reflectionPositive_axial 0))
    (LinkFrame.isReflectionPositiveAcrossMirror_congr a ν (congrArg (axial μ) (by push_cast; ring))
      _ _ (hst.reflectionPositive_axial 1))
  intro κ; simpa only [← SiteFrame.smul_basisVector_eq_axisStep] using! row.euclidDot_step κ
end YangMills.Construction.LatticeConventions.CoordinatePictures
