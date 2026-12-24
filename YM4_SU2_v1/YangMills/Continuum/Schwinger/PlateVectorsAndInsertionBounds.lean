import Mathlib
import YangMills.Continuum.Schwinger.ReconstructionOfCentredFunctionals
import YangMills.Continuum.Spectrum.TubeDomains
noncomputable section
open scoped InnerProductSpace

namespace YangMills.Construction.EuclideanFunctionals
def gapWidthRange : Set ℝ := Set.Ioc 0 1
end YangMills.Construction.EuclideanFunctionals

namespace YangMills.Construction
open RealPlane
namespace EuclideanFunctionals
variable {m : SharpScale} {S : ConnFamily} (σ : EuclidFunctionalWithRecon m S)
structure InsertionBoundHolds (p C c : ℝ) : Prop where
  nonneg_exponent : 0 ≤ p
  nonneg_constant : 0 ≤ C
  pos_fraction : 0 < c
  fraction_lt_eighth : c < 1 / 8
  le_bound : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ k ∈ C1c ℝ, supp k ⊆ {z | TorusMetric.euclidNormVec z ≤ c * η} →
    ∀ F ∈ finCombIn {y | η / 4 < y 3}, ∀ A ∈ finCombIn {y | η / 4 < y 3},
      ‖insertion S F (fun y => (k y : ℂ)) A‖ ≤
        C * η ^ (-p) * m.sharpNorm k * heightNorm σ (η / 4) F * heightNorm σ (η / 4) A
def planeStrip (c η : ℝ) : Set RealPlane := {y | |y 0| < c * η}
structure ProductBoundHolds (p : ℝ) (C : (RealPlane → ℝ) → ℝ) (c : ℝ) : Prop where
  pos_exponent : 0 < p
  nonneg_constant : ∀ φ ∈ realLabels, 0 ≤ C φ
  pos_fraction : 0 < c
  fraction_lt_quarter : c < 1 / 4
  le_bound : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ φ ∈ realLabels, ∀ α ∈ complexProfiles, tsupport α ⊆ planeStrip c η →
    ∀ F ∈ finCombIn {y | η / 4 < y 3}, ∀ A ∈ finCombIn {y | η / 4 < y 3},
      ‖insertion S F (productFunction α φ) A‖ ≤
        C φ * η ^ (-p) * profileL1Norm α * heightNorm σ (η / 4) F * heightNorm σ (η / 4) A
end EuclideanFunctionals
end YangMills.Construction

namespace YangMills.Construction.EuclideanFunctionals.ProductBoundFromInsertion
def Main : Prop := ∀ (m : SharpScale) (S : ConnFamily) (σ : EuclidFunctionalWithRecon m S) (p C c : ℝ),
    σ.ConeCondition → InsertionBoundHolds σ p C c → ∃ C' : (RealPlane → ℝ) → ℝ, ProductBoundHolds σ (p + 5) C' (1/64)
end YangMills.Construction.EuclideanFunctionals.ProductBoundFromInsertion

namespace YangMills.Construction
open RealPlane
namespace EuclideanFunctionals
def productBoundFractions : Set ℝ := Set.Ioo 0 (1 / 4)
variable {m : SharpScale} {S : ConnFamily} (σ : EuclidFunctionalWithRecon m S)
def ProductBoundWith {p c : ℝ} (_hp : 0 < p) (_hc : c ∈ productBoundFractions) (φ : RealPlane → ℝ) (C : ℝ) : Prop :=
  ∀ η ∈ gapWidthRange, ∀ α ∈ complexProfiles, tsupport α ⊆ planeStrip c η →
    ∀ F ∈ finCombIn {y | η / 4 < y 3}, ∀ A ∈ finCombIn {y | η / 4 < y 3},
      ‖insertion S F (productFunction α φ) A‖ ≤
        C * η ^ (-p) * profileL1Norm α * heightNorm σ (η / 4) F * heightNorm σ (η / 4) A
end EuclideanFunctionals
end YangMills.Construction

namespace YangMills.Construction
namespace ForwardTube
def translatedPower (A : Set (ℂ × ℂ)) (q : ℕ) (η : ℝ) : Set (Fin q → ℂ × ℂ) :=
  Set.univ.pi fun _ => (fun u => timeTranslate (η / 2) + u) '' A
def shiftedForwardTubePow (q : ℕ) (η : ℝ) : Set (Fin q → ℂ × ℂ) := translatedPower forwardTube q η
end ForwardTube
namespace EuclideanFunctionals
open Set
def SpectralPoint.planeEmbed (u : ℂ × ℂ) : Fin 4 → ℂ := ![u.2, 0, 0, u.1]
namespace EuclidFunctionalWithRecon
open SpectralPoint
variable {c : SharpScale} {S : ConnFamily} (σ : EuclidFunctionalWithRecon c S)
def wedgeIntegralOp (v : ℂ × ℂ) : σ.space →L[ℂ] σ.space := σ.coneOp (planeEmbed v)
end EuclidFunctionalWithRecon
namespace OneInsertionOperator
variable {m : SharpScale} {S : ConnFamily}
def liftComponent (c : ℝ) (h : R4 → ℂ) : R4 → ℂ := (EuclidMotion.transl (c • timeVec)).actFn h
def liftOnce (c : ℝ) (F : FreeSep) : FreeSep := (EuclidMotion.transl (c • timeVec)).actFree F
def liftTwice (c : ℝ) (A : FreeSep) : FreeSep := (EuclidMotion.transl ((2 * c) • timeVec)).actFree A
def prependComponent (c : ℝ) (h : R4 → ℂ) (A : FreeSep) : FreeSep :=
  freeMul (singleComponent (liftComponent c h)) (liftTwice c A)
def InsertionBounded (σ : EuclidFunctionalWithRecon m S) (c : ℝ) (h : R4 → ℂ) (b : ℝ) : Prop :=
  ∀ F ∈ finCombIn {x | c < x 3}, ∀ A ∈ finCombIn {x | c < x 3},
    ‖insertion S F h A‖ ≤ b * heightNorm σ c F * heightNorm σ c A
def ActsOnReconClasses (σ : EuclidFunctionalWithRecon m S) (c : ℝ) (h : R4 → ℂ) (B : σ.space →L[ℂ] σ.space) : Prop :=
  ∀ A ∈ finCombIn upperHalf, B (reconClass σ A) = reconClass σ (prependComponent c h A)
def insertionOp (σ : EuclidFunctionalWithRecon m S) (c : ℝ) (h : R4 → ℂ) : σ.space →L[ℂ] σ.space :=
  Classical.epsilon (ActsOnReconClasses σ c h)
def statement : Prop := ∀ (m : SharpScale) (S : ConnFamily) (σ : EuclidFunctionalWithRecon m S) (c : ℝ)
    (h : R4 → ℂ) (b : ℝ),
    0 < c → h ∈ C1c ℂ → supp h ⊆ {x | |x 3| < c} → 0 ≤ b →
    InsertionBounded σ c h b → ActsOnReconClasses σ c h (insertionOp σ c h) ∧ ‖insertionOp σ c h‖ ≤ b ∧
      ∀ F ∈ finCombIn {x | c < x 3}, ∀ A ∈ finCombIn {x | c < x 3},
        ⟪reconClass σ (pullDown c F), insertionOp σ c h (reconClass σ (pullDown c A))⟫_ℂ = insertion S F h A
end OneInsertionOperator

open RealPlane
def liftedProduct (η : ℝ) (α : RealPlane → ℂ) (φ : RealPlane → ℝ) : R4 → ℂ :=
  (EuclidMotion.transl ((η / 4) • timeVec)).actFn (productFunction α φ)
def liftedElement (η : ℝ) (A : FreeSep) : FreeSep := (EuclidMotion.transl ((η / 2) • timeVec)).actFree A
def productTimesLifted (η : ℝ) (α : RealPlane → ℂ) (φ : RealPlane → ℝ) (A : FreeSep) : FreeSep :=
  freeMul (singleComponent (liftedProduct η α φ)) (liftedElement η A)
def productOperator {m : SharpScale} {S : ConnFamily} (σ : EuclidFunctionalWithRecon m S) (φ : RealPlane → ℝ)
    (α : RealPlane → ℂ) (η : ℝ) : σ.space →L[ℂ] σ.space :=
  OneInsertionOperator.insertionOp σ (η / 4) (RealPlane.productFunction α φ)

open ForwardTube
namespace EuclidFunctionalWithRecon
variable {m : SharpScale} {S : ConnFamily} (σ : EuclidFunctionalWithRecon m S)
def alternatingVec : (n : ℕ) → (Fin n → ℂ × ℂ) → (Fin n → σ.space →L[ℂ] σ.space) → σ.space
  | 0, _, _ => σ.recon.vac
  | n + 1, w, B =>
    σ.wedgeIntegralOp (w 0) (B 0 (alternatingVec n (Fin.tail w) (Fin.tail B)))
def productOps {n : ℕ} (η : ℝ) (α : Fin n → RealPlane → ℂ)
    (φ : Fin n → RealPlane → ℝ) (a : Fin n) : σ.space →L[ℂ] σ.space := productOperator σ (φ a) (α a) η
def productArgs {n : ℕ} (η : ℝ) (x : Fin n → ℂ × ℂ) (a : Fin n) : ℂ × ℂ :=
  if h : (a : ℕ) = 0 then x a - timeTranslate (η / 4)
  else x a - x ⟨a - 1, by omega⟩ - timeTranslate (η / 2)
def productVec {n : ℕ} (η : ℝ) (α : Fin n → RealPlane → ℂ) (φ : Fin n → RealPlane → ℝ) (x : Fin n → ℂ × ℂ) : σ.space :=
  σ.alternatingVec n (productArgs η x) (σ.productOps η α φ)
def productKernel {q : ℕ} (η : ℝ) (α : Fin (q + 1) → RealPlane → ℂ)
    (φ : Fin (q + 1) → RealPlane → ℝ) (v : Fin q → ℂ × ℂ) : ℂ := ⟪σ.recon.vac, σ.productOps η α φ 0
    (σ.alternatingVec q (fun i => v i - timeTranslate (η / 2)) (Fin.tail (σ.productOps η α φ)))⟫_ℂ
end EuclidFunctionalWithRecon
def entryProduct {n : ℕ} (h : Fin n → R4 → ℂ) : FreeSep := complexTuple h
theorem entryProduct_zero (h : Fin 0 → R4 → ℂ) : entryProduct h = toFree [] := by
  simp [entryProduct, complexTuple_of_real h (by simp)]
end EuclideanFunctionals
end YangMills.Construction

namespace YangMills.Construction.EuclideanFunctionals
open RealPlane
structure PlaneStandingData (m : SharpScale) (S : ConnFamily) where
  frac : ℝ
  frac_mem : frac ∈ productBoundFractions
  sigma : EuclidFunctionalWithRecon m S
  cone : sigma.ConeCondition
  expo : ℝ
  expo_pos : 0 < expo
  labelConst : realLabels → ℝ
  boundWith_labelConst : ∀ φ : realLabels, ProductBoundWith sigma expo_pos frac_mem φ.1 (labelConst φ)
end YangMills.Construction.EuclideanFunctionals
