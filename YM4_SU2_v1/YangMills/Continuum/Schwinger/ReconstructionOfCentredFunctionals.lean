import YangMills.Gibbs.Cone
import YangMills.Continuum.Schwinger.CentredFunctionalOnComplexTuples
noncomputable section
open Set
open scoped InnerProductSpace

namespace YangMills.Construction.EuclideanFunctionals
section
variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
def readClass (q : finCombIn upperHalf →ₗ[ℂ] 𝓗) (G : FreeSep) : 𝓗 :=
  open Classical in if hG : G ∈ finCombIn upperHalf then q ⟨G, hG⟩ else 0
def emptyComb : finCombIn upperHalf :=
  ⟨toFree [], toFree_mem_finCombIn (ReflectionPositivity.AxisMirror.Ambient.nil_mem_separatedWithin upperHalf)⟩
variable [CompleteSpace 𝓗]
variable (𝓗) in
structure OSReconstruction (S : ConnFamily) where
  cls : finCombIn upperHalf →ₗ[ℂ] 𝓗
  inner_cls : ∀ G B : finCombIn upperHalf, ⟪cls G, cls B⟫_ℂ = osForm S G.1 B.1
  denseRange_cls : DenseRange cls
  op : DirectSpectrum.Z → 𝓗 →L[ℂ] 𝓗
  transl_cls : ∀ v : R4, 0 ≤ v 3 → ∀ G : finCombIn upperHalf,
    op (SpectralPoint.ofRealPoint v) (cls G) = readClass cls ((EuclidMotion.transl v).actFree G.1)
def OSReconstruction.vac {S : ConnFamily} (T : OSReconstruction 𝓗 S) : 𝓗 := T.cls emptyComb
end

open YangMills.Construction.ReflectionPositivity.AxisMirror
open scoped ComplexOrder
namespace MomentSymmetry
def MotionInvariant (S : ConnFamily) : Prop := ∀ A : FreeSep,
    (∀ v : R4, centeredFnFree S ((EuclidMotion.transl v).actFree A) = centeredFnFree S A) ∧
    ∀ w ∈ hyperoctahedral, centeredFnFree S (w.actFree A) = centeredFnFree S A
end MomentSymmetry
structure EuclidFunctionalWithRecon (s : SharpScale) (S : ConnFamily) where
  symm : CenteredSymmetric S
  invariant : MomentSymmetry.MotionInvariant S
  clusterConst : ℕ → ℝ → ℝ → ℝ
  cluster : HasClusterBounds S s clusterConst
  space : Type
  [normedAddCommGroup : NormedAddCommGroup space] [innerProductSpace : InnerProductSpace ℂ space]
  [completeSpace : CompleteSpace space]
  recon : OSReconstruction space S
attribute [instance] EuclidFunctionalWithRecon.normedAddCommGroup
  EuclidFunctionalWithRecon.innerProductSpace
  EuclidFunctionalWithRecon.completeSpace
end YangMills.Construction.EuclideanFunctionals

namespace YangMills.Construction.EuclideanFunctionals
namespace EuclidFunctionalWithRecon
variable {c : SharpScale} {S : ConnFamily} (σ : EuclidFunctionalWithRecon c S)
def coneOp (z : DirectSpectrum.Z) : σ.space →L[ℂ] σ.space := σ.recon.op z
def ConeCondition : Prop := DirectSpectrum.Cone σ.coneOp
end EuclidFunctionalWithRecon

def singleComponent (f : R4 → ℂ) : FreeSep := complexTuple fun _ : Fin 1 => f
def pullDown (t : ℝ) (F : FreeSep) : FreeSep := (EuclidMotion.transl ((-t) • timeVec)).actFree F
def insertion (S : ConnFamily) (F : FreeSep) (f : R4 → ℂ) (G : FreeSep) : ℂ :=
  centeredFnFree S (freeMul3 (flipConj F) (singleComponent f) G)
variable {s : SharpScale} {S : ConnFamily} (σ : EuclidFunctionalWithRecon s S)
def reconClass (F : FreeSep) : σ.space := readClass σ.recon.cls F
def heightNorm (t : ℝ) (F : FreeSep) : ℝ := ‖reconClass σ (pullDown t F)‖
end YangMills.Construction.EuclideanFunctionals
