import YangMills.Gibbs.Fields.MirrorReconstructionConditions
import YangMills.Gibbs.Reflection.FrameOfFunctionalsOnSeparatedTuplesDefs
import YangMills.Gibbs.Reflection.RepresentativesLatticeApproximationsLimitsAndBoundedTriples
import YangMills.Gibbs.Geometry.LiftsAndInducedMaps
open Filter MeasureTheory Set Topology
open scoped ENNReal
noncomputable section
namespace YangMills.Construction.LimitConventions
open InfiniteLattice (RefinedGaugeField IsShiftInvariant AmbientSpace refinedSpacing)
open LatticeConventions (NormalHyperplane supNorm)
open SeparatedTuples (FormalSpan SepTuple spanIn basisVec supportedIn)
abbrev ApproxTriple (L : ℕ) : Type := ReflectionPositivity.ApproximatingSequences.LatticeApproximation L
instance isProbabilityMeasure_approxState {L : ℕ} (T : ApproxTriple L) (j : ℕ+) :
    IsProbabilityMeasure (T.state j) := T.isProbabilityMeasure_state j
namespace ApproxTriple
variable {L : ℕ} (T : ApproxTriple L)
def tupleRep (j : ℕ+) (X : SepTuple) : RefinedGaugeField L (T.cutoff j) → ℝ :=
  ReflectionPositivity.ApproximatingSequences.LatticeApproximation.latticeProduct T j X.1
def IsReflPos : Prop := ∀ j, IsShiftInvariant (T.state j) ∧ ∀ (Q : NormalHyperplane) (hQ : Q.IsLatticeMirror
    (refinedSpacing L (T.cutoff j))), NormalHyperplane.IsReflectionPositiveAcrossMirror hQ (T.state j)
def ConvergesTo (σ : SepTuple → ℝ) : Prop := ∀ X : SepTuple,
    Tendsto (fun j => ∫ U, T.tupleRep j X U ∂T.state j) atTop (𝓝 (σ X))
def spanRep (j : ℕ+) : FormalSpan →ₗ[ℂ] RefinedGaugeField L (T.cutoff j) → ℂ :=
  SeparatedTuples.linearExtend fun X U => (T.tupleRep j X U : ℂ)
end ApproxTriple
def supDist (x : AmbientSpace) (S : Set AmbientSpace) : ℝ≥0∞ := ⨅ y ∈ S, ENNReal.ofReal (supNorm (x - y))
abbrev SpaceVec : Type := Fin 3 → ℝ
def mkPoint (a : SpaceVec) (t : ℝ) : AmbientSpace := Fin.snoc (α := fun _ => ℝ) a t
def spacePart (x : AmbientSpace) : SpaceVec := fun i => x i.castSucc
theorem mkPoint_last (a : SpaceVec) (t : ℝ) : mkPoint a t (Fin.last 3) = t := Fin.snoc_last (α := fun _ => ℝ) t a
theorem mkPoint_castSucc (a : SpaceVec) (t : ℝ) (i : Fin 3) : mkPoint a t i.castSucc = a i :=
  Fin.snoc_castSucc (α := fun _ => ℝ) t a i
@[simp] theorem spacePart_mkPoint (a : SpaceVec) (t : ℝ) : spacePart (mkPoint a t) = a :=
  funext fun i => mkPoint_castSucc a t i
@[simp] theorem timeComponent_mkPoint (a : SpaceVec) (t : ℝ) : TimeAxis.timeComponent (mkPoint a t) = t :=
  mkPoint_last a t
@[simp] theorem mkPoint_spacePart_timeComponent (x : AmbientSpace) :
    mkPoint (spacePart x) (TimeAxis.timeComponent x) = x := by
  exact funext fun μ => Fin.lastCases (mkPoint_last _ _) (fun i => mkPoint_castSucc _ _ _) μ
end YangMills.Construction.LimitConventions
end
