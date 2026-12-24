import YangMills.Gibbs.ContinuumLimitsOfLatticeApproximationsDefs
import YangMills.Gibbs.Fields.HypercubicActions
import YangMills.Gibbs.Coordinates.ActionOnBondsAndPlaquettes
open MeasureTheory
open scoped ComplexConjugate
namespace YangMills.Construction.ReflectionPositivity.RepresentativeCovariance
open InfiniteLattice (LatticeSymmetry AmbientSpace refinedSpacing
  affineHyperoctahedralMaps boundedRegionObservables)
open LimitConventions (ApproxTriple supDist)
open SeparatedTuples (FormalSpan TupleFunctional SepTuple pushSpan conjugation)
variable {L : ℕ}
noncomputable def supportHalo (a : ℝ) (X : SepTuple) : Set AmbientSpace :=
  {x | supDist x (⋃ f ∈ X.1, tsupport f) ≤ ENNReal.ofReal (a / 2)}
theorem supportHalo_eq_cthickening (a : ℝ) (X : SepTuple) :
    supportHalo a X = Metric.cthickening (a / 2) (⋃ f ∈ X.1, tsupport f) := by
  simp only [supportHalo, supDist, LatticeConventions.supNorm_eq_norm,
    Metric.cthickening, Metric.infEDist, edist_dist, dist_eq_norm]
def RepsCompatible (T : ApproxTriple L) (j : ℕ+) : Prop := (∀ (r : LatticeSymmetry (refinedSpacing L (T.cutoff j)))
    (Z : FormalSpan), r.actOn (T.spanRep j Z) = T.spanRep j (pushSpan r.toFun Z)) ∧
    (∀ X Y : SepTuple, SepTuple.Composable X Y → T.tupleRep j (SepTuple.juxt X Y) = T.tupleRep j X * T.tupleRep j Y) ∧
    ∀ Z : FormalSpan, (fun U => conj (T.spanRep j Z U)) = T.spanRep j (conjugation Z)
def RepsLocalized (T : ApproxTriple L) (j : ℕ+) : Prop := ∀ X : SepTuple, Continuous (T.tupleRep j X) ∧
    (fun U => (T.tupleRep j X U : ℂ)) ∈ boundedRegionObservables (refinedSpacing L (T.cutoff j)) (supportHalo
    (refinedSpacing L (T.cutoff j)) X) ∧ Bornology.IsBounded (supportHalo (refinedSpacing L (T.cutoff j)) X)
def RepresentativesCovariantAndLocal : Prop :=
  ∀ L : ℕ, Conventions.IsAdmissibleBlockingFactor L → ∀ (T : ApproxTriple L) (j : ℕ+),
    (∀ r : LatticeSymmetry (refinedSpacing L (T.cutoff j)),
      r.toFun ∈ affineHyperoctahedralMaps (refinedSpacing L (T.cutoff j))) ∧
    RepsCompatible T j ∧ RepsLocalized T j ∧
    ∃ σ : TupleFunctional, (∀ X : SepTuple, σ X = ∫ U, T.tupleRep j X U ∂T.state j) ∧
      σ.IsPermInvariant ∧ σ.IsEntrywiseLinear
end YangMills.Construction.ReflectionPositivity.RepresentativeCovariance
