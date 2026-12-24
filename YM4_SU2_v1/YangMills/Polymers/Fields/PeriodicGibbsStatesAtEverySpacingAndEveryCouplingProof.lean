import YangMills.Gibbs.Fields.AllMirrorsOfPeriodicGibbsStates
import YangMills.Polymers.Fields.FivePointInequality
open MeasureTheory
open scoped ComplexOrder
namespace YangMills.Construction.InfiniteLattice.PeriodicGibbsAtSpacing
open LatticeConventions
open ReflectionPositivity.MirrorHyperplanes (MirrorPair IsReflectionPositiveAcross)
theorem reflectionPositiveAcross (hSpacing : Statement)
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) {μ : Measure (GaugeField a)} (hμ : IsPeriodicGibbs β μ) :
    IsShiftInvariant μ ∧ ∀ P : MirrorPair a, IsReflectionPositiveAcross μ P := by
  have hprob : IsProbabilityMeasure μ := hμ.1.1
  have hp := hSpacing a ha β hβ μ hμ; refine ⟨hp.1, fun P => ?_⟩
  let Q : NormalHyperplane := ⟨P.normal, P.height, P.admissible.imp (fun h => h.1) (fun h => h.1)⟩
  have disjointNormals : IsAxialNormal P.normal → ¬ IsFaceDiagonalNormal P.normal := by
    rintro ⟨i, hi⟩; rw [hi]; exact basisVector_not_isFaceDiagonalNormal i
  have hQ : Q.IsLatticeMirror a := ⟨fun h => (P.admissible.resolve_right fun hd => disjointNormals h hd.1).2,
      fun h => (P.admissible.resolve_left fun ha => disjointNormals ha.1 h).2⟩
  have he : NormalHyperplane.reflectSymmetry hQ = P.reflect :=
    ReflectionPositivity.MirrorHyperplanes.latticeSymmetry_ext Q.reflect_eq_hyperplaneReflect
  have hq := hp.2.2 Q hQ
  refine ⟨hprob, fun H hH F hF _ hFH => ?_⟩; rw [← he]
  change H = Q.upperHalfSpace ∨ H = Q.lowerHalfSpace at hH; rcases hH with rfl | rfl
  · exact hq.2.1 F ⟨hF, hFH⟩
  · exact hq.2.2.1 F ⟨hF, hFH⟩
end YangMills.Construction.InfiniteLattice.PeriodicGibbsAtSpacing
